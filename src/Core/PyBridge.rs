//! Reading code objects through a `CPython` subprocess.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;
use std::fmt::Write as _;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, SyncSender};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::Duration;

use super::process_output;
use super::python_locator::{PythonLocator, PythonRequest};
use super::temporary_directory::TemporaryDirectory;
use crate::model::exception_table_entry::ExceptionTableEntry;
use crate::model::fail_fast_exception::FailFastException;
use crate::model::frozen_set_value::FrozenSetValue;
use crate::model::op_codes::OpCodes;
use crate::model::python_code_object::{PythonCodeObject, PythonValue};
use crate::model::python_instruction::PythonInstruction;
use crate::model::slice_value::SliceValue;

const MAX_DEPTH: usize = 64;
const MAX_INPUT_BYTES: usize = 8 * 1024 * 1024;
const MAX_REQUEST_BYTES: usize = 6 * MAX_INPUT_BYTES + 128;
const MAX_RESPONSE_BYTES: u64 = 32 * 1024 * 1024;
const MAX_JSON_VALUES: usize = 2 * 1024 * 1024;
const BRIDGE_TIMEOUT: Duration = Duration::from_secs(30);
const BRIDGE_SCRIPT: &str = r#"
import sys, marshal, dis, json, os, struct, types, importlib.util

MAX_INPUT_BYTES = 8 * 1024 * 1024
MAX_RESPONSE_BYTES = 32 * 1024 * 1024
JUMPS = set(dis.hasjump) if hasattr(dis, 'hasjump') else set(dis.hasjrel + dis.hasjabs)

class SerializationBudget:
    remaining = MAX_RESPONSE_BYTES

    def charge(self, size):
        self.remaining -= size
        if self.remaining < 0:
            raise ValueError('serialized bytecode exceeds the bridge response limit')

def serialize_const(c, budget, depth=0):
    if depth >= 64:
        raise ValueError('constant nesting limit exceeded')
    budget.charge(16)
    if c is Ellipsis:
        return {'__type__': 'ellipsis'}
    if isinstance(c, float):
        if c != c:
            return {'__type__': 'float', 'value': 'nan', 'bits': struct.pack('>d', c).hex()}
        if c == float('inf'):
            return {'__type__': 'float', 'value': 'inf'}
        if c == float('-inf'):
            return {'__type__': 'float', 'value': '-inf'}
        return c
    if isinstance(c, str):
        budget.charge(len(json.dumps(c)))
        try:
            c.encode('utf-8')
        except UnicodeEncodeError:
            budget.charge(len(c) * 10)
            return {'__type__': 'surrogate_string', 'codepoints': [ord(ch) for ch in c]}
        return c
    if isinstance(c, int):
        budget.charge(c.bit_length() // 3)
        return c
    if c is None:
        return None
    if isinstance(c, tuple):
        return [serialize_const(x, budget, depth + 1) for x in c]
    if isinstance(c, (frozenset, set)):
        items = [serialize_const(x, budget, depth + 1) for x in c]
        return {'__type__': type(c).__name__, 'items': sorted(items, key=json.dumps)}
    if isinstance(c, complex):
        return {'__type__': 'complex', 'real': serialize_const(c.real, budget, depth + 1), 'imag': serialize_const(c.imag, budget, depth + 1)}
    if isinstance(c, slice):
        return {'__type__': 'slice', 'start': serialize_const(c.start, budget, depth + 1), 'stop': serialize_const(c.stop, budget, depth + 1), 'step': serialize_const(c.step, budget, depth + 1)}
    if isinstance(c, bytes):
        budget.charge(len(c) * 2)
        return {'__type__': 'bytes', 'hex': c.hex()}
    raise ValueError(f'unsupported constant or operand type: {type(c).__name__}')

def read_varint(data, entry_start=False):
    value = 0
    for _ in range(6):
        byte = next(data, None)
        if byte is None:
            raise ValueError('truncated exception table varint')
        if bool(byte & 128) != entry_start:
            raise ValueError('invalid exception table entry marker')
        entry_start = False
        value = (value << 6) | (byte & 63)
        if value > 0x7fffffff:
            break
        if not byte & 64:
            return value
    raise ValueError('exception table varint overflow')

def exception_entries(co, offsets, bytecode_end, budget):
    from itertools import chain
    entries = []
    data = iter(getattr(co, 'co_exceptiontable', b''))
    for first in data:
        budget.charge(80)
        start = read_varint(chain((first,), data), True) * 2
        end = start + read_varint(data) * 2
        target = read_varint(data) * 2
        flags = read_varint(data)
        depth = flags >> 1
        if start >= end or start not in offsets or target not in offsets or (end != bytecode_end and end not in offsets) or depth > co.co_stacksize:
            raise ValueError(f'invalid exception range [{start}..{end}) or target {target}')
        entries.append({'start': start, 'end': end, 'target': target, 'depth': depth, 'lasti': bool(flags & 1)})
    return entries

def serialize_co(co, budget, depth=0):
    if depth >= 64:
        raise ValueError('code object nesting limit exceeded')
    budget.charge(256 + len(co.co_code) + len(co.co_name) + len(co.co_filename) + len(getattr(co, 'co_qualname', co.co_name)))
    for names in (co.co_names, co.co_varnames, co.co_freevars, co.co_cellvars):
        for name in names:
            budget.charge(4 + len(name))
    nested = []
    code_indices = {}
    consts = []
    for c in co.co_consts:
        if isinstance(c, types.CodeType):
            budget.charge(32)
            index = code_indices.get(id(c))
            if index is None:
                index = len(nested)
                code_indices[id(c)] = index
                nested.append(serialize_co(c, budget, depth + 1))
            consts.append({'__type__': 'code', 'index': index})
        else:
            consts.append(serialize_const(c, budget))

    instrs = []
    offsets = set()
    bytecode_end = len(co.co_code)
    for ins in dis.get_instructions(co):
        if not 0 <= ins.offset < bytecode_end or ins.offset % 2:
            raise ValueError(f'invalid instruction offset {ins.offset}')
        offsets.add(ins.offset)
        budget.charge(152 + len(ins.argrepr))
        target = None
        if ins.opcode in JUMPS:
            if type(ins.argval) is not int:
                raise ValueError(f'invalid jump target at offset {ins.offset}')
            target = ins.argval
        val = ins.argval
        argrepr = ins.argrepr
        if ins.opname == 'KW_NAMES' or isinstance(val, types.CodeType):
            if ins.arg is None or not 0 <= ins.arg < len(consts):
                raise ValueError(f'invalid constant reference at offset {ins.offset}')
            val = consts[ins.arg]
            if isinstance(ins.argval, types.CodeType):
                argrepr = f'<code:{ins.argval.co_name}>'
        elif ins.opname == 'FORMAT_VALUE':
            # Older disassemblers return (conversion builtin, has_format_spec).
            conversion, has_spec = val
            val = serialize_const((conversion.__name__ if conversion is not None else None, has_spec), budget)
        elif ins.opname in ('LOAD_COMMON_CONSTANT', 'CONVERT_VALUE') and isinstance(val, (type, types.BuiltinFunctionType)):
            # 3.15 disassembly exposes the actual builtins for these operands.
            argrepr = val.__name__
            val = serialize_const(argrepr, budget)
        else:
            val = serialize_const(val, budget)
            if ins.opcode in dis.hasconst and isinstance(val, (list, dict)):
                argrepr = json.dumps(val)
        budget.charge(len(argrepr))
        instrs.append({
            'offset': ins.offset,
            'opcode': ins.opcode,
            'opname': ins.opname,
            'arg': ins.arg,
            'argval': val,
            'argrepr': argrepr,
            'target': target,
            'is_jump_target': ins.is_jump_target,
            'starts_line': ins.starts_line if type(ins.starts_line) is int else (
                getattr(ins, 'line_number', None) if ins.starts_line else None
            )
        })
    for ins in instrs:
        if ins['target'] is not None and ins['target'] not in offsets:
            raise ValueError(f'invalid jump target at offset {ins["offset"]}')

    return {
        'name': co.co_name,
        'qualname': getattr(co, 'co_qualname', co.co_name),
        'python_version': sys.version.split()[0],
        'filename': co.co_filename.encode('utf-8', 'backslashreplace').decode('utf-8'),
        'firstlineno': co.co_firstlineno,
        'argcount': co.co_argcount,
        'posonlyargcount': co.co_posonlyargcount,
        'kwonlyargcount': co.co_kwonlyargcount,
        'stacksize': co.co_stacksize,
        'flags': co.co_flags,
        'constants': consts,
        'names': list(co.co_names),
        'varnames': list(co.co_varnames),
        'freevars': list(co.co_freevars),
        'cellvars': list(co.co_cellvars),
        'instructions': instrs,
        'exception_table': exception_entries(co, offsets, bytecode_end, budget),
        'nested_codes': nested
    }

def _try_code(data, off):
    if off < 0 or off >= len(data):
        return None
    try:
        candidate = marshal.loads(memoryview(data)[off:])
    except Exception:
        return None
    return candidate if isinstance(candidate, types.CodeType) else None

def find_code(data):
    if data[2:4] == b'\r\n':
        if data[:4] != importlib.util.MAGIC_NUMBER:
            raise ValueError('bytecode magic does not match the selected CPython interpreter')
        if len(data) < 16 or int.from_bytes(data[4:8], 'little') & ~3:
            raise ValueError('invalid .pyc header')
        return _try_code(data, 16)

    candidates = [0, 8, 12, 16]
    seen = set(candidates)
    for i in range(min(len(data), 4096)):
        if len(candidates) >= 256:
            break
        if (data[i] & 0x7f) == 0x63 and i not in seen:
            seen.add(i)
            candidates.append(i)
    for off in candidates:
        co = _try_code(data, off)
        if co is not None:
            return co
    return None

def read_input(stream):
    data = stream.read(MAX_INPUT_BYTES + 1)
    if len(data) > MAX_INPUT_BYTES:
        raise ValueError('Python input exceeds 8 MiB')
    return data

def compile_source(source, filename):
    option = os.environ.get('PYTHONOPTIMIZE', '')
    try:
        optimize = int(option)
    except ValueError:
        optimize = int(bool(option))
    return compile(source, filename, 'exec', optimize=max(0, min(2, optimize)))

def load_path(path, filename=None):
    with open(path, 'rb') as stream:
        data = read_input(stream)
    if path.lower().endswith('.pyc'):
        co = find_code(data)
        if co is None:
            raise ValueError('no marshal code object found')
        return co
    return compile_source(data, path if filename is None else filename)

def serialize_response(co):
    response = json.dumps(serialize_co(co, SerializationBudget()), separators=(',', ':'))
    if len(response) + 1 > MAX_RESPONSE_BYTES:
        raise ValueError('serialized bytecode exceeds 32 MiB')
    return response
"#;

const SINGLE_REQUEST: &str = r"
target_path = sys.argv[1]
if target_path == '-':
    co = compile_source(read_input(sys.stdin.buffer), '<decompiled>')
else:
    co = load_path(target_path)
print(serialize_response(co))
";

const SERVER_LOOP: &str = r#"
def request_path(request, key):
    if key + '_bytes' in request:
        return os.fsdecode(bytes.fromhex(request[key + '_bytes']))
    return request.get(key)

def check_annotation(source):
    import ast
    # Compile the annotation itself to check its grammar and CPython's spelling.
    snippet = 'from __future__ import annotations\n_recovered: (' + source + '\n)'
    try:
        tree = ast.parse(snippet, mode='exec')
        if len(tree.body) != 2 or not isinstance(tree.body[1], ast.AnnAssign):
            return False
        code = compile(tree, '<annotation>', 'exec', dont_inherit=True)
    except (SyntaxError, ValueError):
        return False
    return source in code.co_consts

def check_interpolation(source, recovered):
    import ast
    try:
        template = ast.parse('t"""{' + source + '}"""', mode='eval').body
        value = ast.parse('(' + recovered + '\n)', mode='eval').body
    except (SyntaxError, ValueError):
        return False
    if not isinstance(template, ast.TemplateStr) or len(template.values) != 1:
        return False
    field = template.values[0]
    if not (isinstance(field, ast.Interpolation) and field.str == source
            and field.conversion == -1 and field.format_spec is None):
        return False
    if ast.dump(field.value) == ast.dump(value):
        return True
    # The value from bytecode can have lost syntax to constant folding.
    try:
        original = compile(ast.Expression(field.value), '<interpolation>', 'eval', dont_inherit=True)
        candidate = compile(ast.Expression(value), '<interpolation>', 'eval', dont_inherit=True)
    except SyntaxError:
        return False
    # Some versions keep pre-folded constants in the pool. Compare the operands
    # that are actually used (including immediate operands such as LOAD_SMALL_INT).
    def instructions(code):
        return [(ins.opname, marshal.dumps(ins.argval) if ins.opcode in dis.hasconst else ins.arg)
                for ins in dis.get_instructions(code)]
    return original.co_names == candidate.co_names and instructions(original) == instructions(candidate)

for line in sys.stdin.buffer:
    line = line.strip()
    if not line:
        continue
    try:
        request = json.loads(line)
        if 'annotation' in request:
            sys.stdout.write(json.dumps(check_annotation(request['annotation'])) + '\n')
            sys.stdout.flush()
            continue
        if 'interpolation' in request:
            sys.stdout.write(json.dumps(check_interpolation(request['interpolation'], request['value'])) + '\n')
            sys.stdout.flush()
            continue
        if 'check_bytecode' in request:
            with open(request_path(request, 'path'), 'rb') as stream:
                data = read_input(stream)
            if data[:4] != importlib.util.MAGIC_NUMBER or find_code(data) is None:
                raise ValueError('could not load executable .pyc bytecode')
            sys.stdout.write('true\n')
            sys.stdout.flush()
            continue
        if 'source' in request:
            source = request['source'].encode('utf-8')
            if len(source) > MAX_INPUT_BYTES:
                raise ValueError('Python source exceeds 8 MiB')
            co = compile_source(source, '<decompiled>')
        else:
            co = load_path(request_path(request, 'path'), request_path(request, 'filename'))
        sys.stdout.write(serialize_response(co) + '\n')
        sys.stdout.flush()
    except Exception as exc:
        sys.stdout.write(json.dumps({'__error__': f'{type(exc).__name__}: {exc}'}) + '\n')
        sys.stdout.flush()
"#;

const LEGACY_BINARY_OPS: [(&str, (i32, &str)); 26] = [
    ("BINARY_ADD", (0, "+")),
    ("BINARY_AND", (1, "&")),
    ("BINARY_FLOOR_DIVIDE", (2, "//")),
    ("BINARY_LSHIFT", (3, "<<")),
    ("BINARY_MATRIX_MULTIPLY", (4, "@")),
    ("BINARY_MULTIPLY", (5, "*")),
    ("BINARY_MODULO", (6, "%")),
    ("BINARY_OR", (7, "|")),
    ("BINARY_POWER", (8, "**")),
    ("BINARY_RSHIFT", (9, ">>")),
    ("BINARY_SUBTRACT", (10, "-")),
    ("BINARY_TRUE_DIVIDE", (11, "/")),
    ("BINARY_XOR", (12, "^")),
    ("INPLACE_ADD", (13, "+=")),
    ("INPLACE_AND", (14, "&=")),
    ("INPLACE_FLOOR_DIVIDE", (15, "//=")),
    ("INPLACE_LSHIFT", (16, "<<=")),
    ("INPLACE_MATRIX_MULTIPLY", (17, "@=")),
    ("INPLACE_MULTIPLY", (18, "*=")),
    ("INPLACE_MODULO", (19, "%=")),
    ("INPLACE_OR", (20, "|=")),
    ("INPLACE_POWER", (21, "**=")),
    ("INPLACE_RSHIFT", (22, ">>=")),
    ("INPLACE_SUBTRACT", (23, "-=")),
    ("INPLACE_TRUE_DIVIDE", (24, "/=")),
    ("INPLACE_XOR", (25, "^=")),
];

/// An interpreter process or protocol failure.
#[derive(Debug)]
pub struct BridgeProcessException(String);

impl fmt::Display for BridgeProcessException {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl Error for BridgeProcessException {}

/// An error while decoding Python bytecode.
#[derive(Debug)]
pub enum PyBridgeError {
    /// The interpreter could not fulfill a bridge request.
    Process(BridgeProcessException),
    /// Bytecode, metadata, or a decoded operand could not be validated.
    FailFast(FailFastException),
}

impl fmt::Display for PyBridgeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Process(error) => error.fmt(formatter),
            Self::FailFast(error) => error.fmt(formatter),
        }
    }
}

impl Error for PyBridgeError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Process(error) => Some(error),
            Self::FailFast(error) => Some(error),
        }
    }
}

impl From<BridgeProcessException> for PyBridgeError {
    fn from(error: BridgeProcessException) -> Self {
        Self::Process(error)
    }
}

impl From<FailFastException> for PyBridgeError {
    fn from(error: FailFastException) -> Self {
        Self::FailFast(error)
    }
}

thread_local! {
    static BRIDGE_SERVERS: RefCell<BTreeMap<PythonRequest, BridgeServer>> = const { RefCell::new(BTreeMap::new()) };
}

static BRIDGE_SCRIPT_PATH: OnceLock<(TemporaryDirectory, PathBuf)> = OnceLock::new();
static BRIDGE_SCRIPT_LOCK: Mutex<()> = Mutex::new(());
static OP_CODE_BY_NAME: OnceLock<BTreeMap<&'static str, i32>> = OnceLock::new();

/// Loads and normalizes bytecode using `CPython`'s own disassembler.
pub struct PyBridge;

impl PyBridge {
    /// Loads a Python source or bytecode file.
    pub fn load(
        path: &Path,
        version_hint: Option<&str>,
    ) -> Result<PythonCodeObject, PyBridgeError> {
        // A reused subprocess retains the working directory it started in.
        let absolute_path = std::path::absolute(path).map_err(protocol_error)?;
        let metadata = fs::metadata(&absolute_path).map_err(protocol_error)?;
        if !metadata.is_file() {
            return Err(protocol_error(format!("{} is not a regular file", path.display())).into());
        }
        let mut fields = vec![path_field("path", &absolute_path)?];
        if absolute_path.as_os_str() != path.as_os_str() && !PythonLocator::is_bytecode_path(path) {
            fields.push(path_field("filename", path)?);
        }
        let request = format!("{{{}}}", fields.join(","));
        Self::load_via_server(
            &PythonLocator::request(&absolute_path, version_hint),
            &request,
        )
    }

    /// Compiles Python source and loads the resulting code object.
    pub fn load_source(
        source: &str,
        version_hint: Option<&str>,
    ) -> Result<PythonCodeObject, PyBridgeError> {
        Self::compile_source(
            source,
            &(PythonLocator::resolve_version(version_hint), None),
        )
    }

    pub(crate) fn recompile(
        source: &str,
        original: &Path,
        version: &str,
    ) -> Result<PythonCodeObject, PyBridgeError> {
        let version = PythonLocator::major_minor(version)
            .filter(|version| PythonLocator::is_supported(version))
            .ok_or_else(|| {
                protocol_error(format!("unsupported original Python version {version:?}"))
            })?;
        let request = PythonLocator::request(original, Some(version));
        if (request.0).2.as_deref() != Some(version) {
            return Err(
                protocol_error("the original file's magic and decoded version disagree").into(),
            );
        }
        Self::compile_source(source, &request)
    }

    fn compile_source(
        source: &str,
        python: &PythonRequest,
    ) -> Result<PythonCodeObject, PyBridgeError> {
        check_source_size(source)?;
        let request = format!("{{\"source\":{}}}", json_string(source));
        Self::load_via_server(python, &request)
    }

    pub(crate) fn validate_expression(
        version: &str,
        source: &str,
        interpolation_value: Option<&str>,
    ) -> Result<bool, PyBridgeError> {
        check_source_size(source)?;
        let request = if let Some(value) = interpolation_value {
            check_source_size(value)?;
            format!(
                "{{\"interpolation\":{},\"value\":{}}}",
                json_string(source),
                json_string(value)
            )
        } else {
            format!("{{\"annotation\":{}}}", json_string(source))
        };
        let python = (PythonLocator::resolve_version(Some(version)), None);
        Self::request_via_server(&python, &request, bool_response)
    }

    pub(crate) fn check_bytecode(path: &Path, python: &PythonRequest) -> Result<(), PyBridgeError> {
        let path = std::path::absolute(path).map_err(protocol_error)?;
        let request = format!("{{\"check_bytecode\":true,{}}}", path_field("path", &path)?);
        if !Self::request_via_server(python, &request, bool_response)? {
            return Err(protocol_error("could not load executable .pyc bytecode").into());
        }
        Ok(())
    }

    fn load_via_server(
        python: &PythonRequest,
        request: &str,
    ) -> Result<PythonCodeObject, PyBridgeError> {
        Self::request_via_server(python, request, |root| {
            let code = Self::parse_code_object(root, 0)?;
            if (python.0).2.as_deref().is_some_and(|version| {
                PythonLocator::major_minor(&code.python_version) != Some(version)
            }) {
                return Err(protocol_error(format!(
                    "unexpected Python version {}",
                    code.python_version
                ))
                .into());
            }
            Ok(code)
        })
    }

    fn request_via_server<T>(
        python: &PythonRequest,
        request: &str,
        parse: impl FnOnce(&JsonValue) -> Result<T, PyBridgeError>,
    ) -> Result<T, PyBridgeError> {
        BRIDGE_SERVERS.with_borrow_mut(|cache| {
            let server = Self::get_bridge_server(cache, python)?;
            let result = (|| {
                let response = server.request(request)?;
                let root = JsonParser::parse(&response)?;
                if let JsonValue::Object(fields) = &root {
                    if let Some(error) = fields.get("__error__") {
                        return Err(BridgeProcessException(error.string()?.to_owned()).into());
                    }
                }
                parse(&root)
            })();
            if matches!(result, Err(PyBridgeError::Process(_))) {
                drop(cache.remove(python));
            }
            result
        })
    }

    fn get_bridge_server<'a>(
        cache: &'a mut BTreeMap<PythonRequest, BridgeServer>,
        python: &PythonRequest,
    ) -> Result<&'a mut BridgeServer, BridgeProcessException> {
        match cache.entry(python.clone()) {
            std::collections::btree_map::Entry::Occupied(entry) => Ok(entry.into_mut()),
            std::collections::btree_map::Entry::Vacant(entry) => {
                let (interpreter, version_arg) = PythonLocator::find_interpreter(python)
                    .map_err(|error| BridgeProcessException(error.to_string()))?;
                let server = BridgeServer::new(&interpreter, &version_arg)?;
                Ok(entry.insert(server))
            }
        }
    }

    /// Returns the path of the single-request bridge script.
    pub fn bridge_script_path() -> Result<&'static Path, BridgeProcessException> {
        let _lock = BRIDGE_SCRIPT_LOCK.lock().map_err(protocol_error)?;
        if BRIDGE_SCRIPT_PATH.get().is_none() {
            let directory = TemporaryDirectory::new("bridge").map_err(protocol_error)?;
            let path = directory.path().join("bridge.py");
            fs::write(&path, format!("{BRIDGE_SCRIPT}{SINGLE_REQUEST}")).map_err(protocol_error)?;
            let _ = BRIDGE_SCRIPT_PATH.set((directory, path));
        }
        BRIDGE_SCRIPT_PATH
            .get()
            .map(|(_, path)| path.as_path())
            .ok_or_else(|| protocol_error("bridge script path unavailable"))
    }

    /// Runs the single-request bridge and returns its serialized response.
    pub fn run_bridge(
        interpreter: &Path,
        version_arg: &str,
        script_path: &Path,
        path: &Path,
        stdin_source: Option<&str>,
    ) -> Result<String, BridgeProcessException> {
        if let Some(source) = stdin_source {
            check_source_size(source)?;
        }
        let mut command = bridge_command(interpreter, version_arg);
        command
            .stdin(Stdio::null())
            .arg("--")
            .arg(script_path)
            .arg(path);
        let output = process_output::capture(
            &mut command,
            stdin_source,
            BRIDGE_TIMEOUT,
            MAX_RESPONSE_BYTES,
        )
        .map_err(protocol_error)?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(BridgeProcessException(format!(
                "Python bridge failed ({}): {stderr}",
                output.status,
            )));
        }
        String::from_utf8(output.stdout).map_err(protocol_error)
    }

    fn build_op_code_map() -> BTreeMap<&'static str, i32> {
        OpCodes::NAMED.iter().copied().collect()
    }

    fn normalize_op_codes(code: &mut PythonCodeObject) -> Result<(), FailFastException> {
        let mut boundaries: BTreeSet<_> = code
            .instructions
            .iter()
            .filter_map(|ins| ins.target_offset)
            .collect();
        for entry in &code.exception_table {
            boundaries.extend([entry.start, entry.end, entry.target]);
        }
        let mut instructions = Vec::new();
        let mut stream = code.instructions.iter().peekable();
        while let Some(ins) = stream.next() {
            let end_for = ins.op_name == "END_FOR"
                && stream.peek().is_some_and(|next| {
                    next.op_name == "POP_ITER"
                        || (next.op_name == "POP_TOP"
                            && PythonLocator::major_minor(&code.python_version) == Some("3.13"))
                });
            instructions.extend(Self::normalize_instruction(ins, code)?);
            if end_for {
                if let Some(cleanup) = stream.next() {
                    if cleanup.is_jump_target || boundaries.contains(&cleanup.offset) {
                        // A jump landing on POP_TOP still needs its independent stack effect.
                        instructions.extend(Self::normalize_instruction(cleanup, code)?);
                    }
                }
            }
        }
        let mut consumer = None;
        for instruction in instructions.iter_mut().rev() {
            if matches!(instruction.op_code, OpCodes::EXTENDED_ARG | OpCodes::CACHE) {
                continue;
            }
            let opcode = instruction.op_code;
            if opcode == OpCodes::TO_BOOL
                && matches!(
                    consumer,
                    Some(
                        OpCodes::POP_JUMP_IF_FALSE | OpCodes::POP_JUMP_IF_TRUE | OpCodes::UNARY_NOT
                    )
                )
            {
                // A test or a single `not` generates its own coercion. Retain
                // the opcode name for the comparer, but decode only its consumer.
                instruction.op_code = OpCodes::NOP;
            }
            consumer = Some(opcode);
        }
        code.instructions = instructions;
        code.validate_control_flow()
    }

    fn normalize_instruction(
        ins: &PythonInstruction,
        code: &PythonCodeObject,
    ) -> Result<Vec<PythonInstruction>, FailFastException> {
        if let Some(&(_, (op, repr))) = LEGACY_BINARY_OPS
            .iter()
            .find(|&&(name, _)| name == ins.op_name)
        {
            return Ok(vec![PythonInstruction {
                op_code: OpCodes::BINARY_OP,
                op_name: "BINARY_OP".to_owned(),
                op_arg: Some(op),
                arg_val: Some(PythonValue::Long(i64::from(op))),
                arg_repr: Some(repr.to_owned()),
                ..ins.clone()
            }]);
        }

        let (opcode, op_name) = match ins.op_name.as_str() {
            "PRECALL" | "GEN_START" => (OpCodes::NOP, "NOP"),
            "POP_ITER"
            | "BEGIN_FINALLY"
            | "POP_FINALLY"
            | "WITH_CLEANUP_START"
            | "WITH_CLEANUP_FINISH" => (OpCodes::NOP, ins.op_name.as_str()),
            "NOT_TAKEN" => (OpCodes::NOT_TAKEN, "NOT_TAKEN"),
            "JUMP_ABSOLUTE" if ins.target_offset.unwrap_or_default() < ins.offset => {
                (OpCodes::JUMP_BACKWARD, "JUMP_BACKWARD")
            }
            "JUMP_ABSOLUTE" => (OpCodes::JUMP_FORWARD, "JUMP_FORWARD"),
            "SETUP_FINALLY" | "SETUP_EXCEPT" => (OpCodes::LEGACY_SETUP_FINALLY, "SETUP_FINALLY"),
            "POP_BLOCK" => (OpCodes::LEGACY_POP_BLOCK, "POP_BLOCK"),
            "END_FINALLY" => (OpCodes::LEGACY_END_FINALLY, "END_FINALLY"),
            "DUP_TOP" => (OpCodes::LEGACY_DUP_TOP, "DUP_TOP"),
            "DUP_TOP_TWO" => (OpCodes::LEGACY_DUP_TOP_TWO, "DUP_TOP_TWO"),
            "ROT_TWO" => (OpCodes::LEGACY_ROT_TWO, "ROT_TWO"),
            "ROT_THREE" => (OpCodes::LEGACY_ROT_THREE, "ROT_THREE"),
            "ROT_FOUR" => (OpCodes::LEGACY_ROT_FOUR, "ROT_FOUR"),
            "LIST_TO_TUPLE" => (OpCodes::LEGACY_LIST_TO_TUPLE, "LIST_TO_TUPLE"),
            "BUILD_TUPLE_UNPACK" => (OpCodes::LEGACY_BUILD_TUPLE_UNPACK, "BUILD_TUPLE_UNPACK"),
            "BUILD_LIST_UNPACK" => (OpCodes::LEGACY_BUILD_LIST_UNPACK, "BUILD_LIST_UNPACK"),
            "BUILD_TUPLE_UNPACK_WITH_CALL" => (
                OpCodes::LEGACY_BUILD_TUPLE_UNPACK_WITH_CALL,
                "BUILD_TUPLE_UNPACK_WITH_CALL",
            ),
            "CALL_FINALLY" => (OpCodes::LEGACY_CALL_FINALLY, "CALL_FINALLY"),
            "COPY_DICT_WITHOUT_KEYS" => (
                OpCodes::LEGACY_COPY_DICT_WITHOUT_KEYS,
                "COPY_DICT_WITHOUT_KEYS",
            ),
            "ROT_N" => (OpCodes::LEGACY_ROT_N, "ROT_N"),
            "PREP_RERAISE_STAR" => (OpCodes::LEGACY_PREP_RERAISE_STAR, "PREP_RERAISE_STAR"),
            "ASYNC_GEN_WRAP" => (OpCodes::LEGACY_ASYNC_GEN_WRAP, "ASYNC_GEN_WRAP"),
            "JUMP_IF_NOT_EXC_MATCH" => (
                OpCodes::LEGACY_JUMP_IF_NOT_EXC_MATCH,
                "JUMP_IF_NOT_EXC_MATCH",
            ),
            "JUMP_IF_TRUE_OR_POP" | "JUMP_IF_FALSE_OR_POP" => {
                let is_true = ins.op_name == "JUMP_IF_TRUE_OR_POP";
                let (op_code, op_name) = if is_true {
                    (OpCodes::POP_JUMP_IF_TRUE, "POP_JUMP_IF_TRUE")
                } else {
                    (OpCodes::POP_JUMP_IF_FALSE, "POP_JUMP_IF_FALSE")
                };
                return Ok(vec![
                    PythonInstruction {
                        op_code: OpCodes::COPY,
                        op_name: "COPY".to_owned(),
                        op_arg: Some(1),
                        arg_val: Some(PythonValue::Long(1)),
                        arg_repr: Some("1".to_owned()),
                        target_offset: None,
                        ..ins.clone()
                    },
                    PythonInstruction {
                        op_code,
                        op_name: op_name.to_owned(),
                        ..ins.clone()
                    },
                    PythonInstruction {
                        op_code: OpCodes::POP_TOP,
                        op_name: "POP_TOP".to_owned(),
                        op_arg: None,
                        arg_val: None,
                        arg_repr: None,
                        target_offset: None,
                        ..ins.clone()
                    },
                ]);
            }
            "CALL_FUNCTION_KW" | "CALL_KW" => {
                (OpCodes::LEGACY_CALL_FUNCTION_KW, "CALL_FUNCTION_KW")
            }
            "BUILD_SET_UNPACK" => (OpCodes::LEGACY_BUILD_SET_UNPACK, "BUILD_SET_UNPACK"),
            "BUILD_MAP_UNPACK" => (OpCodes::LEGACY_BUILD_MAP_UNPACK, "BUILD_MAP_UNPACK"),
            "BUILD_MAP_UNPACK_WITH_CALL" => (
                OpCodes::LEGACY_BUILD_MAP_UNPACK_WITH_CALL,
                "BUILD_MAP_UNPACK_WITH_CALL",
            ),
            "SETUP_WITH" | "SETUP_ASYNC_WITH" => (OpCodes::LEGACY_SETUP_WITH, "SETUP_WITH"),
            "YIELD_FROM" => (OpCodes::LEGACY_YIELD_FROM, "YIELD_FROM"),
            "SET_FUNCTION_ATTRIBUTE" => (OpCodes::SET_FUNCTION_ATTRIBUTE, "SET_FUNCTION_ATTRIBUTE"),
            "CONVERT_VALUE" => (OpCodes::CONVERT_VALUE, "CONVERT_VALUE"),
            "FORMAT_SIMPLE" => (OpCodes::FORMAT_SIMPLE, "FORMAT_SIMPLE"),
            "FORMAT_WITH_SPEC" => (OpCodes::FORMAT_WITH_SPEC, "FORMAT_WITH_SPEC"),
            "LOAD_SPECIAL" => (OpCodes::LOAD_SPECIAL, "LOAD_SPECIAL"),
            "CALL_FUNCTION" | "CALL_METHOD" => (OpCodes::CALL, "CALL"),
            "POP_JUMP_FORWARD_IF_FALSE" | "POP_JUMP_BACKWARD_IF_FALSE" => {
                (OpCodes::POP_JUMP_IF_FALSE, "POP_JUMP_IF_FALSE")
            }
            "POP_JUMP_FORWARD_IF_TRUE" | "POP_JUMP_BACKWARD_IF_TRUE" => {
                (OpCodes::POP_JUMP_IF_TRUE, "POP_JUMP_IF_TRUE")
            }
            "POP_JUMP_FORWARD_IF_NONE" | "POP_JUMP_BACKWARD_IF_NONE" => {
                (OpCodes::POP_JUMP_IF_NONE, "POP_JUMP_IF_NONE")
            }
            "POP_JUMP_FORWARD_IF_NOT_NONE" | "POP_JUMP_BACKWARD_IF_NOT_NONE" => {
                (OpCodes::POP_JUMP_IF_NOT_NONE, "POP_JUMP_IF_NOT_NONE")
            }
            "LOAD_METHOD" => (OpCodes::LOAD_ATTR, "LOAD_METHOD"),
            "LOAD_CLASSDEREF" => (OpCodes::LEGACY_LOAD_CLASSDEREF, "LOAD_CLASSDEREF"),
            _ => return Self::normalize_operand_instruction(ins, code),
        };
        Ok(vec![PythonInstruction {
            op_code: opcode,
            op_name: op_name.to_owned(),
            ..ins.clone()
        }])
    }

    fn normalize_operand_instruction(
        ins: &PythonInstruction,
        code: &PythonCodeObject,
    ) -> Result<Vec<PythonInstruction>, FailFastException> {
        let normalized = match ins.op_name.as_str() {
            "LOAD_FAST_LOAD_FAST" | "LOAD_FAST_BORROW_LOAD_FAST_BORROW" => {
                let [first, second] = Self::fused_locals(ins)?;
                let op_name = if ins.op_name == "LOAD_FAST_LOAD_FAST" {
                    "LOAD_FAST"
                } else {
                    "LOAD_FAST_BORROW"
                };
                return Ok(vec![
                    Self::make_local(ins, OpCodes::LOAD_FAST, op_name, first, code)?,
                    Self::make_local(ins, OpCodes::LOAD_FAST, op_name, second, code)?,
                ]);
            }
            "STORE_FAST_LOAD_FAST" | "STORE_FAST_STORE_FAST" => {
                let [first, second] = Self::fused_locals(ins)?;
                let (second_op, second_name) = if ins.op_name == "STORE_FAST_LOAD_FAST" {
                    (OpCodes::LOAD_FAST, "LOAD_FAST")
                } else {
                    (OpCodes::STORE_FAST, "STORE_FAST")
                };
                return Ok(vec![
                    Self::make_local(ins, OpCodes::STORE_FAST, "STORE_FAST", first, code)?,
                    Self::make_local(ins, second_op, second_name, second, code)?,
                ]);
            }
            "LOAD_FAST_BORROW" | "LOAD_FAST_CHECK" => Self::make_local(
                ins,
                OpCodes::LOAD_FAST,
                ins.op_name.as_str(),
                (
                    Self::required_operand(ins)?,
                    Self::local_name(ins.arg_val.as_ref()),
                ),
                code,
            )?,
            "LOAD_SMALL_INT" => {
                let value = Self::required_operand(ins)?;
                PythonInstruction {
                    op_code: OpCodes::LOAD_CONST,
                    arg_val: Some(PythonValue::Long(i64::from(value))),
                    arg_repr: Some(value.to_string()),
                    ..ins.clone()
                }
            }
            "LOAD_COMMON_CONSTANT" if ins.arg_repr.as_deref() == Some("AssertionError") => {
                PythonInstruction {
                    op_code: OpCodes::LOAD_ASSERTION_ERROR,
                    op_name: "LOAD_ASSERTION_ERROR".to_owned(),
                    ..ins.clone()
                }
            }
            "LOAD_COMMON_CONSTANT" => PythonInstruction {
                op_code: OpCodes::LOAD_CONST,
                arg_repr: ins
                    .arg_repr
                    .clone()
                    .or_else(|| ins.arg_val.as_ref().map(ToString::to_string)),
                ..ins.clone()
            },
            "COMPARE_OP" => {
                let repr = match &ins.arg_val {
                    Some(PythonValue::String(value)) => value.clone(),
                    _ => ins.arg_repr.clone().unwrap_or_else(|| "==".to_owned()),
                };
                PythonInstruction {
                    op_code: OpCodes::COMPARE_OP,
                    arg_repr: Some(repr),
                    ..ins.clone()
                }
            }
            name => {
                let map = OP_CODE_BY_NAME.get_or_init(Self::build_op_code_map);
                let Some(&op_code) = map.get(name) else {
                    let arg = ins.op_arg.map_or_else(String::new, |a| a.to_string());
                    return Err(FailFastException::new(
                        format!(
                            "Unsupported opcode '{name}' (arg {arg}) at offset {}: no dialect mapping",
                            ins.offset
                        ),
                        None,
                    ));
                };
                PythonInstruction {
                    op_code,
                    ..ins.clone()
                }
            }
        };
        Ok(vec![normalized])
    }

    fn fused_locals(
        ins: &PythonInstruction,
    ) -> Result<[(i32, Option<&str>); 2], FailFastException> {
        let arg = Self::required_operand(ins)?;
        let (mut first, mut second) = (None, None);
        if let Some(PythonValue::Tuple(pair)) = &ins.arg_val {
            if let [a, b] = pair.as_slice() {
                first = Self::local_name(a.as_ref());
                second = Self::local_name(b.as_ref());
            }
        }
        Ok([(arg >> 4, first), (arg & 0xF, second)])
    }

    fn required_operand(ins: &PythonInstruction) -> Result<i32, FailFastException> {
        ins.op_arg.ok_or_else(|| {
            FailFastException::new(
                format!(
                    "missing operand for {} at offset {}",
                    ins.op_name, ins.offset
                ),
                None,
            )
        })
    }

    fn local_name(value: Option<&PythonValue>) -> Option<&str> {
        match value {
            Some(PythonValue::String(name)) => Some(name),
            _ => None,
        }
    }

    fn make_local(
        source: &PythonInstruction,
        opcode: i32,
        op_name: &str,
        (index, decoded): (i32, Option<&str>),
        code: &PythonCodeObject,
    ) -> Result<PythonInstruction, FailFastException> {
        let name = usize::try_from(index)
            .ok()
            .and_then(|index| {
                // CPython's locals-plus table includes closure variables as well as locals.
                decoded.or_else(|| code.var_names.get(index).map(String::as_str))
            })
            .map(str::to_owned)
            .ok_or_else(|| {
                FailFastException::new(
                    format!("invalid local index {index} at offset {}", source.offset),
                    None,
                )
            })?;
        Ok(PythonInstruction {
            op_code: opcode,
            op_name: op_name.to_owned(),
            op_arg: Some(index),
            arg_val: Some(PythonValue::String(name.clone())),
            arg_repr: Some(name),
            ..source.clone()
        })
    }

    fn parse_code_object(
        node: &JsonValue,
        depth: usize,
    ) -> Result<PythonCodeObject, PyBridgeError> {
        if depth >= MAX_DEPTH {
            return Err(protocol_error("code object nesting limit exceeded").into());
        }
        let nested = node
            .items("nested_codes")?
            .iter()
            .map(|item| Self::parse_code_object(item, depth + 1).map(Arc::new))
            .collect::<Result<Vec<_>, _>>()?;
        let mut instrs = Vec::new();
        let mut previous_offset = None;
        for item in node.items("instructions")? {
            let offset = item.field("offset")?.int()?;
            if offset < 0 || offset % 2 != 0 || previous_offset.is_some_and(|prev| prev >= offset) {
                return Err(protocol_error(format!("invalid instruction offset {offset}")).into());
            }
            previous_offset = Some(offset);
            instrs.push(PythonInstruction {
                offset,
                op_code: item.field("opcode")?.int()?,
                op_name: item.field("opname")?.string()?.to_owned(),
                op_arg: item.field("arg")?.nullable(JsonValue::int)?,
                arg_val: Self::extract_json_value(item.field("argval")?, &nested, 0)?,
                arg_repr: item
                    .field("argrepr")?
                    .nullable(|value| value.string().map(str::to_owned))?,
                target_offset: item.field("target")?.nullable(JsonValue::int)?,
                is_jump_target: item.field("is_jump_target")?.boolean()?,
                starts_line: item.field("starts_line")?.nullable(JsonValue::int)?,
            });
        }
        let mut excs = Vec::new();
        for item in node.items("exception_table")? {
            excs.push(ExceptionTableEntry {
                start: item.field("start")?.int()?,
                end: item.field("end")?.int()?,
                target: item.field("target")?.int()?,
                depth: item.field("depth")?.int()?,
                last_i: item.field("lasti")?.boolean()?,
            });
        }
        let consts = node
            .items("constants")?
            .iter()
            .map(|item| Self::extract_json_value(item, &nested, 0))
            .collect::<Result<_, _>>()?;
        let mut code = PythonCodeObject {
            name: node.field("name")?.string()?.to_owned(),
            qual_name: node.field("qualname")?.string()?.to_owned(),
            python_version: node.field("python_version")?.string()?.to_owned(),
            file_name: node.field("filename")?.string()?.to_owned(),
            first_line_no: node.field("firstlineno")?.int()?,
            arg_count: node.field("argcount")?.int()?,
            pos_only_arg_count: node.field("posonlyargcount")?.int()?,
            kw_only_arg_count: node.field("kwonlyargcount")?.int()?,
            stack_size: node.field("stacksize")?.int()?,
            flags: node.field("flags")?.int()?,
            constants: consts,
            names: Self::read_string_list(node.items("names")?)?,
            var_names: Self::read_string_list(node.items("varnames")?)?,
            free_vars: Self::read_string_list(node.items("freevars")?)?,
            cell_vars: Self::read_string_list(node.items("cellvars")?)?,
            instructions: instrs,
            exception_table: excs,
            nested_codes: nested,
        };
        if !PythonLocator::major_minor(&code.python_version)
            .is_some_and(PythonLocator::is_supported)
            || code.stack_size < 0
            || code.kw_only_arg_count < 0
            || !(0..=code.arg_count).contains(&code.pos_only_arg_count)
            || code
                .arg_count
                .checked_add(code.kw_only_arg_count)
                .and_then(|count| usize::try_from(count).ok())
                .is_none_or(|count| count > code.var_names.len())
        {
            return Err(protocol_error("invalid code-object metadata").into());
        }
        Self::normalize_op_codes(&mut code)?;
        Ok(code)
    }

    fn extract_json_value(
        node: &JsonValue,
        nested: &[Arc<PythonCodeObject>],
        depth: usize,
    ) -> Result<Option<PythonValue>, BridgeProcessException> {
        if depth >= MAX_DEPTH {
            return Err(protocol_error("constant nesting limit exceeded"));
        }
        let value = match node {
            JsonValue::Bool(value) => PythonValue::Bool(*value),
            JsonValue::Number(raw) if raw.contains(['.', 'e', 'E']) => {
                PythonValue::Float(json_float(node)?)
            }
            JsonValue::Number(raw) => raw
                .parse::<i64>()
                .map_or_else(|_| PythonValue::BigInteger(raw.clone()), PythonValue::Long),
            JsonValue::String(value) => PythonValue::String(value.clone()),
            JsonValue::Array(items) => PythonValue::Tuple(
                items
                    .iter()
                    .map(|item| Self::extract_json_value(item, nested, depth + 1))
                    .collect::<Result<_, _>>()?,
            ),
            JsonValue::Object(_) => Self::extract_tagged_value(node, nested, depth)?,
            JsonValue::Null => return Ok(None),
        };
        Ok(Some(value))
    }

    fn extract_tagged_value(
        node: &JsonValue,
        nested: &[Arc<PythonCodeObject>],
        depth: usize,
    ) -> Result<PythonValue, BridgeProcessException> {
        let kind = node.field("__type__")?.string()?;
        match kind {
            "ellipsis" => Ok(PythonValue::Ellipsis),
            "surrogate_string" => {
                let codepoints = node
                    .items("codepoints")?
                    .iter()
                    .map(|item| {
                        u32::try_from(item.int()?)
                            .ok()
                            .filter(|point| *point <= 0x10_ffff)
                            .ok_or_else(|| protocol_error("invalid Python string code point"))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if !codepoints
                    .iter()
                    .any(|point| (0xd800..=0xdfff).contains(point))
                {
                    return Err(protocol_error(
                        "surrogate string contains no surrogate code points",
                    ));
                }
                Ok(PythonValue::SurrogateString(codepoints))
            }
            "code" => {
                let index = node.field("index")?.int()?;
                let code = usize::try_from(index)
                    .ok()
                    .and_then(|index| nested.get(index))
                    .ok_or_else(|| protocol_error(format!("invalid nested code index {index}")))?;
                Ok(PythonValue::Code(Arc::clone(code)))
            }
            "set" | "frozenset" => {
                let items = node
                    .items("items")?
                    .iter()
                    .map(|item| Self::extract_json_value(item, nested, depth + 1))
                    .collect::<Result<_, _>>()?;
                if kind == "set" {
                    Ok(PythonValue::Set(items))
                } else {
                    Ok(PythonValue::FrozenSet(FrozenSetValue { items }))
                }
            }
            "float" => Ok(PythonValue::Float(json_float(node)?)),
            "complex" => {
                let real = json_float(node.field("real")?)?;
                let imag = json_float(node.field("imag")?)?;
                Ok(PythonValue::Complex { real, imag })
            }
            "bytes" => {
                let hex = node.field("hex")?.string()?;
                if !hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
                    return Err(protocol_error("invalid hex byte string"));
                }
                let mut chunks = hex.as_bytes().chunks_exact(2);
                let bytes = chunks
                    .by_ref()
                    .map(|chunk| {
                        let text = std::str::from_utf8(chunk).map_err(protocol_error)?;
                        u8::from_str_radix(text, 16).map_err(protocol_error)
                    })
                    .collect::<Result<_, _>>()?;
                if !chunks.remainder().is_empty() {
                    return Err(protocol_error("invalid hex byte string length"));
                }
                Ok(PythonValue::Bytes(bytes))
            }
            "slice" => Ok(PythonValue::Slice(Box::new(SliceValue {
                start: Self::extract_json_value(node.field("start")?, nested, depth + 1)?,
                stop: Self::extract_json_value(node.field("stop")?, nested, depth + 1)?,
                step: Self::extract_json_value(node.field("step")?, nested, depth + 1)?,
            }))),
            _ => Err(protocol_error(format!("unknown constant type {kind:?}"))),
        }
    }

    fn read_string_list(nodes: &[JsonValue]) -> Result<Vec<String>, BridgeProcessException> {
        nodes
            .iter()
            .map(|node| node.string().map(str::to_owned))
            .collect()
    }
}

fn check_source_size(source: &str) -> Result<(), BridgeProcessException> {
    if source.len() > MAX_INPUT_BYTES {
        return Err(protocol_error("Python source exceeds 8 MiB"));
    }
    Ok(())
}

fn bool_response(root: &JsonValue) -> Result<bool, PyBridgeError> {
    if let JsonValue::Bool(valid) = root {
        Ok(*valid)
    } else {
        Err(protocol_error("unexpected validation response").into())
    }
}

fn path_field(key: &str, path: &Path) -> Result<String, BridgeProcessException> {
    if path.as_os_str().as_encoded_bytes().len() > MAX_INPUT_BYTES {
        return Err(protocol_error(
            "Python path exceeds the bridge request limit",
        ));
    }
    if let Some(text) = path.to_str() {
        return Ok(format!("\"{key}\":{}", json_string(text)));
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let mut request = format!("\"{key}_bytes\":\"");
        for byte in path.as_os_str().as_bytes() {
            let _ = write!(request, "{byte:02x}");
        }
        request.push('"');
        Ok(request)
    }
    #[cfg(not(unix))]
    Err(protocol_error("Python path is not valid Unicode"))
}

fn bridge_command(interpreter: &Path, version_arg: &str) -> Command {
    let mut command = Command::new(interpreter);
    if !version_arg.is_empty() {
        command.arg(version_arg);
    }
    command.args(["-I", "-S"]);
    command
}

struct BridgeServer {
    process: Child,
    requests: SyncSender<String>,
    responses: Receiver<std::io::Result<String>>,
}

impl BridgeServer {
    fn new(interpreter: &Path, version_arg: &str) -> Result<Self, BridgeProcessException> {
        let mut command = bridge_command(interpreter, version_arg);
        let mut process = command
            .arg("-c")
            .arg(format!("{BRIDGE_SCRIPT}{SERVER_LOOP}"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|error| {
                BridgeProcessException(format!(
                    "Failed to launch bridge server with {}: {error}",
                    interpreter.display()
                ))
            })?;
        let (Some(mut input), Some(output)) = (process.stdin.take(), process.stdout.take()) else {
            drop(process.kill());
            drop(process.wait());
            return Err(BridgeProcessException(
                "Failed to launch bridge server".to_owned(),
            ));
        };
        let (requests, pending) = mpsc::sync_channel::<String>(1);
        let (completed, responses) = mpsc::sync_channel(1);
        let worker = thread::Builder::new().spawn(move || {
            let mut output = BufReader::new(output);
            for request in pending {
                let result = writeln!(input, "{request}")
                    .and_then(|()| input.flush())
                    .and_then(|()| read_response(&mut output));
                let failed = result.is_err();
                if completed.send(result).is_err() || failed {
                    break;
                }
            }
        });
        if let Err(error) = worker {
            drop(process.kill());
            drop(process.wait());
            return Err(protocol_error(error));
        }
        Ok(Self {
            process,
            requests,
            responses,
        })
    }

    fn request(&mut self, request_json: &str) -> Result<String, BridgeProcessException> {
        if request_json.len() >= MAX_REQUEST_BYTES {
            return Err(protocol_error("bridge request exceeds its size limit"));
        }
        self.requests
            .try_send(request_json.to_owned())
            .map_err(protocol_error)?;
        let result = self
            .responses
            .recv_timeout(BRIDGE_TIMEOUT)
            .map_err(protocol_error)?;
        result.map_err(|error| match self.process.try_wait() {
            Ok(Some(status)) => protocol_error(format!("{error} (Python {status})")),
            _ => protocol_error(error),
        })
    }
}

impl Drop for BridgeServer {
    fn drop(&mut self) {
        drop(self.process.kill());
        drop(self.process.wait());
    }
}

fn read_response(output: &mut impl BufRead) -> std::io::Result<String> {
    use std::io::{Error, ErrorKind};

    let mut bytes = Vec::new();
    output
        .take(MAX_RESPONSE_BYTES + 1)
        .read_until(b'\n', &mut bytes)?;
    if u64::try_from(bytes.len()).map_or(true, |size| size > MAX_RESPONSE_BYTES) {
        return Err(Error::new(
            ErrorKind::InvalidData,
            "Python bridge response exceeds 32 MiB",
        ));
    }
    if bytes.last() != Some(&b'\n') {
        return Err(Error::new(
            ErrorKind::UnexpectedEof,
            "Python bridge closed before completing its response",
        ));
    }
    String::from_utf8(bytes).map_err(|error| Error::new(ErrorKind::InvalidData, error))
}

fn protocol_error(error: impl fmt::Display) -> BridgeProcessException {
    BridgeProcessException(format!("Bridge server protocol failure: {error}"))
}

fn json_float(value: &JsonValue) -> Result<f64, BridgeProcessException> {
    match value {
        JsonValue::Number(raw) => {
            let value: f64 = raw.parse().map_err(protocol_error)?;
            if !value.is_finite() {
                return Err(protocol_error("floating-point operand is out of range"));
            }
            Ok(value)
        }
        JsonValue::Object(_) if value.field("__type__")?.string()? == "float" => {
            match value.field("value")?.string()? {
                "nan" => {
                    let text = value.field("bits")?.string()?;
                    if text.len() != 16 || !text.bytes().all(|byte| byte.is_ascii_hexdigit()) {
                        return Err(protocol_error("invalid NaN bit pattern"));
                    }
                    let float =
                        f64::from_bits(u64::from_str_radix(text, 16).map_err(protocol_error)?);
                    if !float.is_nan() {
                        return Err(protocol_error("NaN tag describes a non-NaN value"));
                    }
                    Ok(float)
                }
                "inf" => Ok(f64::INFINITY),
                "-inf" => Ok(f64::NEG_INFINITY),
                _ => Err(protocol_error("invalid floating-point tag")),
            }
        }
        _ => Err(protocol_error("expected a number")),
    }
}

#[derive(Debug)]
enum JsonValue {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Self>),
    Object(BTreeMap<String, Self>),
}

impl JsonValue {
    fn object(&self) -> Result<&BTreeMap<String, Self>, BridgeProcessException> {
        if let Self::Object(object) = self {
            Ok(object)
        } else {
            Err(protocol_error("expected an object"))
        }
    }

    fn field(&self, key: &str) -> Result<&Self, BridgeProcessException> {
        self.object()?
            .get(key)
            .ok_or_else(|| protocol_error(format!("missing field {key:?}")))
    }

    fn items(&self, key: &str) -> Result<&[Self], BridgeProcessException> {
        match self.field(key)? {
            Self::Array(items) => Ok(items),
            _ => Err(protocol_error(format!(
                "expected an array for field {key:?}"
            ))),
        }
    }

    fn string(&self) -> Result<&str, BridgeProcessException> {
        if let Self::String(value) = self {
            Ok(value)
        } else {
            Err(protocol_error("expected a string"))
        }
    }

    fn int(&self) -> Result<i32, BridgeProcessException> {
        match self {
            Self::Number(value) => value.parse().map_err(protocol_error),
            _ => Err(protocol_error("expected a signed 32-bit integer")),
        }
    }

    fn boolean(&self) -> Result<bool, BridgeProcessException> {
        match self {
            Self::Bool(value) => Ok(*value),
            _ => Err(protocol_error("expected a Boolean")),
        }
    }

    fn nullable<T>(
        &self,
        parse: impl FnOnce(&Self) -> Result<T, BridgeProcessException>,
    ) -> Result<Option<T>, BridgeProcessException> {
        match self {
            Self::Null => Ok(None),
            _ => parse(self).map(Some),
        }
    }
}

fn json_string(text: &str) -> String {
    let mut result = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => result.push_str("\\\""),
            '\\' => result.push_str("\\\\"),
            '\n' => result.push_str("\\n"),
            '\r' => result.push_str("\\r"),
            '\t' => result.push_str("\\t"),
            '\0'..='\u{1f}' => {
                let _ = write!(result, "\\u{:04x}", u32::from(ch));
            }
            _ => result.push(ch),
        }
    }
    result.push('"');
    result
}

struct JsonParser<'a> {
    rest: &'a str,
    remaining_values: usize,
}

impl<'a> JsonParser<'a> {
    fn parse(text: &'a str) -> Result<JsonValue, BridgeProcessException> {
        let mut parser = Self {
            rest: text,
            remaining_values: MAX_JSON_VALUES,
        };
        let value = parser.value(0)?;
        parser.space();
        if !parser.rest.is_empty() {
            return Err(protocol_error("trailing data in bridge response"));
        }
        Ok(value)
    }

    fn space(&mut self) {
        self.rest = self.rest.trim_start_matches([' ', '\n', '\r', '\t']);
    }

    fn take(&mut self, prefix: &str) -> bool {
        if let Some(rest) = self.rest.strip_prefix(prefix) {
            self.rest = rest;
            true
        } else {
            false
        }
    }

    fn require(&mut self, prefix: &str) -> Result<(), BridgeProcessException> {
        if self.take(prefix) {
            Ok(())
        } else {
            Err(protocol_error(format!("expected '{prefix}'")))
        }
    }

    fn value(&mut self, depth: usize) -> Result<JsonValue, BridgeProcessException> {
        if depth >= MAX_DEPTH * 4 {
            return Err(protocol_error("JSON nesting limit exceeded"));
        }
        // Compact arrays and objects can occupy far more memory after decoding
        // than their wire length. Charge each value before allocating it.
        self.remaining_values = self
            .remaining_values
            .checked_sub(1)
            .ok_or_else(json_value_limit)?;
        self.space();
        match self.rest.as_bytes().first() {
            Some(b'n') if self.take("null") => Ok(JsonValue::Null),
            Some(b't') if self.take("true") => Ok(JsonValue::Bool(true)),
            Some(b'f') if self.take("false") => Ok(JsonValue::Bool(false)),
            Some(b'"') => self.string().map(JsonValue::String),
            Some(b'[') => self.array(depth + 1).map(JsonValue::Array),
            Some(b'{') => self.object(depth + 1).map(JsonValue::Object),
            Some(b'-' | b'0'..=b'9') => self.number().map(JsonValue::Number),
            _ => Err(protocol_error("invalid JSON value")),
        }
    }

    fn array(&mut self, depth: usize) -> Result<Vec<JsonValue>, BridgeProcessException> {
        self.require("[")?;
        self.space();
        let mut values = Vec::new();
        if !self.take("]") {
            loop {
                values.push(self.value(depth)?);
                self.space();
                if self.take("]") {
                    break;
                }
                self.require(",")?;
            }
        }
        Ok(values)
    }

    fn object(
        &mut self,
        depth: usize,
    ) -> Result<BTreeMap<String, JsonValue>, BridgeProcessException> {
        self.require("{")?;
        self.space();
        let mut object = BTreeMap::new();
        if !self.take("}") {
            loop {
                if self.remaining_values == 0 {
                    return Err(json_value_limit());
                }
                self.space();
                let key = self.string()?;
                self.space();
                self.require(":")?;
                let value = self.value(depth)?;
                if object.insert(key, value).is_some() {
                    return Err(protocol_error("duplicate JSON property"));
                }
                self.space();
                if self.take("}") {
                    break;
                }
                self.require(",")?;
            }
        }
        Ok(object)
    }

    fn string(&mut self) -> Result<String, BridgeProcessException> {
        self.require("\"")?;
        let mut string = String::new();
        while let Some(ch) = self.rest.chars().next() {
            self.rest = self
                .rest
                .get(ch.len_utf8()..)
                .ok_or_else(|| protocol_error("invalid string"))?;
            match ch {
                '"' => return Ok(string),
                '\\' => string.push(self.escape()?),
                '\0'..='\u{1f}' => return Err(protocol_error("unescaped control character")),
                _ => string.push(ch),
            }
        }
        Err(protocol_error("unterminated string"))
    }

    fn escape(&mut self) -> Result<char, BridgeProcessException> {
        let escape = self
            .rest
            .as_bytes()
            .first()
            .copied()
            .ok_or_else(|| protocol_error("missing escape code"))?;
        self.rest = self
            .rest
            .get(1..)
            .ok_or_else(|| protocol_error("invalid escape code"))?;
        match escape {
            b'"' | b'\\' | b'/' => Ok(char::from(escape)),
            b'b' => Ok('\u{8}'),
            b'f' => Ok('\u{c}'),
            b'n' => Ok('\n'),
            b'r' => Ok('\r'),
            b't' => Ok('\t'),
            b'u' => {
                let high = self.code_unit()?;
                let code = if (0xd800..=0xdbff).contains(&high) {
                    self.require("\\u")?;
                    let low = self.code_unit()?;
                    if !(0xdc00..=0xdfff).contains(&low) {
                        return Err(protocol_error("invalid Unicode surrogate"));
                    }
                    0x1_0000 + ((high - 0xd800) << 10) + (low - 0xdc00)
                } else {
                    high
                };
                char::from_u32(code).ok_or_else(|| protocol_error("invalid Unicode escape"))
            }
            _ => Err(protocol_error("invalid escape code")),
        }
    }

    fn code_unit(&mut self) -> Result<u32, BridgeProcessException> {
        let text = self
            .rest
            .get(..4)
            .filter(|text| text.bytes().all(|byte| byte.is_ascii_hexdigit()))
            .ok_or_else(|| protocol_error("truncated Unicode escape"))?;
        let unit = u32::from_str_radix(text, 16).map_err(protocol_error)?;
        self.require(text)?;
        Ok(unit)
    }

    fn number(&mut self) -> Result<String, BridgeProcessException> {
        let raw = self.rest;
        self.take("-");
        if !self.take("0") {
            self.digits()?;
        }
        if self.take(".") {
            self.digits()?;
        }
        if self.take("e") || self.take("E") {
            if !self.take("+") {
                self.take("-");
            }
            self.digits()?;
        }
        raw.get(..raw.len() - self.rest.len())
            .map(str::to_owned)
            .ok_or_else(|| protocol_error("invalid number"))
    }

    fn digits(&mut self) -> Result<(), BridgeProcessException> {
        let rest = self.rest.trim_start_matches(|ch: char| ch.is_ascii_digit());
        if rest.len() == self.rest.len() {
            return Err(protocol_error("expected a decimal digit"));
        }
        self.rest = rest;
        Ok(())
    }
}

fn json_value_limit() -> BridgeProcessException {
    protocol_error("JSON value limit exceeded")
}

#[cfg(test)]
mod tests {
    use super::{JsonParser, PyBridge};
    use crate::model::op_codes::OpCodes;
    use crate::model::python_code_object::PythonCodeObject;
    use crate::model::python_instruction::PythonInstruction;

    const CODE: &str = r#"{
        "name":"f","qualname":"f","python_version":"3.13.0","filename":"test.py",
        "firstlineno":1,"argcount":0,"posonlyargcount":0,"kwonlyargcount":0,
        "stacksize":1,"flags":0,"constants":[null],"names":[],"varnames":["x","y"],
        "freevars":[],"cellvars":[],"exception_table":[],"nested_codes":[],
        "instructions":[{"offset":0,"opcode":83,"opname":"RETURN_VALUE","arg":null,
        "argval":null,"argrepr":"","is_jump_target":false,"target":null,"starts_line":1}]
    }"#;

    #[test]
    fn rejects_arrays_and_objects_over_the_json_value_budget() {
        for rest in ["[0,0,0]", "{\"a\":0,\"b\":0,\"c\":0}", "[[0,0]]"] {
            let result = JsonParser {
                rest,
                remaining_values: 3,
            }
            .value(0);
            assert!(result.is_err_and(|error| error.to_string().contains("JSON value limit")));
        }
        assert!(
            JsonParser {
                rest: "[0,0]",
                remaining_values: 3
            }
            .value(0)
            .is_ok()
        );
    }

    #[test]
    fn normalizes_jumps_and_fused_locals() {
        let root = JsonParser::parse(CODE).expect("valid object");
        let code = PyBridge::parse_code_object(&root, 0).expect("code object");
        let make = |name: &str, arg| PythonInstruction {
            offset: 8,
            op_code: -1,
            op_name: name.to_owned(),
            op_arg: Some(arg),
            arg_val: None,
            arg_repr: None,
            target_offset: Some(2),
            is_jump_target: false,
            starts_line: None,
        };
        let ops = |ins: &PythonInstruction, code: &PythonCodeObject| {
            PyBridge::normalize_instruction(ins, code).expect("supported instruction")
        };
        assert_eq!(
            ops(&make("JUMP_ABSOLUTE", 2), &code)[0].op_code,
            OpCodes::JUMP_BACKWARD
        );
        assert_eq!(ops(&make("JUMP_IF_FALSE_OR_POP", 2), &code).len(), 3);
        let fused = ops(&make("STORE_FAST_LOAD_FAST", 0x01), &code);
        assert_eq!(fused[0].op_code, OpCodes::STORE_FAST);
        assert_eq!(fused[0].arg_repr.as_deref(), Some("x"));
        assert_eq!(fused[1].op_code, OpCodes::LOAD_FAST);
        assert_eq!(fused[1].arg_repr.as_deref(), Some("y"));
        let borrowed = ops(&make("LOAD_FAST_BORROW_LOAD_FAST_BORROW", 0x01), &code);
        assert_eq!(borrowed.len(), 2);
        assert!(
            borrowed
                .iter()
                .all(|ins| ins.op_code == OpCodes::LOAD_FAST && ins.op_name == "LOAD_FAST_BORROW")
        );
        assert_eq!(
            ops(&make("LOAD_SMALL_INT", 2), &code)[0].op_code,
            OpCodes::LOAD_CONST
        );
        assert!(PyBridge::normalize_instruction(&make("INVALID", 0), &code).is_err());
    }

    #[test]
    fn rejects_json_depth_and_offset_overflow() {
        let malformed = format!("{}null{}", "[".repeat(300), "]".repeat(300));
        assert!(JsonParser::parse(&malformed).is_err());
        let malformed = CODE.replace("\"offset\":0", "\"offset\":2147483648");
        let root = JsonParser::parse(&malformed).expect("valid JSON");
        assert!(PyBridge::parse_code_object(&root, 0).is_err());
    }
}
