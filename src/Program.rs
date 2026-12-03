//! Command-line entry point for pycrv.

use std::collections::BTreeSet;
use std::env;
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, Metadata};
use std::io::{self, IsTerminal, Read, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use pycrv::cfg::control_flow_graph::ControlFlowGraph;
use pycrv::cfg::dominator_tree::DominatorTree;
use pycrv::cfg::exception_scope::ExceptionScope;
use pycrv::core::py_bridge::PyBridge;
use pycrv::decompiler::python_emitter::PythonEmitter;
use pycrv::decompiler::structural_decompiler::StructuralDecompiler;
use pycrv::model::python_code_object::PythonCodeObject;
use pycrv::verification::bytecode_comparer::{BytecodeComparer, DiffResult};
use pycrv::verification::execution_verifier::ExecutionVerifier;

type CliResult<T> = Result<T, Box<dyn Error + Send + Sync>>;

const MAX_SOURCE_BYTES: u64 = 8 * 1024 * 1024;
const DECOMPILE_USAGE: &str = "Usage: pycrv decompile <path> [-o <out.py>] [--verify]";
const USAGE: &str = "================================================================
  pycrv - Python Bytecode Decompiler (Rust)
  Maintained by plfj
================================================================
Commands:
  decompile <path> [-o <out.py>] [--verify]
  verify <original> <decompiled>
  compare <original> <decompiled>
  batch <directory>
  inspect <path>

Options:
  --help  Show this help message";

struct Console {
    stdout: io::Stdout,
    color: bool,
}

impl Console {
    fn line(&mut self, text: impl std::fmt::Display) -> io::Result<()> {
        writeln!(self.stdout, "{text}")
    }

    fn colored(&mut self, color: u8, text: impl std::fmt::Display) -> io::Result<()> {
        if self.color {
            writeln!(self.stdout, "\x1b[{color}m{text}\x1b[0m")
        } else {
            self.line(text)
        }
    }

    fn usage(&mut self, text: &str) -> CliResult<u8> {
        self.line(text)?;
        Ok(1)
    }
}

fn main() -> ExitCode {
    let stdout = io::stdout();
    let mut console = Console {
        color: stdout.is_terminal(),
        stdout,
    };
    let args: Vec<_> = env::args_os().skip(1).collect();
    match run(&args, &mut console) {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            drop(console.colored(31, format_args!("[CRITICAL ERROR] {error}")));
            let mut cause = error.source();
            while let Some(error) = cause {
                if console.line(format_args!(" ---> {error}")).is_err() {
                    break;
                }
                cause = error.source();
            }
            ExitCode::from(2)
        }
    }
}

fn run(args: &[OsString], output: &mut Console) -> CliResult<u8> {
    let Some((command, args)) = args.split_first() else {
        output.line(USAGE)?;
        return Ok(1);
    };
    let command = command.to_string_lossy().to_lowercase();
    match command.as_str() {
        "decompile" => handle_decompile(args, output),
        "verify" => handle_verify(args, output),
        "compare" => handle_compare(args, output),
        "batch" => handle_batch(args, output),
        "inspect" => handle_inspect(args, output),
        "--help" if args.is_empty() => {
            output.line(USAGE)?;
            Ok(0)
        }
        _ => {
            output.line(format_args!("Unknown command: {command}"))?;
            output.line(USAGE)?;
            Ok(1)
        }
    }
}

fn handle_decompile(args: &[OsString], output: &mut Console) -> CliResult<u8> {
    let Some((input, args)) = args.split_first() else {
        return output.usage(DECOMPILE_USAGE);
    };
    if input.is_empty() || input.as_encoded_bytes().starts_with(b"-") {
        return output.usage(DECOMPILE_USAGE);
    }
    let (mut output_path, mut verify) = (None, false);
    let mut flags = args.iter();
    while let Some(flag) = flags.next() {
        match flag.to_str() {
            Some("-o") if output_path.is_none() => {
                let Some(path) = flags
                    .next()
                    .filter(|path| !path.is_empty() && !path.as_encoded_bytes().starts_with(b"-"))
                else {
                    return output.usage(DECOMPILE_USAGE);
                };
                output_path = Some(Path::new(path));
            }
            Some("--verify") if !verify => verify = true,
            _ => return output.usage(DECOMPILE_USAGE),
        }
    }

    let input = Path::new(input);
    output.colored(36, format_args!("[*] Loading: {}", input.display()))?;
    let time = Instant::now();
    let code = PyBridge::load(input, None)?;
    output.line(format_args!(
        "[+] Parsed {} instructions, {} exception table entries.",
        code.instructions.len(),
        code.exception_table.len(),
    ))?;
    let statements = StructuralDecompiler::new(&code).decompile()?;
    let mut source = PythonEmitter::emit(&statements)?;
    output.colored(
        32,
        format_args!(
            "[+] Decompiled {} top-level AST statements in {} ms.",
            statements.len(),
            time.elapsed().as_millis(),
        ),
    )?;

    if let Some(path) = output_path {
        let file = input.file_name().unwrap_or_default().to_string_lossy();
        let file = file.replace("\r\n", " ").replace(
            ['\r', '\n', '\u{0085}', '\u{000c}', '\u{2028}', '\u{2029}'],
            " ",
        );
        source = format!(
            "# ================================================================\n\
             # pycrv - Python Bytecode Decompiler\n\
             # Maintainer: plfj\n\
             # File : {file}\n\
             # Version : Python {}\n\
             # ================================================================\n\n{source}",
            code.python_version,
        );
        save_source(input, path, &source)?;
        output.line(format_args!("[+] Saved source to: {}", path.display()))?;
    } else {
        output.line("\n--- DECOMPILED PYTHON SOURCE ---")?;
        if source.encode_utf16().count() > 2000 {
            let preview: String = char::decode_utf16(source.encode_utf16().take(2000))
                .map(|character| character.unwrap_or(char::REPLACEMENT_CHARACTER))
                .collect();
            output.line(format_args!("{preview}\n... [truncated]"))?;
        } else {
            output.line(&source)?;
        }
        output.line("--------------------------------\n")?;
    }
    if verify {
        run_verification_suite(input, &source, Some(&code), output)
    } else {
        Ok(0)
    }
}

fn save_source(input: &Path, path: &Path, source: &str) -> io::Result<()> {
    let (destination, permissions) = match path.canonicalize() {
        Ok(destination) => {
            let existing = fs::metadata(&destination)?;
            if destination == input.canonicalize()? || same_file(&existing, &fs::metadata(input)?) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "output refers to the input file",
                ));
            }
            if !existing.is_file() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "output is not a regular file",
                ));
            }
            (destination, Some(existing.permissions()))
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            if path.symlink_metadata().is_ok() {
                return Err(error);
            }
            (path.to_owned(), None)
        }
        Err(error) => return Err(error),
    };
    let parent = destination
        .parent()
        .ok_or_else(|| io::Error::other("output has no parent directory"))?;
    for id in 0..128 {
        let temporary = parent.join(format!(".pycrv-{}-{id}.tmp", std::process::id()));
        match File::create_new(&temporary) {
            Ok(mut file) => {
                let written = (|| {
                    if let Some(permissions) = permissions {
                        file.set_permissions(permissions)?;
                    }
                    file.write_all(source.as_bytes())
                })();
                drop(file);
                let result = written.and_then(|()| fs::rename(&temporary, destination));
                if result.is_err() {
                    drop(fs::remove_file(temporary));
                }
                return result;
            }
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error),
        }
    }
    Err(io::Error::other(
        "could not reserve a temporary output file",
    ))
}

#[cfg(unix)]
fn same_file(a: &Metadata, b: &Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    (a.dev(), a.ino()) == (b.dev(), b.ino())
}

#[cfg(not(unix))]
fn same_file(_: &Metadata, _: &Metadata) -> bool {
    // The rename replaces the destination entry rather than modifying a hard-linked file.
    false
}

fn handle_verify(args: &[OsString], output: &mut Console) -> CliResult<u8> {
    let [original, decompiled] = args else {
        return output.usage("Usage: pycrv verify <original-file> <decompiled-file>");
    };
    run_verification_suite(
        Path::new(original),
        &read_source(Path::new(decompiled))?,
        None,
        output,
    )
}

fn run_verification_suite(
    original: &Path,
    source: &str,
    code: Option<&PythonCodeObject>,
    output: &mut Console,
) -> CliResult<u8> {
    output.colored(33, "[*] Running Strict Verification Suite...")?;
    let mut report = String::new();
    let execution = ExecutionVerifier::verify_execution(original, source, &mut report);
    match &execution {
        Ok(true) => output.colored(32, format_args!("[PASS] {report}"))?,
        Ok(false) => output.colored(31, format_args!("[FAIL] Execution divergence:\n{report}"))?,
        Err(error) => output.colored(31, format_args!("[FAIL] Execution check: {error}"))?,
    }
    output.line("[*] Running Bytecode Instruction Comparison...")?;
    let diff = BytecodeComparer::compare(original, source, code)?;
    if diff.is_identical {
        output.colored(
            32,
            format_args!(
                "[PASS] Bytecode identical: {} instructions matched with 0 differences!",
                diff.total_original,
            ),
        )?;
    } else {
        output.colored(35, format_args!(
            "[FAIL] Bytecode mismatch: {} discrepancies between {} original and {} decompiled instructions.",
            diff.discrepancies.len(), diff.total_original, diff.total_decompiled,
        ))?;
        print_discrepancies(&diff, output)?;
    }
    Ok(execution.map_or(2, |success| u8::from(!success || !diff.is_identical)))
}

fn handle_compare(args: &[OsString], output: &mut Console) -> CliResult<u8> {
    let [original, decompiled] = args else {
        return output.usage("Usage: pycrv compare <original-file> <decompiled-source>");
    };
    let diff = BytecodeComparer::compare(
        Path::new(original),
        &read_source(Path::new(decompiled))?,
        None,
    )?;
    if diff.is_identical {
        output.colored(
            32,
            format_args!(
                "[PASS] Bytecode identical: {} instructions matched with 0 differences.",
                diff.total_original,
            ),
        )?;
        return Ok(0);
    }
    output.colored(35, format_args!(
        "[FAIL] Bytecode mismatch: {} discrepancies between {} original and {} decompiled instructions.",
        diff.discrepancies.len(), diff.total_original, diff.total_decompiled,
    ))?;
    print_discrepancies(&diff, output)?;
    Ok(1)
}

fn read_source(path: &Path) -> io::Result<String> {
    if !fs::metadata(path)?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "candidate is not a regular file",
        ));
    }
    let mut bytes = Vec::new();
    let size = File::open(path)?
        .take(MAX_SOURCE_BYTES + 1)
        .read_to_end(&mut bytes)?;
    if u64::try_from(size).map_or(true, |size| size > MAX_SOURCE_BYTES) {
        return Err(invalid_source("candidate source exceeds 8 MiB"));
    }
    if let Some(bytes) = bytes.strip_prefix(&[0xff, 0xfe, 0, 0]) {
        decode_utf32(bytes, u32::from_le_bytes)
    } else if let Some(bytes) = bytes.strip_prefix(&[0, 0, 0xfe, 0xff]) {
        decode_utf32(bytes, u32::from_be_bytes)
    } else if let Some(bytes) = bytes.strip_prefix(&[0xff, 0xfe]) {
        decode_utf16(bytes, u16::from_le_bytes)
    } else if let Some(bytes) = bytes.strip_prefix(&[0xfe, 0xff]) {
        decode_utf16(bytes, u16::from_be_bytes)
    } else {
        let bytes = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(&bytes);
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(invalid_source)
    }
}

fn invalid_source(error: impl Into<Box<dyn Error + Send + Sync>>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error)
}

fn decode_utf32(bytes: &[u8], decode: fn([u8; 4]) -> u32) -> io::Result<String> {
    bytes
        .chunks(4)
        .map(|bytes| {
            bytes
                .try_into()
                .ok()
                .and_then(|bytes| char::from_u32(decode(bytes)))
                .ok_or_else(|| invalid_source("invalid UTF-32 in candidate source"))
        })
        .collect()
}

fn decode_utf16(bytes: &[u8], decode: fn([u8; 2]) -> u16) -> io::Result<String> {
    if bytes.len() % 2 != 0 {
        return Err(invalid_source(
            "incomplete UTF-16 code unit in candidate source",
        ));
    }
    let units = bytes
        .chunks_exact(2)
        .filter_map(|bytes| bytes.try_into().ok().map(decode));
    char::decode_utf16(units)
        .map(|character| character.map_err(invalid_source))
        .collect()
}

fn print_discrepancies(diff: &DiffResult, output: &mut Console) -> io::Result<()> {
    for discrepancy in diff.discrepancies.iter().take(10) {
        output.colored(35, discrepancy)?;
    }
    if diff.discrepancies.len() > 10 {
        output.colored(
            35,
            format_args!(
                "... and {} more discrepancies.",
                diff.discrepancies.len() - 10
            ),
        )?;
    }
    Ok(())
}

fn handle_batch(args: &[OsString], output: &mut Console) -> CliResult<u8> {
    let [dir] = args else {
        return output.usage("Usage: pycrv batch <directory>");
    };
    let dir = Path::new(dir);
    let files = bytecode_files(dir)?;
    output.line(format_args!(
        "[*] Found {} pyc files in {}",
        files.len(),
        dir.display()
    ))?;
    let mut passed = 0;
    for file in &files {
        write!(
            output.stdout,
            "[-] Decompiling {} ... ",
            file.file_name().unwrap_or_default().to_string_lossy()
        )?;
        output.stdout.flush()?;
        let result = (|| -> CliResult<usize> {
            let code = PyBridge::load(file, None)?;
            let statements = StructuralDecompiler::new(&code).decompile()?;
            PythonEmitter::emit(&statements)?;
            Ok(statements.len())
        })();
        match result {
            Ok(count) => {
                passed += 1;
                output.line(format_args!("OK ({count} stmts)"))?;
            }
            Err(error) => output.line(format_args!("FAIL: {error}"))?,
        }
    }
    output.line(format_args!(
        "[*] Batch result: {passed}/{} decompiled.",
        files.len()
    ))?;
    Ok(u8::from(passed != files.len()))
}

fn bytecode_files(dir: &Path) -> io::Result<Vec<PathBuf>> {
    let mut pending = vec![dir.to_owned()];
    let mut visited = BTreeSet::new();
    let mut files = Vec::new();
    while let Some(dir) = pending.pop() {
        if !visited.insert(dir.canonicalize()?) {
            continue;
        }
        let mut entries = fs::read_dir(dir)?.collect::<Result<Vec<_>, _>>()?;
        entries.sort_unstable_by_key(fs::DirEntry::file_name);
        for entry in entries.into_iter().rev() {
            let path = entry.path();
            let file_type = entry.file_type()?;
            if file_type.is_dir() {
                pending.push(path);
            } else if file_type.is_file()
                && path
                    .extension()
                    .is_some_and(|suffix| suffix.eq_ignore_ascii_case(OsStr::new("pyc")))
            {
                files.push(path);
            }
        }
    }
    files.sort_unstable();
    Ok(files)
}

fn handle_inspect(args: &[OsString], output: &mut Console) -> CliResult<u8> {
    let [path] = args else {
        return output.usage("Usage: pycrv inspect <path>");
    };
    let code = PyBridge::load(Path::new(path), None)?;
    let cfg = ControlFlowGraph::build(&code)?;
    let dom = DominatorTree::new(&cfg)?;
    let scopes = ExceptionScope::analyze(&cfg, &dom)?;
    output.line(format_args!(
        "[+] CFG Blocks: {}, Scopes: {}",
        cfg.blocks.len(),
        scopes.len()
    ))?;
    for scope in &scopes {
        let finally = if scope.has_finally() { "True" } else { "False" };
        let exit = scope
            .exit_block
            .map_or_else(String::new, |id| id.0.to_string());
        output.line(format_args!(
            "Scope #{}: [{}..{}) Handlers: {}, Finally: {finally}, Exit: #{exit}",
            scope.id.0,
            scope.start_offset,
            scope.end_offset,
            scope.handlers.len(),
        ))?;
    }
    Ok(0)
}
