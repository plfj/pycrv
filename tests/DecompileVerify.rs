//! End-to-end verification of source recovered from compiled fixtures.

use std::env;
use std::fs;
use std::io;
use std::path::Path;
use std::process::Command;

use pycrv::core::python_locator::PythonLocator;

#[path = "../src/Core/TemporaryDirectory.rs"]
mod temporary_directory;
use temporary_directory::TemporaryDirectory;

const FIXTURES: &[(&str, Option<&str>)] = &[
    ("behavior/cases/v38_posonly.py", None),
    ("native/class_metadata.py", None),
    ("native/nested_exception_returns.py", Some("3.10")),
];
const COMPILE: &str = "import py_compile, sys; \
    py_compile.compile(sys.argv[1], cfile=sys.argv[2], doraise=True, optimize=0)";

#[test]
fn decompile_pyc_with_verify() -> io::Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let required = env::var("PYCRV_REQUIRED_CPYTHON").ok();
    let (python, version_arg) = match PythonLocator::find(&root, required.as_deref()) {
        Err(error) if required.is_none() && error.kind() == io::ErrorKind::NotFound => {
            return Ok(());
        }
        result => result?,
    };

    let compiler = || {
        let mut compiler = Command::new(&python);
        if !version_arg.is_empty() {
            compiler.arg(&version_arg);
        }
        compiler.args(["-I", "-S", "-B"]);
        compiler
    };
    for &(fixture, version) in FIXTURES {
        if version.is_some() && version != required.as_deref() {
            continue;
        }
        let directory = TemporaryDirectory::new("decompile_verify")?;
        let bytecode = directory.path().join("input.pyc");
        let compiled = compiler()
            .args(["-c", COMPILE])
            .arg(root.join(fixture))
            .arg(&bytecode)
            .output()?;
        assert!(
            compiled.status.success(),
            "{fixture}: py_compile failed ({}):\n{}",
            compiled.status,
            String::from_utf8_lossy(&compiled.stderr),
        );
        verify(&bytecode, Path::new(fixture))?;
    }

    let directory = TemporaryDirectory::new("decompile_generated")?;
    let generated = compiler()
        .arg(root.join("verify/generate_cases.py"))
        .arg(directory.path())
        .output()?;
    assert!(
        generated.status.success(),
        "generate_cases.py failed ({}):\n{}",
        generated.status,
        String::from_utf8_lossy(&generated.stderr),
    );
    let mut bytecodes = fs::read_dir(directory.path())?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<io::Result<Vec<_>>>()?;
    bytecodes.retain(|path| path.extension().is_some_and(|extension| extension == "pyc"));
    bytecodes.sort();
    assert!(!bytecodes.is_empty(), "no generated .pyc fixtures");
    for bytecode in bytecodes {
        verify(&bytecode, &bytecode)?;
    }
    Ok(())
}

fn verify(bytecode: &Path, fixture: &Path) -> io::Result<()> {
    let recovered = bytecode.with_extension("recovered.py");
    let output = Command::new(env!("CARGO_BIN_EXE_pycrv"))
        .env("PYTHONOPTIMIZE", "0")
        .arg("decompile")
        .arg(bytecode)
        .arg("-o")
        .arg(&recovered)
        .arg("--verify")
        .output()?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success()
            && recovered.is_file()
            && stdout.contains("[PASS] Execution matched")
            && stdout.contains("[PASS] Bytecode identical"),
        "{}: decompile --verify failed ({}) or did not report both checks:\n{stdout}{}",
        fixture.display(),
        output.status,
        String::from_utf8_lossy(&output.stderr),
    );
    Ok(())
}
