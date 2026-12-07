//! Comparison of execution results.

use std::fs;
use std::io;
use std::path::Path;
use std::process::{Command, Output};
use std::time::Duration;

use crate::core::process_output;
use crate::core::py_bridge::PyBridge;
use crate::core::python_locator::PythonLocator;
use crate::core::temporary_directory::TemporaryDirectory;

/// Captured exit status and output of a Python invocation.
#[derive(Debug)]
pub struct RunResult {
    /// Process exit code.
    pub exit_code: i32,
    /// Captured standard output.
    pub std_out: String,
    /// Captured standard error.
    pub std_err: String,
}

/// Compares the execution of the original and decompiled programs.
pub struct ExecutionVerifier;

impl ExecutionVerifier {
    /// Executes both programs and returns whether their exit status and output match.
    pub fn verify_execution(
        original_path: &Path,
        decompiled_source: &str,
        report: &mut String,
    ) -> io::Result<bool> {
        let original = std::path::absolute(original_path)?;
        if !fs::metadata(&original)?.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "original is not a regular file",
            ));
        }
        let directory = TemporaryDirectory::new("exec")?;
        let candidate = directory.path().join("candidate.py");
        fs::write(&candidate, decompiled_source)?;
        Self::verify_paths(&original, &candidate, report)
    }

    fn verify_paths(
        original_path: &Path,
        temp_decompiled_py: &Path,
        report: &mut String,
    ) -> io::Result<bool> {
        let python = PythonLocator::request(original_path, None);
        let is_bytecode = PythonLocator::is_bytecode_path(original_path);
        if is_bytecode && python.1.is_none() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "execution verification requires a standard .pyc header; use compare for headerless bytecode",
            ));
        }
        let (interpreter, version_arg) = PythonLocator::find_interpreter(&python)?;
        if is_bytecode {
            PyBridge::check_bytecode(original_path, &python)
                .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
        }
        let orig_res = Self::run_python(original_path, &interpreter, &version_arg)?;
        let decomp_res = Self::run_python(temp_decompiled_py, &interpreter, &version_arg)?;
        if orig_res.status != decomp_res.status {
            *report = format!(
                "[EXIT CODE MISMATCH] Original={}, Decompiled={}\nOriginal Err:\n{}\nDecompiled Err:\n{}",
                orig_res.status,
                decomp_res.status,
                String::from_utf8_lossy(&orig_res.stderr),
                String::from_utf8_lossy(&decomp_res.stderr),
            );
            return Ok(false);
        }
        if orig_res.status.code().is_none() {
            *report = format!(
                "Both Python processes terminated without an exit code: {}",
                orig_res.status
            );
            return Ok(false);
        }
        let orig_out = normalize_stdout(&orig_res.stdout);
        let decomp_out = normalize_stdout(&decomp_res.stdout);
        if !orig_out.eq(decomp_out) {
            let orig_out = String::from_utf8_lossy(&orig_res.stdout).replace("\r\n", "\n");
            let decomp_out = String::from_utf8_lossy(&decomp_res.stdout).replace("\r\n", "\n");
            *report = format!(
                "[OUTPUT MISMATCH]\n--- Original ({} chars) ---\n{}\n--- Decompiled ({} chars) ---\n{}",
                orig_out.encode_utf16().count(),
                Self::truncate(&orig_out, 500),
                decomp_out.encode_utf16().count(),
                Self::truncate(&decomp_out, 500),
            );
            return Ok(false);
        }
        "Execution matched: exit status and stdout".clone_into(report);
        Ok(true)
    }

    fn run_python(target_path: &Path, interpreter: &Path, version_arg: &str) -> io::Result<Output> {
        let mut command = Command::new(interpreter);
        if !version_arg.is_empty() {
            command.arg(version_arg);
        }
        command.arg("--").arg(std::path::absolute(target_path)?);
        process_output::capture(&mut command, None, Duration::from_secs(60), 8 * 1024 * 1024)
            .map_err(|error| {
                io::Error::new(
                    error.kind(),
                    format!(
                        "could not execute {} with {}: {error}",
                        target_path.display(),
                        interpreter.display(),
                    ),
                )
            })
    }

    fn truncate(text: &str, max_len: usize) -> String {
        let mut len = 0;
        for (offset, ch) in text.char_indices() {
            len += ch.len_utf16();
            if len > max_len {
                let prefix: String = text
                    .char_indices()
                    .take_while(|&(index, _)| index < offset)
                    .map(|(_, ch)| ch)
                    .collect();
                return format!("{prefix}... [truncated]");
            }
        }
        text.to_owned()
    }
}

fn normalize_stdout(stdout: &[u8]) -> impl Iterator<Item = u8> + '_ {
    let mut bytes = stdout.iter().copied().peekable();
    std::iter::from_fn(move || match bytes.next()? {
        b'\r' if bytes.peek() == Some(&b'\n') => bytes.next(),
        byte => Some(byte),
    })
}

#[cfg(test)]
mod tests {
    use super::{ExecutionVerifier, TemporaryDirectory, fs, io};

    #[test]
    fn rejects_headerless_bytecode_as_an_execution_match() {
        let directory = TemporaryDirectory::new("exec-test").expect("create temporary directory");
        let path = directory.path().join(".pyc");
        fs::write(&path, b"headerless bytecode").expect("write bytecode fixture");
        let error =
            ExecutionVerifier::verify_execution(&path, "raise SystemExit(1)\n", &mut String::new())
                .expect_err("execution check requires a standard .pyc header");
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }
}
