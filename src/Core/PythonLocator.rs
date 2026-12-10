//! Discovery of a `CPython` interpreter.

use std::fs::{self, File};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use super::process_output;

type PythonPreference = (PathBuf, String, Option<String>);
pub(crate) type PythonRequest = (PythonPreference, Option<u16>);

/// Selects a `CPython` interpreter from a path or a version hint.
pub struct PythonLocator;

impl PythonLocator {
    /// Recognized `CPython` magic numbers and their major and minor versions.
    pub const MAGIC_VERSIONS: [(u16, &'static str); 8] = [
        (3413, "3.8"),
        (3425, "3.9"),
        (3439, "3.10"),
        (3495, "3.11"),
        (3531, "3.12"),
        (3571, "3.13"),
        (3627, "3.14"),
        (3666, "3.15"),
    ];

    /// Returns the preferred command and requested version, without launching an interpreter.
    pub fn resolve(path: &Path, version_hint: Option<&str>) -> (PathBuf, String, Option<String>) {
        Self::request(path, version_hint).0
    }

    pub(crate) fn request(path: &Path, version_hint: Option<&str>) -> PythonRequest {
        let magic = Self::read_magic(path);
        let version = magic.and_then(|magic| {
            Self::MAGIC_VERSIONS
                .iter()
                .find_map(|&(value, version)| (value == magic).then_some(version))
        });
        (Self::resolve_version(version.or(version_hint)), magic)
    }

    pub(crate) fn is_bytecode_path(path: &Path) -> bool {
        path.extension()
            .is_some_and(|suffix| suffix.eq_ignore_ascii_case("pyc"))
            || path
                .file_name()
                .is_some_and(|name| name.eq_ignore_ascii_case(".pyc"))
    }

    fn read_magic(path: &Path) -> Option<u16> {
        if !Self::is_bytecode_path(path)
            || !fs::metadata(path).is_ok_and(|metadata| metadata.is_file())
        {
            return None;
        }

        let mut header = [0; 4];
        File::open(path).ok()?.read_exact(&mut header).ok()?;
        let [low, high, b'\r', b'\n'] = header else {
            return None;
        };
        Some(u16::from_le_bytes([low, high]))
    }

    /// Resolves a version hint using its first two dot-separated components.
    pub fn resolve_version(version: Option<&str>) -> (PathBuf, String, Option<String>) {
        let Some(major_minor) = version.and_then(Self::major_minor).map(str::to_owned) else {
            return ("python".into(), String::new(), None);
        };

        if major_minor == "3.12" {
            return ("python".into(), String::new(), Some(major_minor));
        }
        ("py".into(), format!("-{major_minor}"), Some(major_minor))
    }

    /// Finds a working `CPython` command for a source or bytecode file.
    ///
    /// If no candidate matches and any probe times out, returns
    /// [`io::ErrorKind::TimedOut`] instead of [`io::ErrorKind::NotFound`].
    pub fn find(path: &Path, version_hint: Option<&str>) -> io::Result<(PathBuf, String)> {
        Self::find_interpreter(&Self::request(path, version_hint))
    }

    pub(crate) fn major_minor(version: &str) -> Option<&str> {
        let (major, rest) = version.split_once('.')?;
        let minor = rest.split('.').next()?;
        if major.is_empty()
            || minor.is_empty()
            || !major
                .bytes()
                .chain(minor.bytes())
                .all(|byte| byte.is_ascii_digit())
        {
            return None;
        }
        version.get(..major.len() + 1 + minor.len())
    }

    pub(crate) fn find_interpreter(request: &PythonRequest) -> io::Result<(PathBuf, String)> {
        let ((preferred, argument, version), magic) = request;
        let requested = version.as_deref().unwrap_or("3");
        if version.is_some() && !Self::is_supported(requested) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("unsupported CPython version {requested}"),
            ));
        }
        let explicit = version
            .as_ref()
            .map(|version| PathBuf::from(format!("python{version}")));
        let mut candidates = Vec::new();
        let mut add = |program, arg| {
            let candidate = (program, arg);
            if !candidates.contains(&candidate) {
                candidates.push(candidate);
            }
        };
        if cfg!(unix) && preferred == Path::new("py") {
            if let Some(program) = &explicit {
                add(program.clone(), String::new());
            }
        }
        add(preferred.clone(), argument.clone());
        if let Some(program) = explicit {
            add(program, String::new());
            add(PathBuf::from("py"), format!("-{requested}"));
        }
        add(PathBuf::from("python"), String::new());
        add(PathBuf::from("python3"), String::new());
        if version.is_none() {
            add(PathBuf::from("py"), "-3".to_owned());
        }

        let mut failures = Vec::new();
        let mut failure_kind = io::ErrorKind::NotFound;
        for (program, argument) in candidates {
            match Self::probe(&program, &argument, version.as_deref(), *magic) {
                Ok(()) => return Ok((program, argument)),
                Err(error) => {
                    if error.kind() == io::ErrorKind::TimedOut {
                        failure_kind = io::ErrorKind::TimedOut;
                    }
                    let command = if argument.is_empty() {
                        program.display().to_string()
                    } else {
                        format!("{} {argument}", program.display())
                    };
                    failures.push(format!("{command}: {error}"));
                }
            }
        }
        Err(io::Error::new(
            failure_kind,
            format!(
                "could not find CPython {requested} ({})",
                failures.join("; ")
            ),
        ))
    }

    fn probe(
        program: &Path,
        argument: &str,
        version: Option<&str>,
        magic: Option<u16>,
    ) -> io::Result<()> {
        let mut command = Command::new(program);
        if !argument.is_empty() {
            command.arg(argument);
        }
        command.stdin(Stdio::null()).args([
            "-I",
            "-S",
            "-c",
            "import importlib.util, sys; print(sys.implementation.name, \
             '%d.%d' % sys.version_info[:2], int.from_bytes(importlib.util.MAGIC_NUMBER[:2], 'little'))",
        ]);
        let output = process_output::capture(&mut command, None, Duration::from_secs(10), 4096)?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            let status = output.status;
            let detail = stderr.trim().lines().next();
            return Err(io::Error::other(detail.map_or_else(
                || status.to_string(),
                |detail| format!("{status}: {detail}"),
            )));
        }
        let identity = String::from_utf8_lossy(&output.stdout);
        let mut fields = identity.split_whitespace();
        if let (Some("cpython"), Some(actual), Some(actual_magic), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        {
            if version.map_or_else(|| Self::is_supported(actual), |version| actual == version) {
                if let Some(magic) = magic {
                    if actual_magic.parse() != Ok(magic) {
                        return Err(io::Error::other(format!(
                            "bytecode magic {actual_magic} does not match {magic}"
                        )));
                    }
                }
                return Ok(());
            }
        }
        Err(io::Error::other(format!("reported {:?}", identity.trim())))
    }

    pub(crate) fn is_supported(version: &str) -> bool {
        Self::MAGIC_VERSIONS
            .iter()
            .any(|&(_, supported)| supported == version)
    }
}

#[cfg(test)]
mod tests {
    use super::PythonLocator;

    #[test]
    fn resolves_version_hints_for_supported_minors() {
        for minor in 8..=15 {
            let version = format!("3.{minor}");
            let (_, arg, resolved) = PythonLocator::resolve_version(Some(&format!("{version}.1")));
            assert_eq!(resolved.as_deref(), Some(version.as_str()));
            match minor {
                12 => assert_eq!(arg, ""),
                _ => assert_eq!(arg, format!("-{version}")),
            }
        }
    }
}
