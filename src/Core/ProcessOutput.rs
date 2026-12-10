//! Bounded output capture for Python subprocesses.

use std::io::{self, Read, Write};
use std::process::{Child, ChildStderr, ChildStdout, Command, Output, Stdio};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::thread;
use std::time::{Duration, Instant};

const STDERR_LIMIT: u64 = 1024 * 1024;

pub(crate) fn capture(
    command: &mut Command,
    input: Option<&str>,
    timeout: Duration,
    stdout_limit: u64,
) -> io::Result<Output> {
    #[cfg(windows)]
    if input.is_none() {
        let (stdout, child_stdout) = windows_output_pipe()?;
        let (stderr, child_stderr) = windows_output_pipe()?;
        let child = command.stdout(child_stdout).stderr(child_stderr).spawn();
        // Close the command's copies of the writing handles after spawning.
        command.stdout(Stdio::piped()).stderr(Stdio::piped());
        return capture_child(child?, timeout, |child, deadline| {
            collect_direct(child, stdout, stderr, deadline, stdout_limit)
        });
    }

    if input.is_some() {
        command.stdin(Stdio::piped());
    }
    let child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    capture_child(child, timeout, |child, deadline| {
        #[cfg(unix)]
        if input.is_none() {
            use rustix::fs::{OFlags, fcntl_getfl, fcntl_setfl};

            let (stdout, stderr) = take_output(child)?;
            fcntl_setfl(&stdout, fcntl_getfl(&stdout)? | OFlags::NONBLOCK)?;
            fcntl_setfl(&stderr, fcntl_getfl(&stderr)? | OFlags::NONBLOCK)?;
            return collect_direct(child, stdout, stderr, deadline, stdout_limit);
        }
        collect(child, input, deadline, stdout_limit)
    })
}

fn capture_child(
    mut child: Child,
    timeout: Duration,
    collect: impl FnOnce(&mut Child, Instant) -> io::Result<Output>,
) -> io::Result<Output> {
    let result = collect(&mut child, Instant::now() + timeout);
    if result.is_err() {
        drop(child.kill());
        drop(child.wait());
    }
    result
}

#[cfg(windows)]
fn windows_output_pipe() -> io::Result<(impl Read, Stdio)> {
    use interprocess::os::windows::named_pipe::{PipeListenerOptions, pipe_mode};
    use std::fs::OpenOptions;
    use std::hash::{BuildHasher, RandomState};
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT_PIPE: AtomicU64 = AtomicU64::new(0);
    let id = RandomState::new().hash_one(NEXT_PIPE.fetch_add(1, Ordering::Relaxed));
    let path = format!(r"\\.\pipe\pycrv-{}-{id:016x}", std::process::id());
    let listener = PipeListenerOptions::new()
        .path(path.as_str())
        .nonblocking(true)
        .input_buffer_size_hint(64 * 1024)
        .create_recv_only::<pipe_mode::Bytes>()?;
    // The child's standard streams need blocking handles without overlapped I/O.
    let writer = OpenOptions::new().write(true).open(path)?;
    Ok((listener.accept()?, writer.into()))
}

#[cfg(any(unix, windows))]
fn collect_direct(
    child: &mut Child,
    mut stdout_pipe: impl Read,
    mut stderr_pipe: impl Read,
    deadline: Instant,
    stdout_limit: u64,
) -> io::Result<Output> {
    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    loop {
        // Sample the deadline before checking for exit so that a scheduling
        // delay after try_wait does not make its status stale at the deadline.
        let expired = Instant::now() >= deadline;
        let status = child.try_wait()?;
        let sizes = (stdout.len(), stderr.len());
        read_available(&mut stdout_pipe, &mut stdout, stdout_limit, "stdout")?;
        read_available(&mut stderr_pipe, &mut stderr, STDERR_LIMIT, "stderr")?;
        if let Some(status) = status {
            // All of the direct child's output is now readable, even if a
            // descendant still has a write end open.
            return Ok(Output {
                status,
                stdout,
                stderr,
            });
        }
        if expired {
            return Err(timed_out());
        }
        if sizes == (stdout.len(), stderr.len()) {
            thread::sleep(Duration::from_millis(5));
        }
    }
}

#[cfg(any(unix, windows))]
fn read_available(pipe: impl Read, bytes: &mut Vec<u8>, limit: u64, name: &str) -> io::Result<()> {
    let remaining = limit.saturating_add(1).saturating_sub(bytes.len() as u64);
    match pipe.take(remaining).read_to_end(bytes) {
        Err(error) if error.kind() != io::ErrorKind::WouldBlock => return Err(error),
        _ => {}
    }
    check_limit(bytes.len(), limit, name)
}

fn take_output(child: &mut Child) -> io::Result<(ChildStdout, ChildStderr)> {
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| io::Error::other("missing Python stdout"))?;
    let stderr = child
        .stderr
        .take()
        .ok_or_else(|| io::Error::other("missing Python stderr"))?;
    Ok((stdout, stderr))
}

enum Pipe {
    Stdin,
    Stdout(Vec<u8>),
    Stderr(Vec<u8>),
}

fn collect(
    child: &mut Child,
    input: Option<&str>,
    deadline: Instant,
    stdout_limit: u64,
) -> io::Result<Output> {
    let (stdout, stderr) = take_output(child)?;
    let (sender, receiver) = mpsc::channel();
    let out_sender = sender.clone();
    let err_sender = sender.clone();
    thread::Builder::new().spawn(move || {
        drop(out_sender.send(read(stdout, stdout_limit, "stdout").map(Pipe::Stdout)));
    })?;
    thread::Builder::new().spawn(move || {
        drop(err_sender.send(read(stderr, STDERR_LIMIT, "stderr").map(Pipe::Stderr)));
    })?;
    let mut stdin_error = None;
    if let Some(text) = input {
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| io::Error::other("missing Python stdin"))?;
        let text = text.to_owned();
        let sender = sender.clone();
        thread::Builder::new().spawn(move || {
            let result = stdin.write_all(text.as_bytes());
            drop(stdin);
            drop(sender.send(result.map(|()| Pipe::Stdin)));
        })?;
    }
    drop(sender);
    let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
    for _ in 0..(2 + usize::from(input.is_some())) {
        let result = receiver
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .map_err(|error| match error {
                RecvTimeoutError::Timeout => timed_out(),
                RecvTimeoutError::Disconnected => io::Error::other("Python output reader stopped"),
            })?;
        match result {
            Ok(Pipe::Stdout(bytes)) => stdout = bytes,
            Ok(Pipe::Stderr(bytes)) => stderr = bytes,
            Ok(Pipe::Stdin) => {}
            Err(error) if error.kind() == io::ErrorKind::BrokenPipe => stdin_error = Some(error),
            Err(error) => return Err(error),
        }
    }
    loop {
        let expired = Instant::now() >= deadline;
        if let Some(status) = child.try_wait()? {
            if status.success() {
                if let Some(error) = stdin_error {
                    return Err(error);
                }
            }
            return Ok(Output {
                status,
                stdout,
                stderr,
            });
        }
        if expired {
            return Err(timed_out());
        }
        thread::sleep(Duration::from_millis(5));
    }
}

fn read(pipe: impl Read, limit: u64, name: &str) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let size = pipe.take(limit.saturating_add(1)).read_to_end(&mut bytes)?;
    check_limit(size, limit, name)?;
    Ok(bytes)
}

fn check_limit(size: usize, limit: u64, name: &str) -> io::Result<()> {
    if u64::try_from(size).map_or(true, |size| size > limit) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("Python {name} exceeds {limit} bytes"),
        ));
    }
    Ok(())
}

fn timed_out() -> io::Error {
    io::Error::new(io::ErrorKind::TimedOut, "Python execution timed out")
}

#[cfg(all(test, any(unix, windows)))]
mod tests {
    use super::{Command, Duration, capture, io};
    use crate::core::python_locator::PythonLocator;
    use crate::core::temporary_directory::TemporaryDirectory;
    use std::path::Path;

    #[test]
    fn captures_direct_child_that_leaves_a_pipe_open() {
        let (interpreter, argument) = match PythonLocator::find(Path::new("fixture.py"), None) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => return,
            result => result.expect("probe CPython"),
        };
        let mut command = Command::new(interpreter);
        if !argument.is_empty() {
            command.arg(argument);
        }
        let directory =
            TemporaryDirectory::new("inherited_pipes").expect("create pipe hold marker");
        let script = r"
import subprocess, sys

# Keep the inherited pipes open until the Rust test releases this directory.
# Stop after a minute if the test process is interrupted.
hold = '''
import os, sys, time
for _ in range(600):
    if not os.path.isdir(sys.argv[1]):
        break
    time.sleep(0.1)
'''
subprocess.Popen([sys.executable, '-I', '-S', '-c', hold, sys.argv[1]],
                 stdout=sys.stdout, stderr=sys.stderr)
sys.stdout.write('stdout')
sys.stderr.write('stderr')
";
        let output = capture(
            command
                .args(["-I", "-S", "-c", script])
                .arg(directory.path()),
            None,
            Duration::from_secs(30),
            1024,
        )
        .expect("capture direct child's output");
        assert!(output.status.success());
        assert_eq!(output.stdout, b"stdout");
        assert_eq!(output.stderr, b"stderr");
    }
}
