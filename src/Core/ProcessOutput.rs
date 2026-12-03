//! Bounded output capture for Python subprocesses.

use std::io::{self, Read, Write};
use std::process::{Child, Command, Output, Stdio};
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
    if input.is_some() {
        command.stdin(Stdio::piped());
    }
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let result = collect(&mut child, input, Instant::now() + timeout, stdout_limit);
    if result.is_err() {
        drop(child.kill());
        drop(child.wait());
    }
    result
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
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| io::Error::other("missing Python stdout"))?;
    let stderr = child
        .stderr
        .take()
        .ok_or_else(|| io::Error::other("missing Python stderr"))?;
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
        if Instant::now() >= deadline {
            return Err(timed_out());
        }
        thread::sleep(Duration::from_millis(5));
    }
}

fn read(pipe: impl Read, limit: u64, name: &str) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let size = pipe.take(limit + 1).read_to_end(&mut bytes)?;
    if u64::try_from(size).map_or(true, |size| size > limit) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("Python {name} exceeds {limit} bytes"),
        ));
    }
    Ok(bytes)
}

fn timed_out() -> io::Error {
    io::Error::new(io::ErrorKind::TimedOut, "Python execution timed out")
}
