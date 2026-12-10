# pycrv: Python .pyc decompiler and bytecode verifier

pycrv is a Rust command-line tool and library that decompiles Python `.pyc` files into readable `.py` source for CPython 3.8–3.15.

[![CI status](https://github.com/plfj/pycrv/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/plfj/pycrv/actions/workflows/ci.yml)
[![Rust 1.85 or later](https://img.shields.io/badge/Rust-1.85%2B-CE412B)](#requirements)
[![CPython 3.8–3.15](https://img.shields.io/badge/CPython-3.8%E2%80%933.15-3776AB)](#supported-versions)
[![Windows, Linux, and macOS](https://img.shields.io/badge/platform-Windows%20%7C%20Linux%20%7C%20macOS-lightgrey)](#setup-and-build)

Use it on Windows, Linux, or macOS to recover source, inspect Python bytecode control flow, and check whether the recovered source recompiles to matching bytecode. The identity check covers nested code objects, so it can detect differences inside functions and comprehensions even when the module's instructions match.

[Decompile a `.pyc` file](#quick-start) · [Supported CPython versions](#supported-versions) · [CLI commands](#cli-reference) · [Bytecode verification](#verification-guide) · [Rust library](#using-the-rust-library) · [Benchmarks](#cli-benchmarks) · [FAQ](#faq)

## Original author and attribution

**hngocuyen** created [pycrune](https://github.com/hngocuyen/pycrune), the foundational C# implementation from which pycrv was translated into Rust. Thanks to hngocuyen for the original work. See [NOTICE](NOTICE) for the attribution included with pycrv distributions.

## Quick start

### Decompile a `.pyc` file to Python source

Install [Rust and a matching CPython interpreter](#setup-and-build), plus [GNU Make and Bash](#requirements) for the commands below. The interpreter must match the version and magic number of your `.pyc` file. Clone the repository, then replace `input.pyc` with the path to your compiled file:

```sh
git clone https://github.com/plfj/pycrv.git
cd pycrv
make build
make run ARGS="decompile input.pyc -o recovered.py"
make run ARGS="compare input.pyc recovered.py"
```

The [`decompile`](#decompile) command writes the recovered Python source to `recovered.py`. The [`compare`](#compare) command recompiles it and checks [bytecode identity](#bytecode-identity) without running either program. For a trusted input, add `--verify` to `decompile` to also compare the programs' output and exit status.

To try pycrv without an existing `.pyc`, follow the [worked example](#worked-example). If GNU Make or Bash is unavailable, [build and run with Cargo instead](#build-with-cargo-instead).

## Table of contents

1. [Overview](#overview)
2. [Design goals](#design-goals)
3. [Supported CPython versions](#supported-versions)
4. [Feature matrix](#feature-matrix)
5. [How it works](#how-it-works)
6. [Core data model](#core-data-model)
7. [Mathematical foundations](#mathematical-foundations)
8. [Architecture and library usage](#architecture-and-library-usage)
9. [Requirements](#requirements)
10. [Setup and build](#setup-and-build)
11. [Build from source](#build-from-source)
12. [Command-line reference](#cli-reference)
13. [Bytecode and execution verification](#verification-guide)
14. [Interpreter resolution](#interpreter-resolution)
15. [Performance](#performance)
16. [Troubleshooting](#troubleshooting)
17. [FAQ](#faq)
18. [Appendix A: Context-manager protocols](#appendix-a-context-manager-protocols)
19. [Appendix B: Exception tables](#appendix-b-exception-tables)
20. [Appendix C: Magic numbers and bytecode headers](#appendix-c-magic-numbers-and-bytecode-headers)
21. [Appendix D: Glossary](#appendix-d-glossary)
22. [Contributing](#contributing)
23. [License](#license)

## Overview

Different source files can compile to identical bytecode. pycrv reconstructs source from the instructions, symbolic stack, and exception-handling layout, then uses the compiler to check the reconstruction. The normalized bytecode comparison is the acceptance criterion for identity.

For a single file, use [`decompile`](#decompile) to recover source, [`compare`](#compare) to check it, or [`inspect`](#inspect) to summarize the bytecode's basic blocks and exception ranges. For a directory, [`batch`](#batch) reports which `.pyc` files can be decompiled and emitted. The same decoder, decompiler, emitter, and comparer are available as a [Rust library](#using-the-rust-library).

Bytecode retains information such as literal values, local and closure names, and nested code objects. Comments, whitespace, and some source-level choices are lost during compilation. A successful `compare` establishes identity under the [comparison rules](#bytecode-identity) even when the recovered text looks different.

The name combines `pyc` for Python bytecode, `r` for Rust, and `rv` for reverse engineering.

## Design goals

- **Check the reconstruction with CPython.** Recompile with the same CPython major and minor version, compare the instructions and metadata in order, and report differences inside nested code objects.
- **Recover structure from the bytecode.** Use stack effects, branch destinations, exception ranges, and compiler metadata to recover suites and expressions. For example, an inlined call to `__exit__` can mark a path out of a `with` body.
- **Keep version differences explicit.** Normalize operations shared across dialects, such as arithmetic, and recognize distinct layouts where the compiler changed its control-flow protocol.
- **Report unsupported input.** Use checked offsets, bounded traversal, and typed failures for cases such as unsupported opcodes, malformed ranges, or symbolic stack underflow.

## Supported versions

pycrv supports CPython 3.8 through 3.15 bytecode. The magic number in the `.pyc` header identifies the bytecode format and lets pycrv select a matching interpreter. The version table shows the first two bytes of that magic as a little-endian integer. The listed versions use a standard [16-byte header](#appendix-c-magic-numbers-and-bytecode-headers) before the marshal payload.

| CPython | Magic (decimal) | Unix command | Windows command | Bytecode notes |
|---|---:|---|---|---|
| 3.8 | 3413 | `python3.8` | `py -3.8` | Legacy block stack |
| 3.9 | 3425 | `python3.9` | `py -3.9` | Legacy block stack |
| 3.10 | 3439 | `python3.10` | `py -3.10` | Legacy block stack, structural pattern matching |
| 3.11 | 3495 | `python3.11` | `py -3.11` | Exception tables, `BEFORE_WITH`, exception groups |
| 3.12 | 3531 | `python3.12` | `py -3.12` | Inlined comprehensions, type parameters |
| 3.13 | 3571 | `python3.13` | `py -3.13` | Fused local-variable instructions |
| 3.14 | 3627 | `python3.14` | `py -3.14` | `LOAD_SPECIAL` for context managers |
| 3.15 | 3666 | `python3.15` | `py -3.15` | `LOAD_SPECIAL` for context managers |

See [Interpreter resolution](#interpreter-resolution) for candidate order. A CPython prerelease can have a different magic number from other builds of the same minor version; use an interpreter with the same magic as your input.

### Language features

| Area | Examples of recovered constructs |
|---|---|
| Expressions | Operators, short-circuit conditions, conditional expressions, calls with positional and keyword spreads, attributes, slicing, f-strings, and container literals |
| Assignment and imports | Chained and augmented assignments, starred unpacking, and `import` / `from` |
| Structured flow | `if` / `elif` / `else`, `for` and `while` with optional `else`, `break`, `continue`, and `return` |
| Functions and classes | Functions, lambdas, classes, decorators, parameter defaults, annotations, closures, `global`, and `nonlocal` |
| Iteration | Comprehensions and generator expressions with filters (including chained comparisons), `yield`, `yield from`, coroutines, and `async for` |
| Exceptions and resources | Nested `try` / `except` / `else` / `finally`, `with`, and `async with`, including returns through cleanup |
| Version-specific syntax | `match` / `case` with guards (3.10+), `except*` (3.11+), type parameters and aliases (3.12+), and type parameter defaults (3.13+) |

Coverage depends on the compiler's exact instruction layout. Use `compare` to test a recovered file and [Troubleshooting](#troubleshooting) to investigate a shape the decompiler cannot reconstruct.

## Feature matrix

| Capability | CLI | Rust API | Notes |
|---|---|---|---|
| Decompile a `.pyc` | `decompile` | `PyBridge::load`, `StructuralDecompiler`, `PythonEmitter` | Loads a marshaled code object |
| Decompile Python source | `decompile` | `PyBridge::load` or `PyBridge::load_source`, then decompile and emit | Compiles first |
| Compare normalized bytecode | `compare` | `BytecodeComparer` | Recursively compares nested code objects without executing either program |
| Compare runtime results | `verify`, `decompile --verify` | `ExecutionVerifier` | Runs both programs and compares stdout and exit status |
| Check a directory | `batch` | Repeated load, decompile, and emit | Reports per-file results in sorted path order |
| Inspect control flow | `inspect` | `ControlFlowGraph`, `DominatorTree`, `ExceptionScope` | Summarizes blocks and handler scopes for the loaded code object |
| Find the interpreter | Automatic | `PythonLocator` | Probes matching CPython commands using the `.pyc` magic or a library version hint for source |
| Reuse a bridge subprocess | Automatic | `PyBridge` | Each Rust thread caches a bridge per interpreter request |

## How it works

```text
.pyc or .py
    -> PythonLocator + PyBridge
    -> PythonCodeObject
    -> StructuralDecompiler + SyntheticCleanupPass
    -> PythonEmitter
    -> reconstructed .py
         |-> CPython compile -> BytecodeComparer -> identity diagnostics
         `-> run in CPython  -> ExecutionVerifier -> stdout and exit status
```

### Loading and normalization

1. `PythonLocator` selects a CPython command. A standard `.pyc` requires an exact magic match; recognized magic also selects the minor version. For `.py` input the CLI uses the first supported CPython it finds.
2. `PyBridge` uses the interpreter's `marshal` and `dis` modules to load and disassemble a `.pyc`. For source input it passes the file's bytes to `compile`, which interprets any Python source encoding declaration. For headerless `.pyc` input it tries common payload offsets and searches a bounded prefix of the file.
3. The Python bridge serializes the instructions, constants, metadata, exception entries, and nested code objects to JSON. Rust decodes this into `PythonCodeObject` and normalizes the opcodes for its version.

For example, legacy `BINARY_ADD` becomes `BINARY_OP` for `+`, and fused `STORE_FAST_LOAD_FAST` becomes a store followed by a load. The parts retain the original byte offset. Legacy `JUMP_IF_TRUE_OR_POP` and `JUMP_IF_FALSE_OR_POP` split into a copy, a conditional jump that retains the target, and an operand-free pop. The decompiler resolves a branch to the first normalized instruction at its target offset to preserve execution order.

### Reconstructing and emitting source

`StructuralDecompiler` walks bounded instruction ranges with a `SymbolicStack`. A load pushes a name or literal; an operator pops its operands and pushes an expression; a store consumes the expression and emits an assignment. For a branch or loop, the parser uses destinations and stack state to distinguish expression forms from statement suites. Separate recognizers handle comprehensions, match patterns, calls, and exception regions.

The compiler can remove a branch's instructions while retaining names or constants in the code object. The decompiler can recover some of those entries by placing references in an unreachable suite at the appropriate point in the emitted program. It can also reconstruct some folded expressions when emitting the literal alone would change constant-pool ordering. `SyntheticCleanupPass` removes recognized compiler-generated statements, such as the clearing of an exception binding, before `PythonEmitter` renders the AST.

### Analyzing control flow

`inspect` builds the control-flow graph for the loaded code object and marks exception handler targets. The graph splits instructions at leaders such as jump destinations and exception boundaries. Its edges describe normal jumps and fallthrough. `DominatorTree` analyzes forward and reverse flow; `ExceptionScope` uses the graph, table entries, and post-dominators to identify handler regions and possible exit blocks. Exception-scope analysis returns an error if the cumulative traversal limit is reached. These diagnostics complement the decompiler's own instruction-range recognizers.

### Bridge protocol

The bridge exchanges one JSON request and one response per line over stdin and stdout. A path request reads from disk; a source request compiles a string:

```json
{"path":"example.pyc"}
```

```json
{"source":"x = 1\n"}
```

A successful response is the serialized code object, with keys such as `instructions`, `constants`, `exception_table`, and `nested_codes`. Errors have a separate shape:

```json
{"__error__":"RuntimeError: no marshal code object found"}
```

The Rust library launches and caches a CPython subprocess (`-I -S`) when the first request is made. These flags isolate interpreter startup from user packages and Python environment settings; the subprocess is not a sandbox. CPython's `marshal` decoder expects trusted bytecode. Each bridge request has a 30-second timeout, an 8 MiB input-file or source limit, and a 32 MiB response limit. Excessive code or constant nesting also produces an error. A process or protocol error discards the cached bridge so a later request can start another one.

## Core data model

| Type | What it carries |
|---|---|
| [`PythonCodeObject`](src/Model/PythonCodeObject.rs) | Name and qualified name, argument counts, stack size, flags, version, source metadata, ordered instructions, constant and name tables, exception entries, and nested code objects |
| [`PythonInstruction`](src/Model/PythonInstruction.rs) | Byte `offset`, opcode and mnemonic, encoded `op_arg`, decoded `arg_val`, display text, optional jump target, and source-line information |
| [`PythonValue`](src/Model/PythonCodeObject.rs) | Typed non-`None` constants and operands: booleans, integers, floats, complex numbers, strings, bytes, tuples, sets, slices, ellipsis, or code objects. A `None` constant uses `Option<PythonValue>` |
| [`ExceptionTableEntry`](src/Model/ExceptionTableEntry.rs) | A half-open protected range, handler target, unwind depth, and `last_i` flag |
| [`ExprNode` and `StmtNode`](src/AST/AstNodes.rs) | Rust enums for expressions and statements, with data types for patterns, match cases, comprehension clauses, context managers, and exception clauses |
| [`DiffResult`](src/Verification/BytecodeComparer.rs) | Identity result, normalized instruction totals including nested code, and discrepancies in comparison order |

The model keeps `co_names`, `co_varnames`, `co_freevars`, and `co_cellvars` as separate ordered tables. Instructions can use those tables to look up an operand, while the comparer can detect an order change that would be invisible in the emitted text. Nested code objects are decoded in constant order and shared through `Arc<PythonCodeObject>`.

## Mathematical foundations

### Recursive identity

For an original `.pyc` file `P` and recovered source `S`, `compare` tests:

```text
identical(P, S) = equal_code(load(P), compile_with_matching_CPython(S))
```

`equal_code(A, B)` checks the normalized instruction streams, compared metadata, constants, and exception table. It also checks that the nested-code counts are equal and compares `A.nested_codes[i]` with `B.nested_codes[i]` at each index. For a `.py` original, `load(P)` compiles the original source first.

### Instruction positions and jump targets

After dialect normalization, the comparer removes `NOP`, `EXTENDED_ARG`, and `NOT_TAKEN` from the instruction sequence. For a normalized stream `I`, the position of an offset boundary `o` is:

```text
boundary(I, o) = first i for which I[i].offset >= o, or len(I) if none exists
```

This lets jumps, protected-range boundaries, and handler targets compare by where they fall in the retained stream. For example, a jump to offset 10 and a jump to offset 12 match if they reach the same normalized position in their respective streams. See [Bytecode identity](#bytecode-identity) for the fields that participate.

### Symbolic stack effects

For an instruction path, the stack depth changes as follows:

```text
depth_after = depth_before - values_consumed + values_produced
```

| Instruction | Consumes | Produces |
|---|---:|---:|
| `LOAD_CONST` or `LOAD_FAST` | 0 | 1 |
| `BINARY_OP` | 2 | 1 |
| `STORE_FAST` or `POP_TOP` | 1 | 0 |
| `RETURN_VALUE` | 1 | 0 |

For instance, `LOAD_FAST a`, `LOAD_CONST 2`, and `BINARY_OP +` leave one expression: `a + 2`. `STORE_FAST total` consumes that expression and produces the statement `total = a + 2`. Calls, branching instructions, and cleanup opcodes have rules that depend on their operands and dialect. Underflow or an invalid stack access produces a typed error.

### Dominance and loops

On the reachable normal-flow graph, `A` dominates `B` if every path from the entry to `B` passes through `A`. A post-dominator is the corresponding relation toward the exit. For a graph with several reachable terminal blocks, `DominatorTree` uses a synthetic common exit in its reverse analysis.

`LoopAnalysis` detects a natural-loop back edge `tail -> header` when `header` dominates `tail`. It collects the loop body by walking backward through predecessors from the latches and records edges out of the body. A loop's header, latch, and exit describe bytecode control flow even if its source-level structure is reconstructed separately.

### Exceptional control flow

An exception-table entry covers an instruction at byte offset `pc` when `start <= pc < end`. One source-level `try` or `with` body can contain several protected ranges, and some entries cover cleanup inside a handler. The decompiler uses targets and boundaries together to distinguish body instructions from normal and exceptional cleanup. See [Appendix A](#appendix-a-context-manager-protocols) and [Appendix B](#appendix-b-exception-tables) for examples.

## Architecture and library usage

[`src/lib.rs`](src/lib.rs) declares the library modules with path attributes. Rust module identifiers are `snake_case` and the filenames are PascalCase.

| Location | Responsibility |
|---|---|
| [`src/Program.rs`](src/Program.rs) | CLI arguments, file output, diagnostics, and exit status |
| [`src/Core/`](src/Core/) | Interpreter selection, Python subprocess protocol, and opcode normalization |
| [`src/Model/`](src/Model/) | Code objects, instructions, constants, exception entries, and errors |
| [`src/CFG/`](src/CFG/) | Basic blocks and edges, dominance, natural loops, and exception-scope inspection |
| [`src/Decompiler/StructuralDecompiler.rs`](src/Decompiler/StructuralDecompiler.rs) | Instruction-range traversal, dispatch to structural recognizers, and AST construction |
| [`src/Decompiler/ExceptionRegions.rs`](src/Decompiler/ExceptionRegions.rs) | Version-specific `try`, finalizer, and context-manager recovery |
| [`src/Decompiler/CompilerArtifacts.rs`](src/Decompiler/CompilerArtifacts.rs) | Recovery of some optimized-away constructs using name and constant metadata |
| [`src/AST/`](src/AST/) and [`src/Analysis/`](src/Analysis/) | Syntax nodes and cleanup of synthetic statements and bindings |
| [`src/Decompiler/PythonEmitter.rs`](src/Decompiler/PythonEmitter.rs) | Precedence-aware Python source emission |
| [`src/Verification/`](src/Verification/) | Recursive bytecode comparison and execution verification |

### Using the Rust library

Add the checkout under `[dependencies]` in your own crate's `Cargo.toml`:

```toml
[dependencies]
pycrv = { path = "../pycrv" }
```

The library uses the same interpreter setup as the CLI. This example saves source only if it recompiles to matching bytecode:

```rust
use std::error::Error;
use std::path::Path;

use pycrv::core::py_bridge::PyBridge;
use pycrv::decompiler::python_emitter::PythonEmitter;
use pycrv::decompiler::structural_decompiler::StructuralDecompiler;
use pycrv::verification::bytecode_comparer::BytecodeComparer;

fn main() -> Result<(), Box<dyn Error>> {
    let input = Path::new("example.pyc");
    let code = PyBridge::load(input, None)?;
    let statements = StructuralDecompiler::new(&code).decompile()?;
    let source = PythonEmitter::emit(&statements)?;
    let diff = BytecodeComparer::compare(input, &source, Some(&code))?;
    if !diff.is_identical {
        return Err(diff.discrepancies.join("\n").into());
    }
    std::fs::write("recovered.py", source)?;
    Ok(())
}
```

Pass `None` as the third argument to `compare` to load the original on demand. For source held in memory, use `PyBridge::load_source`; it accepts an optional version hint such as `Some("3.14")`.

## Requirements

| Requirement | When it is needed |
|---|---|
| Stable Rust with Cargo | Building from source. The crate uses edition 2024 and declares Rust 1.85 as its minimum. [`rust-toolchain.toml`](rust-toolchain.toml) selects stable with `rustfmt` and Clippy for contributors. |
| Native linker and platform SDK | Linking the executable. Use the MSVC build tools on Windows, Xcode command-line tools on macOS, or a suitable C toolchain on Linux. |
| Matching CPython | Loading `.pyc`, compiling `.py`, or running either verification check. Install an interpreter for each bytecode version you use. |
| GNU Make and Bash | For the [Makefile commands](#build-with-make). Optional when using Cargo directly. |

The Rust executable uses CPython as a subprocess. Execution verification needs a writable temporary directory for the candidate. No Python development SDK or packages from PyPI are required. A prebuilt executable still needs CPython to process inputs.

## Setup and build

Install [Rust via rustup](https://rustup.rs/) or provide a compatible Rust toolchain with your system package manager. Open a new terminal after changing `PATH` and check `rustc --version` and `cargo --version`. Then set up the interpreter and linker for your platform. The commands below use CPython 3.14 as an example.

### Windows

1. Install the [Visual Studio C++ Build Tools](https://visualstudio.microsoft.com/visual-cpp-build-tools/) with **Desktop development with C++** and the Windows SDK for the target architecture.
2. Install the matching CPython from the [Windows downloads](https://www.python.org/downloads/windows/). Make it available through `py` or on `PATH`.
3. From the repository root in PowerShell, check the interpreter and build:

```powershell
py -3.14 --version
cargo build --release --locked --all-features
.\target\release\pycrv.exe decompile input.pyc -o recovered.py
```

On an ARM64 Windows machine, use a native ARM64 toolchain and interpreter where available. `rustc -vV` shows the Rust host target. If `py` is unavailable, a matching `python` on `PATH` also works; see [Interpreter resolution](#interpreter-resolution).

### Linux and WSL

Install the native build tools for your distribution:

| Distribution | Example command |
|---|---|
| Debian, Ubuntu, Raspberry Pi OS | `sudo apt install build-essential git` |
| Fedora | `sudo dnf install gcc make git` |
| Arch Linux | `sudo pacman -S --needed base-devel git` |

On WSL, use the Linux distribution's linker and CPython inside WSL. The same build steps apply on ARM64 Linux with a native toolchain. Install the matching `pythonX.Y` from your distribution when available, or use a version manager such as [pyenv](https://github.com/pyenv/pyenv#installation). If building CPython with pyenv, install its documented build dependencies first and use `pyenv install --list` to find a matching release. Confirm that its versioned executable is on `PATH`.

```sh
python3.14 --version
cargo build --release --locked --all-features
./target/release/pycrv decompile input.pyc -o recovered.py
```

### macOS

Install the Xcode command-line tools with `xcode-select --install`, then install the matching CPython from [python.org](https://www.python.org/downloads/macos/), Homebrew, or pyenv. For example, Homebrew users can install 3.14 with `brew install python@3.14`. Use `python3.14 --version` to confirm which interpreter your shell sees, then use the same Cargo commands and `./target/release/pycrv` path as on Linux. On Apple Silicon, a native ARM64 toolchain and interpreter avoid the need for Rosetta.

### Android and Termux

On native Termux, `pkg install rust clang make python` provides the build tools and the packaged interpreter. Check `python --version` before using it with a `.pyc`: the package version must match the input, or you need to provide the matching interpreter separately. Termux is outside the CI matrix. In a [proot-distro](https://github.com/termux/proot-distro) environment, follow the instructions for the Linux distribution installed there.

### Docker

Use a runtime image that contains the CPython version for your inputs. This example uses CPython 3.14 and the same Debian release in both stages. Run it from the repository root:

```sh
docker build -t pycrv:3.14 -f - . <<'DOCKERFILE'
FROM rust:1-bookworm AS build
WORKDIR /src
COPY Cargo.toml Cargo.lock README.md rust-toolchain.toml ./
COPY src/ src/
RUN cargo build --release --locked --all-features

FROM python:3.14-slim-bookworm
COPY --from=build /src/target/release/pycrv /usr/local/bin/pycrv
COPY LICENSE NOTICE /usr/local/share/doc/pycrv/
WORKDIR /work
ENTRYPOINT ["pycrv"]
DOCKERFILE

docker run --rm -v "$PWD:/work" pycrv:3.14 decompile input.pyc -o recovered.py
```

The mounted directory supplies `input.pyc` and receives `recovered.py`. The versioned `python3.14` already on the image's `PATH` is sufficient. For a different input version, use the corresponding CPython runtime image if available.

### Editors and IDEs

Open the repository root in a Cargo-aware editor such as VS Code with rust-analyzer or RustRover. For a debug run, select the `pycrv` binary target, set the checkout as the working directory, and pass arguments such as `inspect input.pyc`. Ensure the editor inherits the same interpreter `PATH` as the terminal.

## Build from source

```sh
git clone https://github.com/plfj/pycrv.git
cd pycrv
```

### Build with Make

With GNU Make and Bash installed, run these commands from the checkout root:

```sh
make build
make run ARGS="--help"
```

Use `make release` for an optimized build. The debug and release executables are `target/debug/pycrv` and `target/release/pycrv` by default; add `.exe` on Windows.

Use `make -jN <target>` to set the build job limit. For example, `make -j4 build` allows up to four parallel jobs. Make and Cargo share the limit across targets, such as `make -j4 ci`. For a serial build, use `make -j1 build` with GNU Make 4.2 or later, or `cargo build -j1 --locked --all-features` with older versions of Make.

Use `make test` to run the tests, `make ci` for all local checks, `make help` to list targets, or `make clean` to remove build artifacts.

### Build with Cargo instead

If GNU Make or Bash is unavailable, run the equivalent commands directly:

```sh
cargo build --locked --all-features
cargo run -- decompile input.pyc -o recovered.py
cargo run -- compare input.pyc recovered.py
```

For an optimized build, use `cargo build --release --locked --all-features`. The `--locked` flag uses the checked-in `Cargo.lock` and prevents Cargo from changing it.

With Cargo directly, use `-jN` as well, for example `cargo build -j4 --locked --all-features`. Cargo uses its default job count when you omit the option.

Cargo builds for the host by default. If you set `--target` for a different architecture or ABI, provide that Rust target and its linker, and look under `target/<target-triple>/<profile>/` for the executable. The destination also needs the matching CPython at runtime.

### Install pycrv

From the checkout root, use `make install` to install or replace the `pycrv` executable. The Cargo alternative is `cargo install --path . --locked`.

Make sure Cargo's bin directory (normally `~/.cargo/bin`) is on `PATH`, then run `pycrv --help` or use the [CLI commands](#cli-reference) from any directory. A matching CPython interpreter is still required to process input files.

## CLI reference

```text
pycrv --help
pycrv decompile <path> [-o <out.py>] [--verify]
pycrv verify <original> <decompiled>
pycrv compare <original> <decompiled>
pycrv batch <directory>
pycrv inspect <path>
```

Examples below use `pycrv` on `PATH`. You can use `./target/release/pycrv` on Unix, `.\target\release\pycrv.exe` in PowerShell, or replace `pycrv` with `cargo run --` from the repository root.

Use `pycrv --help` to print the command list, or `make run ARGS="--help"` from the repository root. Command names are case-insensitive. Put `decompile` flags after the input path. Unknown flags, repeated flags, and extra arguments produce a usage error.

### `decompile`

Accepts a `.pyc` or `.py` file. Use `-o <out.py>` to save the full source as UTF-8 with LF line endings and an informational comment header. The destination's parent directory must exist. pycrv replaces an existing output file atomically and rejects a destination that would overwrite the input. With no output path, pycrv prints a source preview capped at 2,000 UTF-16 code units. Add `--verify` to run the execution and bytecode-identity checks after emission.

```sh
pycrv decompile input.pyc
pycrv decompile "My Files/input.pyc" -o "My Files/recovered.py"
pycrv decompile example.py -o recovered.py
pycrv decompile example.pyc -o recovered.py --verify
```

### `verify`

Accepts an original `.pyc` or `.py` and a candidate `.py` file. Runs the original and a temporary copy of the candidate in separate processes, then compares bytecode. Use it with trusted inputs when you want both results reported together. For `verify` and `compare`, candidate source must be UTF-8 (optionally with a BOM) or BOM-marked UTF-16 or UTF-32. The candidate is compiled and run as UTF-8 bytes after decoding.

```sh
pycrv verify input.pyc recovered.py
```

### `compare`

Accepts the same two files as `verify`. It compiles the candidate using the version that loaded the original and reports normalized bytecode differences without executing either program. Use this command when the acceptance criterion is bytecode identity.

```sh
pycrv compare input.pyc recovered.py
```

### `batch`

Recursively finds regular `.pyc` files (extension matched case-insensitively), skips symlink entries, and prints per-file results in sorted path order. It writes no recovered files and performs no verification. If any file fails to decompile or emit, the command finishes the batch and returns `1`.

```sh
pycrv batch fixtures
```

To save a directory of recovered files, call `decompile -o` for each input. The following examples assume a release build, `.pyc` files under `fixtures`, and a separate `recovered` output directory. Both scripts keep the input's relative path and stop on a failed decompilation.

Bash:

```bash
#!/usr/bin/env bash
set -euo pipefail
input_dir=fixtures
output_dir=recovered

find "$input_dir" -type f -name '*.pyc' -print0 |
  while IFS= read -r -d '' input; do
    relative=${input#"$input_dir"/}
    output="$output_dir/${relative%.pyc}.py"
    mkdir -p "$(dirname "$output")"
    ./target/release/pycrv decompile "$input" -o "$output"
  done
```

PowerShell 7:

```powershell
$inputDir = (Resolve-Path -LiteralPath 'fixtures').Path
$outputDir = 'recovered'

Get-ChildItem -LiteralPath $inputDir -Recurse -File -Filter '*.pyc' | ForEach-Object {
    $relative = [IO.Path]::GetRelativePath($inputDir, $_.FullName)
    $output = Join-Path $outputDir ([IO.Path]::ChangeExtension($relative, '.py'))
    New-Item -ItemType Directory -Force -Path (Split-Path -Parent $output) | Out-Null
    & .\target\release\pycrv.exe decompile $_.FullName -o $output
    if ($LASTEXITCODE -ne 0) { throw "Decompilation failed: $($_.FullName)" }
}
```

### `inspect`

Accepts a `.pyc` or `.py` file. Prints the basic-block and exception-scope counts for the file's top-level code object. Each reported scope includes the byte offset range `[start..end)`, handler count, `finally` flag, and exit block ID when one is found. Use it to inspect a failing file before trying to emit source.

```sh
pycrv inspect input.pyc
```

### Exit status

`--help` prints the command list and returns `0`. A missing or unknown command or incorrect subcommand arguments return `1` and print usage. Operational errors such as an unreadable input, an interpreter failure, an execution timeout, or a failed directory scan return `2`. After a command completes its checks:

| Command | `0` | `1` |
|---|---|---|
| `compare` | Normalized bytecode matches | Bytecode differs |
| `verify`, `decompile --verify` | Execution and bytecode both match | Either check differs |
| `batch` | Every discovered file decompiles | One or more files fail |
| `decompile` without `--verify`, `inspect` | Command succeeds | — |

## Verification guide

### The two checks

| Check | What pycrv does | What a match means |
|---|---|---|
| Behavior | Runs the original and recovered programs in separate Python processes | The exit status and stdout bytes match for those runs. CRLF is normalized to LF, and stderr is captured for diagnostics. |
| Bytecode | Compiles the recovered source and compares it with the original code object | Normalized instructions and the metadata below match, including in nested code objects. |

The behavioral result describes those executions only. The verifier runs the candidate from a temporary file and the subprocesses inherit stdin, so paths and input streams can affect the outcome. Each invocation has a 60-second timeout, with up to 8 MiB of stdout and 1 MiB of stderr. A timeout or output-limit error counts as an operational error. These limits apply to the direct invocation; programs can start processes that outlive it.

`decompile --verify` and `verify` require both checks to pass and a standard header on `.pyc` input. Use `compare` to check bytecode identity without executing the programs, including for headerless bytecode.

### Bytecode identity

[`BytecodeComparer`](src/Verification/BytecodeComparer.rs) checks:

- Opcode order and operands after dialect normalization. It skips `NOP`, `EXTENDED_ARG`, and `NOT_TAKEN`, compares jump targets in normalized instruction positions, and can match `LOAD_CONST` operands by their resolved values.
- Code names, qualified names, argument counts, flags, and ordered `co_names`, `co_varnames`, `co_freevars`, and `co_cellvars` tables.
- Constant pool order and typed values. Float and complex components compare by their bits, so `0.0` and `-0.0` are distinct.
- Exception table order, protected ranges and handler targets mapped to the normalized stream, unwind depth, and the `lasti` flag.
- Nested code objects paired in order, with the same checks applied recursively.

Filenames, source positions, stack-size metadata, and `.pyc` header bytes are outside this comparison. The comparer normalizes the compiler-generated `__firstlineno__` constant and any constant-pool slot it shares with a user literal so a class can move to a different source line. The user literal's uses still compare by typed value. A match is identity under these rules.

### Worked example

Save this as `example.py`:

```python
def answer():
    return 42

print(answer())
```

With CPython 3.14 installed, compile the example and check the round trip from the repository root. On Windows, use `py -3.14` in place of `python3.14`:

```sh
python3.14 -c "import py_compile; py_compile.compile('example.py', cfile='example.pyc', doraise=True)"
cargo run -- decompile example.pyc -o recovered.py --verify
cargo run -- compare example.pyc recovered.py
cargo run -- inspect example.pyc
```

Example success lines on CPython 3.14:

```text
[PASS] Execution matched: exit status and stdout
[PASS] Bytecode identical: 16 instructions matched with 0 differences!
```

The instruction total includes `answer` as well as the module body. To see a nested mismatch, copy `recovered.py` to `changed.py`, change `return 42` to `return 43`, and run:

```sh
cargo run -- compare example.pyc changed.py
```

```text
[FAIL] Bytecode mismatch: 2 discrepancies between 16 original and 16 decompiled instructions.
<module>/answer#0: constant #0 42 (Int64) vs 43 (Int64)
<module>/answer#0: instr #1 LOAD_SMALL_INT arg 42 vs 43 (value 42 (Int64) vs 43 (Int64))
```

`answer#0` identifies the first nested code object; `instr #1` is a position in its normalized instruction stream. Start with the earliest reported difference since later mismatches can result from that change. The CLI shows up to ten discrepancies and reports how many others were found.

### Checking identity in CI

With Rust and the matching CPython installed on a Unix runner, use a `compare` step with your own fixture pair:

```yaml
- name: Compare recovered bytecode
  run: cargo run --locked --all-features -- compare fixtures/example.pyc fixtures/recovered.py
```

The step passes on an identity match (`0`) and fails on a difference (`1`) or an operational error (`2`). For several fixture pairs, invoke `compare` for each pair; `batch` only checks whether emission succeeds.

## Interpreter resolution

[`PythonLocator`](src/Core/PythonLocator.rs) probes each candidate for CPython 3.8–3.15, the requested minor version when known, and the exact magic when a `.pyc` header is present. The CLI uses these rules:

| Input | Candidate selection |
|---|---|
| `.py` or `.pyc` with unknown or missing magic | Try `python`, `python3`, then `py -3` on `PATH`. If an unrecognized header is present, the interpreter still has to report its exact magic. |
| `.pyc` with recognized magic | Unix tries `pythonX.Y` before `py -X.Y`; Windows tries the launcher before the versioned executable. Matching `python` and `python3` commands are also accepted. |
| CPython 3.12 `.pyc` | Try `python` first if it reports 3.12 and the correct magic, followed by `python3.12`, `py -3.12`, and `python3`. |

Loading, recompilation, and execution verification use the same interpreter search. Each candidate probe times out after 10 seconds. If no candidate matches and a probe timed out, `PythonLocator::find` returns a timeout error. For recompilation, pycrv uses the minor version reported by the interpreter that loaded the original code object and checks the original file's magic if present. If the CLI finds an unexpected interpreter for source files, adjust `PATH` or activate the intended environment before starting it. In the Rust API, `PyBridge::load` accepts a version hint; recognized `.pyc` magic takes precedence.

### Optional Unix `py` launcher

pycrv can find `pythonX.Y` directly on Unix. If you also want to run `py -X.Y` commands from Bash, the optional [`docker/py`](docker/py) launcher dispatches to the matching versioned executable on `PATH`. From the repository root, run `bash docker/py -3.14 --version` to check it without installing the shim globally.

## Performance

### Interpreter startup and batch work

The first request for an interpreter starts a Python bridge process. `batch` and repeated library calls on the same thread can reuse that process for later files with the same interpreter request. A shell loop that starts `pycrv decompile` separately for each file starts a new bridge in each invocation. The CLI's `batch` command processes files sequentially.

### Work done per file

The bridge serializes the code object and its nested instructions into JSON, and Rust decodes the response before reconstruction. Large constant tables and deeply nested code objects increase the amount of data transferred and held in memory. `compare` loads or compiles both code objects; `verify` additionally waits for both program executions.

### CLI benchmarks

The single-file workloads use the 1.4 KiB `.pyc` compiled from [`tests/native/early_exits.py`](tests/native/early_exits.py). The sequential batch uses 169 `.pyc` files (about 500 KiB total) compiled from the CPython 3.14 source entries in [`tests/cases.txt`](tests/cases.txt). All inputs were compiled at optimization level `0`. `decompile -o` writes a source file, `compare` recompiles it and checks bytecode identity, and `batch` recovers and emits source in memory, reusing the Python bridge.

The local reference run used Rust 1.100.1 and CPython 3.14.4. Wall-clock timings are from five fresh invocations of the release binary per command after one warm-up. They include CLI and interpreter startup; the Rust build and preparation of the input `.pyc` files are outside the timed runs.

| Command | Median wall time | Min–max | Result |
|---|---:|---:|---|
| `decompile -o` | 0.656 s | 0.627–0.699 s | Recovered source written |
| `compare` | 0.698 s | 0.682–0.700 s | Bytecode identity passed |
| `batch` | 10.185 s | 10.105–10.273 s | 169/169 files decompiled; 16.6 files/s |

The [GitHub CI benchmark job](https://github.com/plfj/pycrv/actions/workflows/ci.yml) runs the same workloads and publishes timings in the run summary. The job fails if recovery or comparison fails; timings are reported without a fixed performance threshold.

### Reproducing the benchmark

In a Unix shell at the repository root with `python3.14` on `PATH`, build the release binary and run the [benchmark script](benchmarks/cli.py). It compiles the fixtures in a temporary directory and prints a timing table after checking each command's result:

```sh
cargo build --release --locked --all-features
python3.14 -I -S -B benchmarks/cli.py target/release/pycrv
```

## Troubleshooting

| Symptom | What to check |
|---|---|
| Cargo is missing or too old for edition 2024 | Check `rustc --version` and `cargo --version`. If you use rustup, update the stable toolchain with `rustup update stable`. |
| Linker is missing (`cc`, `link.exe`, or a platform SDK) | Install the native tools listed in [Setup and build](#setup-and-build) for the architecture Cargo is targeting. |
| `make` is missing | [Build with Cargo instead](#build-with-cargo-instead). |
| `could not find CPython X.Y` | Check that `pythonX.Y --version` (Unix) or `py -X.Y --version` (Windows) reports the intended interpreter. The error lists failed candidates. |
| `no marshal code object found` | Check the file's [magic](#appendix-c-magic-numbers-and-bytecode-headers) and use the interpreter that produced it. A stripped header may be recoverable; a truncated or incompatible payload can still fail. |
| Unsupported opcode or stack error | Record the CPython version, code-object name, and opcode or offset from the error. If the file loads, run `inspect` to see its top-level control flow and exception scopes. |
| `decompile` cannot write the output | Check that the parent directory exists and is writable. Quote both paths if they contain spaces. |
| Behavior matches but bytecode differs | Start with the first `compare` diagnostic. Check optimization settings and ordered name or constant tables. |
| Bytecode matches but behavior differs | Check inputs, time, randomness, environment, and path-dependent behavior. The candidate runs as a temporary file, which can change `__file__` and script-relative imports. |
| `batch` returns `1` | Read the `FAIL` lines and the final count for individual files. |

### Optimized bytecode

Recompile with the same optimization level as the original. A file produced with `-O` requires `PYTHONOPTIMIZE=1`; use `2` for `-OO`, which additionally removes docstrings. On Unix, set the variable for the command:

```sh
PYTHONOPTIMIZE=1 cargo run -- compare input.pyc recovered.py
```

In PowerShell, set it in the current session before running the command:

```powershell
$env:PYTHONOPTIMIZE = '1'
cargo run -- compare input.pyc recovered.py
```

### Reproducing a failure

For a report, include the CPython version and magic, the command that failed, and the first mismatch or error. If possible, reduce the input to a short source file that produces the same bytecode shape and include the `py_compile` command and any optimization flags needed to reproduce it.

Use the [GitHub issue tracker](https://github.com/plfj/pycrv/issues) to report incorrect output, verification mismatches, or crashes.

## FAQ

### What is a Python `.pyc` file?

A `.pyc` contains compiled Python bytecode and code-object metadata. CPython commonly caches these files in `__pycache__`; for example, `example.cpython-314.pyc` is a cache file for `example.py` from CPython 3.14. Check the [header magic](#appendix-c-magic-numbers-and-bytecode-headers) to confirm the bytecode format before choosing an interpreter.

### Can pycrv recover the original Python source exactly?

pycrv reconstructs readable source from the information in the code object, including local names when present in `co_varnames`. A `.pyc` does not store the original source text, comments, or formatting. Use [`compare`](#compare) to check whether the reconstructed source compiles to matching bytecode.

### Which Python versions does pycrv support?

pycrv supports [CPython 3.8–3.15](#supported-versions). It requires a CPython interpreter with the same bytecode magic as the input file. Python 2 and PyPy bytecode are outside that compatibility range.

### Can I decompile a `.py` file?

Yes. `cargo run -- decompile example.py -o recovered.py` compiles the input with the first supported CPython interpreter found by [interpreter resolution](#interpreter-resolution) and then decompiles the resulting code object.

### Can I compare Python bytecode without executing the program?

Yes. [`compare`](#compare) recompiles the recovered source and compares code objects without executing either program. [`verify`](#verify) and `decompile --verify` also run the original and recovered programs. A `verify` exit status of `0` means both [checks](#the-two-checks) passed.

### Can I decompile a directory of `.pyc` files?

Run [`batch`](#batch) to check which `.pyc` files in a directory tree can be decompiled. To save the recovered source for each file, use the `decompile -o` loops in the same section.

### Can I decompile `.pyc` files compiled with `-O` or `-OO`?

When checking recovered source, use the same CPython version and [optimization level](#optimized-bytecode) to recompile it. Source information discarded by the compiler, such as docstrings under `-OO`, cannot be recovered from the remaining bytecode.

### Can I use pycrv as a Rust library?

Yes. Add a path dependency on the checkout and follow the [Rust library example](#using-the-rust-library) to load a Python code object, decompile it, and check the result from your own crate.

## Appendix A: Context-manager protocols

A `with` has an entry, a protected binding and body, a normal exit, and an exception path. CPython changes how those pieces appear in the instruction stream:

| CPython | Context-manager entry | How the handler is found |
|---|---|---|
| 3.8–3.10 | `SETUP_WITH` for synchronous `with` | Setup target and legacy block-stack unwinding |
| 3.11–3.13 | `BEFORE_WITH` or `BEFORE_ASYNC_WITH` | Exception entry covering the binding, with `PUSH_EXC_INFO` and `WITH_EXCEPT_START` at the target |
| 3.14–3.15 | `LOAD_SPECIAL` for the exit and enter methods, followed by an entry call | Exception table, as for 3.11–3.13 |

### Legacy block stack: CPython 3.8–3.10

`SETUP_WITH` records a handler destination on the block stack. A normal exit uses `POP_BLOCK` and runs cleanup; the exact cleanup instructions vary by version. Nested `with` and `try` blocks share the block stack. When scanning for the `POP_BLOCK` of a protected region, the legacy recognizers track nested `SETUP_WITH` and `SETUP_FINALLY` targets so a nested pop is attributed to its own block.

### Exception-table entry: CPython 3.11–3.13

A typical synchronous form has this shape, with cache and bookkeeping instructions omitted:

```text
<evaluate the context expression>
BEFORE_WITH
<store or discard the entry value>
<body>
LOAD_CONST None
LOAD_CONST None
LOAD_CONST None
CALL                    # normal exit; 3.11 also has PRECALL
POP_TOP
...
handler:
PUSH_EXC_INFO
WITH_EXCEPT_START
...
```

The normal exit calls the saved `__exit__` with three `None` values. The handler calls it with exception information and either suppresses the exception or reraises it. The protected range and handler target link the two paths to the body.

### Special-method entry: CPython 3.14–3.15

The entry is visible as a special-method lookup and a call:

```text
<evaluate the context expression>
COPY 1
LOAD_SPECIAL __exit__
SWAP 2
SWAP 3
LOAD_SPECIAL __enter__
CALL 0
<store or discard the entry value>
<body>
```

For `async with`, the compiler loads `__aexit__` and `__aenter__`, awaits the entry result before binding it, and awaits the exit result on cleanup paths. A recent CPython layout uses `GET_AWAITABLE` and a `SEND` loop that ends with `END_SEND`. The handler can also await the result of `WITH_EXCEPT_START`.

### Nested managers and early exits

A `break`, `continue`, or `return` can have its own inlined cleanup sequence. The recognizer scans before the handler target and checks where each candidate cleanup leads. For several context managers in one statement, it follows the normal continuation from one exit call to the next. Related `try` / `finally` recognizers match normal and exceptional copies of a finalizer to recover pending returns. These paths explain why a decompiler cannot end every `with` suite at the first exit call it encounters.

## Appendix B: Exception tables

Starting with CPython 3.11, a code object's exception table describes which offsets are protected and how execution enters a handler. pycrv reads the decoded entries through CPython's `dis` module.

| Field | Meaning |
|---|---|
| `start` | First protected byte offset, inclusive |
| `end` | Offset past the protected range, exclusive |
| `target` | Handler entry offset |
| `depth` | Value-stack depth to restore before handler entry |
| `lasti` (`last_i` in Rust) | Whether to push the last instruction offset for the handler |

Some common handler clues are `WITH_EXCEPT_START` for a context manager, `CHECK_EXC_MATCH` for typed `except`, `CHECK_EG_MATCH` for `except*`, and `COPY` / `POP_EXCEPT` / `RERAISE` in a cleanup path. Offsets and surrounding jumps determine how those fragments belong together. Nested constructs can split an outer protected suite into several entries with the same target.

For example, consider this function on CPython 3.14:

```python
def read_text(manager):
    with manager as stream:
        text = stream.read()
    return text
```

`dis.Bytecode(read_text).exception_entries` shows entries like:

```text
_ExceptionTableEntry(start=22, end=56, target=76, depth=2, lasti=True)
_ExceptionTableEntry(start=76, end=98, target=110, depth=4, lasti=True)
```

The first range begins at the `stream` binding and stops before normal cleanup. It targets `PUSH_EXC_INFO` at offset 76. The second range protects part of that handler and targets its cleanup at offset 110. The two entries belong to one source-level `with`. On older CPython versions, block-stack instructions encode these boundaries instead, so `inspect` may report zero table-derived scopes even when the source contains protected blocks.

## Appendix C: Magic numbers and bytecode headers

The [version table](#supported-versions) lists the two-byte magic values used by `PythonLocator`. A standard `.pyc` for those versions has this layout:

| Bytes | Contents |
|---|---|
| 0–3 | CPython magic: two-byte little-endian identifier followed by `0d 0a` |
| 4–7 | [PEP 552](https://peps.python.org/pep-0552/) flags; the low bit selects a hash-based header |
| 8–15 | Source timestamp and size (four bytes each), or an eight-byte source hash |
| 16 onward | Marshaled code object |

Read the file's complete magic and decimal identifier:

```sh
python3 -c "header = open('input.pyc', 'rb').read(4); print(header.hex(), int.from_bytes(header[:2], 'little'))"
```

Compare it with the magic of an interpreter (use `py -3.14` on Windows):

```sh
python3.14 -c "import importlib.util; m = importlib.util.MAGIC_NUMBER; print(m.hex(), int.from_bytes(m[:2], 'little'))"
```

For example, 3.14's `2b0e0d0a` corresponds to decimal `3627`. When the standard magic trailer (`0d 0a`) is present, the bridge requires matching magic and reads the payload at offset 16. Without the trailer, it tries common payload offsets and looks for candidates in the first 4 KiB, with at most 256 candidate offsets. Loading does not validate a `.pyc` against the original source file's timestamp or hash; `compare` works on the decoded code object.

## Appendix D: Glossary

| Term | Meaning |
|---|---|
| Bytecode | Instructions stored in a CPython code object |
| Code object | Compiled representation of a module, function, class body, or other code scope |
| Marshal | CPython's binary serialization format used for the `.pyc` payload |
| Magic number | Version identifier at the start of a `.pyc` |
| Constant pool (`co_consts`) | Ordered constants and nested code objects referenced by instructions |
| Cell variable | A local captured by a nested scope through a closure cell |
| Free variable | A variable a scope uses from an enclosing scope |
| Symbolic stack | Stack of expressions used to reconstruct Python operations without running the input |
| Basic block | A straight-line group of instructions with a single entry point |
| Fallthrough | Control flow to the instruction or block immediately after the current one |
| Loop latch | A block with an edge back to its loop header |
| Protected range | Interval of byte offsets associated with an exception handler |
| Handler | Code reached when an exception triggers a protected range's handler entry |
| Cleanup | Compiler-emitted code that handles an exit, such as calling `__exit__` or restoring exception state |
| Fused opcode | One instruction that combines operations, such as `STORE_FAST_LOAD_FAST` |
| Folded constant | Value computed at compile time from a constant expression |
| Normalized instruction position | Index in the comparison stream after dialect normalization and transparent-instruction filtering |

## Contributing

See the [contribution guide](.github/CONTRIBUTING.md). Run `make ci` from the repository root, or run the four equivalent Cargo checks directly:

```sh
cargo fmt --all -- --check
cargo clippy --locked --all-features --all-targets -- -D warnings
cargo test --locked --all-features
RUSTDOCFLAGS="-D warnings" cargo doc --locked --all-features --no-deps
```

In PowerShell, set `$env:RUSTDOCFLAGS = "-D warnings"` before running `cargo doc --locked --all-features --no-deps`.

The [CI workflow](.github/workflows/ci.yml) runs format, lint, documentation, and dependency checks on Ubuntu. Each test job compiles the CLI fixtures with its assigned CPython and runs `decompile --verify`. The matrix covers CPython 3.13, 3.14, and 3.15 on Ubuntu (x64 and ARM64), Windows (x64 and ARM64), and macOS (Apple silicon and Intel). A failed matrix job does not cancel the others. When changing a version-specific recognizer, also compile and compare a small fixture with the affected CPython version.

Run `cargo test --locked --all-features --test decompile_verify` to check the [CLI fixtures and 3,264 generated round-trip cases](tests/README.md).

## License

pycrv's original contributions are licensed under the [Apache License, Version 2.0](LICENSE). Maintained by [plfj](https://github.com/plfj). The upstream pycrune repository does not specify a license. Public redistribution of the translated code is blocked pending permission from the upstream rights holder.
