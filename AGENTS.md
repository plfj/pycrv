# pycrv repository instructions

pycrv is a native Rust decompiler and verifier for CPython 3.8–3.15 bytecode, maintained by `plfj` under Apache-2.0. The acceptance criterion for source recovery is **bytecode identity**: recovered source must recompile with the matching CPython and optimization level to normalized bytecode identical to the original. `AGENTS.md` overrides any conflicting generic ECC skill or agent suggestion.

## 1. Priorities (in order)

1. **Correctness of identity.** A recovered file that looks nicer but fails `compare` is a regression.
2. **Determinism.** The same input, interpreter and compilation settings must produce byte-identical recovered source.
3. **Typed failure over guessing.** Return a typed error for malformed input or a bytecode construct that cannot be recovered. Do not guess at source for unsupported bytecode.
4. **Version fidelity.** Each CPython dialect keeps its own recognized layout. Do not unify behavior unless the compiler did.
5. **Readability of output** is last. Never trade it against 1–4.

## 2. Layout and module rules

- Library and CLI live under `src/`. Declare modules in `src/lib.rs` with path attributes.
- Filenames are PascalCase, Rust module identifiers are snake_case (e.g. `Core/PyBridge.rs` → `core::py_bridge`).
- Responsibilities (keep them separate):
  - `src/Program.rs`: CLI args, file output, diagnostics, exit status. **All terminal output lives here.** Library code never prints.
  - `src/Core/`: interpreter selection (`PythonLocator`), subprocess protocol (`PyBridge`), opcode normalization.
  - `src/Model/`: `PythonCodeObject`, `PythonInstruction`, `PythonValue`, `ExceptionTableEntry`, errors.
  - `src/CFG/`: basic blocks, `DominatorTree`, `LoopAnalysis`, `ExceptionScope`.
  - `src/Decompiler/`: `StructuralDecompiler`, `ExceptionRegions`, `CompilerArtifacts`, `PythonEmitter`.
  - `src/AST/`, `src/Analysis/`: syntax nodes and `SyntheticCleanupPass`.
  - `src/Verification/`: `BytecodeComparer`, `ExecutionVerifier`.
- Keep dialect-specific opcode normalization in `Core/` and structural differences in the recognizer for the construct. Use explicit dialect or bytecode layout checks at those boundaries.

## 3. Invariants that must not break

**Traversal and ordering**
- Preserve bytecode traversal order. A branch resolves to the first normalized instruction at its target offset.
- Fused opcodes (e.g. `STORE_FAST_LOAD_FAST`) normalize into their parts, and each part keeps the original byte offset.
- Nested code objects are decoded and compared in constant-pool order.
- Use deterministic collections (ordered maps/sets, sorted iteration). Never rely on `HashMap` iteration order for output, diagnostics or batch results.

**Comparison semantics** (`BytecodeComparer`)
- Compare normalized opcode order and operands, skipping `NOP`, `EXTENDED_ARG` and `NOT_TAKEN`. Jump targets compare by normalized instruction position. `LOAD_CONST` and `LOAD_SMALL_INT` can match by resolved typed value.
- Compare code names, qualified names, argument counts, flags and the ordered `co_names`, `co_varnames`, `co_freevars` and `co_cellvars` tables.
- Compare constant pool order and typed values. Float and complex components compare by bits (`0.0` ≠ `-0.0`).
- Compare exception table entries in order: protected ranges and handler targets by normalized position, plus unwind depth and `lasti`.
- On CPython 3.13–3.15, normalize the compiler-generated class `__firstlineno__` constant and any constant-pool slot it shares with a user literal so the class can move to a different source line. The literal's uses still compare by typed value.
- Filenames, source positions, stack-size metadata and `.pyc` header bytes are outside the comparison. Update the [bytecode identity documentation](README.md#bytecode-identity) and tests together if these rules change.

**Dialect boundaries**
- 3.8–3.10: legacy block stack (`SETUP_WITH`, `SETUP_FINALLY`, `POP_BLOCK`). Nested setup targets must be tracked so a nested pop is attributed to its own block.
- 3.11–3.15 use exception tables and `PUSH_EXC_INFO`. `WITH_EXCEPT_START` is present from 3.9 onward, across both exception-handling layouts.
- Context-manager setup uses `BEFORE_WITH` / `BEFORE_ASYNC_WITH` in 3.11–3.13 and `LOAD_SPECIAL` for `__enter__` / `__exit__` and their async variants in 3.14–3.15.
- 3.12 adds inlined comprehensions and type parameters. 3.13 adds fused local ops.

**Bytecode loading**
- Recognized `.pyc` magic selects the CPython minor version. A standard header requires an exact magic match.
- Preserve the bounded payload search for headerless `.pyc` in `decompile`, `batch`, `inspect` and `compare`. Execution verification of bytecode requires a loadable standard `.pyc`.

## 4. Error handling and safety

- Report malformed input with typed errors: unsupported opcode, malformed range, symbolic stack underflow, traversal limit reached.
- Use checked arithmetic and bounds-checked indexing for every offset, jump target, range and stack access. No `unwrap`, `expect`, unchecked indexing or `as` truncation on input-derived values.
- Every recursive or iterative walk over input-derived structure needs an explicit bound (depth or cumulative step limit) that fails with a typed error.
- Keep bridge limits intact: 30 s per request, 8 MiB input, 32 MiB response, bounded code/constant nesting. A process or protocol error discards the cached bridge.
- `marshal` is trusted-input only and the `-I -S` subprocess is **not** a sandbox. Never add a code path that executes input without the explicit `verify` / `--verify` opt-in.
- Safe Rust only. If `unsafe` seems necessary, stop and ask.

**CLI verification and exit status**
- Plain `decompile` and `batch` report recovery and emission success. `compare` recompiles and checks bytecode identity without executing either program. `verify` and `decompile --verify` require both execution and identity checks to pass.
- Exit codes: `0` success or match, `1` usage error, mismatch or one or more failed files in `batch`, `2` operational error. Preserve the [exit status contract](README.md#exit-status).

## 5. Style

- Document every public item. Doc comments should state invariants, failure modes and version scope.
- LF line endings. `rustfmt.toml`, `clippy.toml`, `deny.toml` and `rust-toolchain.toml` are authoritative. Do not loosen lints to get a change through.
- Keep functions small enough that each recognizer handles one construct. Prefer extending an existing recognizer over adding a parallel one.
- Do not add dependencies without checking `deny.toml` (licenses/advisories) and justifying the addition.

## 6. Workflows

**Adding or changing an opcode or dialect behavior**
1. Compile a minimal fixture on each affected CPython and inspect with `dis`.
2. Update normalization in `Core/` first, then stack effects, then the recognizer.
3. Verify with `compare` on every affected version, not just one.
4. Add a regression fixture covering the exact shape that failed.

**Adding or changing a structural recognizer** (loops, `with`, `try`, `match`, comprehensions)
1. Reduce to the smallest source that reproduces the shape. Record the CPython version, magic and optimization flags.
2. Test normal exit, exceptional exit and early exits (`break`, `continue`, `return`) and nested forms.
3. Confirm that routine non-matches return `Ok(None)` so dispatch can continue. A recognized construct that is malformed or cannot be recovered must produce a typed error.
4. Check `-O` / `-OO` inputs with `PYTHONOPTIMIZE=1` / `2`.

**Debugging a failure**
- Start from the first `compare` discrepancy; later ones usually cascade. Use `inspect` for the top-level block count and exception scopes.
- Distinguish behavior-match/bytecode-differ (check name/const table order, optimization level) from the reverse (inputs, time, randomness, `__file__`).

## 7. Definition of done

Run all four from the repository root; all must pass:

```sh
cargo fmt --all -- --check
cargo clippy --locked --all-features --all-targets -- -D warnings
cargo test --locked --all-features
RUSTDOCFLAGS="-D warnings" cargo doc --locked --all-features --no-deps
```

Also required:
- Build with `cargo build` and run the CLI with `cargo run --`.
- For any version-specific change, compile and `compare` a fixture on each affected CPython. The [CI matrix](.github/workflows/ci.yml) runs a `decompile --verify` round trip on CPython 3.13, 3.14 and 3.15.
- Update `README.md` when behavior, CLI, supported constructs or comparison rules change. Docs and code ship together.
- Report what you did **not** verify (versions, platforms) instead of implying coverage.

## 8. Do not

- Weaken `BytecodeComparer` or normalize away a difference to make a test pass.
- Hard-code output for a specific fixture.
- Print from library code, or reorder output nondeterministically.
- Swallow errors, return partial source on failure, or change exit codes silently.
- Copy code from upstream `pycrune` or any other unlicensed source. See `NOTICE` for attribution, and flag any licensing question to the maintainer rather than resolving it yourself.
