# Decompile and verify tests

Run the CLI integration test from the repository root:

```sh
cargo test --locked --all-features --test decompile_verify
```

[`DecompileVerify.rs`](DecompileVerify.rs) compiles its source fixtures to temporary `.pyc` files at optimization level `0` and runs `pycrv decompile <file.pyc> -o <recovered.py> --verify`. The test requires a recovered file, matching execution, and bytecode identity.

[`verify/generate_cases.py`](verify/generate_cases.py) adds 3,264 deterministic cases across 18 temporary `.pyc` modules. The cases combine expression operators and evaluation contexts, conditional branches, comprehension containers and filters, call arguments and unpacking, loop exits, exception and context-manager regions, and closures and generators. Each case is a named function called with four input combinations. The generator checks that every original case runs to completion, and `--verify` checks the resulting output and the bytecode of every case function. Failures identify the fixture module; bytecode differences include the affected function name.

Each CI job sets `PYCRV_REQUIRED_CPYTHON` to its assigned minor version. The test fails if that version cannot be found. Without the setting, the test uses the default supported CPython and skips if none is installed. Set `PYCRV_REQUIRED_CPYTHON=3.10` to include the version-specific nested exception regression.

[`cases.txt`](cases.txt) lists the source corpus for the [CLI benchmark](../benchmarks/cli.py). Fixtures under `behavior/`, `data/`, and `fixtures/` are copied unchanged from [ejfkdev/pycdc at `7d29bf9b`](https://github.com/ejfkdev/pycdc/tree/7d29bf9b730dfad45ed33a09bcecaef5f8b61581/tests) and retain their [MIT license](LICENSE). Fixtures under [`native/`](native/) are pycrv contributions under the project's [Apache-2.0 license](../LICENSE).
