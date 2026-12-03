# pycrv repository instructions

pycrv is a native Rust project for reverse engineering Python bytecode from CPython 3.8–3.15. It is maintained by `plfj` under the Apache License, Version 2.0. `AGENTS.md` overrides any conflicting generic ECC skill or agent suggestion.

- Keep the library and CLI under `src/` and declare modules in `src/lib.rs` with path attributes. Keep module filenames in PascalCase and Rust module identifiers in snake_case.
- Preserve bytecode traversal order, opcode and version behavior, and bytecode identity verification. Report malformed input with typed errors and use checked offsets and bounded traversals.
- Document public items. Use safe Rust, deterministic collection traversal, and LF line endings. Keep terminal output in `src/Program.rs`.
- Build with `cargo build` and run the CLI with `cargo run --`. Run all four verification commands in `README.md` before completing changes.
