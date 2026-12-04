# Contributing to pycrv

Use stable Rust and preserve bytecode traversal order, version-specific behavior, and emitted Python. Add regression coverage for behavior changes and malformed input.

Run `make ci` or the equivalent [Cargo checks](../README.md#contributing) before opening a pull request. You can enable the local pre-commit hook with `git config core.hooksPath .githooks`.

## Pull request labels

Maintainers can combine [labels](https://github.com/plfj/pycrv/labels) to show what a pull request changes. For example, a fix in the decompiler uses `bug` and `decompiler`; a README and package metadata update uses `documentation` and `metadata`.

| Label | Color | Use for |
|---|---|---|
| `bug` | `#D73A4A` | Fixes to incorrect behavior |
| `enhancement` | `#A2EEEF` | New capabilities and improvements |
| `documentation` | `#0075CA` | README, contribution guide, and API documentation changes |
| `bytecode` | `#0E8A16` | CPython version support, `.pyc` loading, or opcode normalization |
| `decompiler` | `#D93F0B` | Source reconstruction, AST changes, or Python emission |
| `verification` | `#006B75` | Bytecode comparison, execution verification, or their diagnostics |
| `cli` | `#C2E0C6` | Command-line arguments, output, or file handling |
| `ci` | `#5319E7` | GitHub Actions, checks, or repository automation |
| `dependencies` | `#0366D6` | Dependency version and lockfile updates |
| `metadata` | `#FBCA04` | GitHub and Cargo metadata, labels, or search discoverability |
| `security` | `#B60205` | Security fixes and hardening |

Dependabot uses `dependencies` for Cargo updates and adds `ci` for GitHub Actions updates.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion shall be licensed under the Apache License, Version 2.0, without any additional terms or conditions, as defined in Section 5 of that license.
