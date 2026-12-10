"""Time the release pycrv CLI on the CPython 3.14 regression fixtures."""

import os
import py_compile
import sys
from argparse import ArgumentParser
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter

PYTHON_MINOR = "3.14"
SAMPLES = 5
TESTS = Path(__file__).resolve().parents[1] / "tests"


def compile_corpus(corpus):
    files = []
    for line in (TESTS / "cases.txt").read_text(encoding="utf-8").splitlines():
        fields = line.split()
        if not fields or fields[0].startswith("#") or PYTHON_MINOR not in fields[1:]:
            continue
        source = Path(fields[0])
        if source.suffix != ".py":
            continue

        bytecode = (corpus / source).with_suffix(".pyc")
        bytecode.parent.mkdir(parents=True, exist_ok=True)
        py_compile.compile(
            str(TESTS / source),
            str(bytecode),
            dfile=f"tests/{source.as_posix()}",
            doraise=True,
            optimize=0,
        )
        files.append(bytecode)
    return files


def measure(binary, args, expected, env):
    start = perf_counter()
    result = run([binary, *args], env=env, capture_output=True, encoding="utf-8")
    elapsed = perf_counter() - start
    if result.returncode or expected not in result.stdout:
        raise SystemExit(
            f"{args[0]} failed (exit {result.returncode}; expected {expected!r}):\n"
            f"{result.stdout}{result.stderr}"
        )
    return elapsed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path, help="path to the release pycrv binary")
    binary = parser.parse_args().binary.resolve()
    version = sys.version_info
    if sys.implementation.name != "cpython" or f"{version.major}.{version.minor}" != PYTHON_MINOR:
        parser.error(f"use CPython {PYTHON_MINOR} with python{PYTHON_MINOR} on PATH")
    if not binary.is_file():
        parser.error(f"pycrv binary not found: {binary}")

    env = dict(os.environ, PYTHONOPTIMIZE="0")
    with TemporaryDirectory(prefix="pycrv-benchmark-") as temp:
        root = Path(temp)
        corpus = root / "corpus"
        files = compile_corpus(corpus)
        original = corpus / "native/early_exits.pyc"
        if original not in files:
            raise SystemExit("tests/native/early_exits.py is missing from the benchmark manifest")

        count = len(files)
        corpus_kib = sum(path.stat().st_size for path in files) / 1024
        recovered = root / "recovered.py"
        commands = [
            (
                "decompile -o",
                ("decompile", original, "-o", recovered),
                "Saved source to:",
                "Recovered source written",
            ),
            (
                "compare",
                ("compare", original, recovered),
                "[PASS] Bytecode identical",
                "Bytecode identity passed",
            ),
            (
                "batch",
                ("batch", corpus),
                f"Batch result: {count}/{count} decompiled.",
                f"{count}/{count} files decompiled",
            ),
        ]
        rows = []
        for label, args, expected, outcome in commands:
            measure(binary, args, expected, env)
            samples = [measure(binary, args, expected, env) for _ in range(SAMPLES)]
            wall = median(samples)
            if label == "batch":
                outcome += f"; {count / wall:.1f} files/s"
            rows.append(
                f"| `{label}` | {wall:.3f} s | {min(samples):.3f}–{max(samples):.3f} s | {outcome} |"
            )

        print("## pycrv CLI benchmark\n")
        print(f"Release CLI, CPython {version.major}.{version.minor}.{version.micro}, optimization level `0`.\n")
        print(f"- Single file: `early_exits.pyc` ({original.stat().st_size / 1024:.1f} KiB).")
        print(f"- Batch: {count} files ({corpus_kib:.1f} KiB) from `tests/cases.txt`.")
        print(f"- {SAMPLES} wall-clock samples per command after one warm-up.\n")
        print("| Command | Median wall time | Min–max | Result |")
        print("|---|---:|---:|---|")
        print("\n".join(rows))


if __name__ == "__main__":
    main()
