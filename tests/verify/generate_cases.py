"""Build deterministic .pyc fixtures for the decompile --verify integration test."""

import py_compile
import sys
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
from textwrap import indent

CASES_PER_MODULE = 192
MIN_CASES = 3000
ARGUMENTS = ("2, 3, 6", "5, 2, 2", "3, 3, 5", "2, 5, 2")

PREAMBLE = """\
VALUES = (1, 3, 4, 5, 7)
PAIRS = ((1, 4), (3, 9), (4, 1), (5, 3), (7, 2))
SECOND = (4,)

def combine(first, second=0, *, scale=1):
    return (first + second) * scale

def arguments(first, second):
    return first, second

class Receiver:
    def combine(self, first, second):
        return combine(first, second)

class Resource:
    def __init__(self, value):
        self.value = value

    def __enter__(self):
        return self.value

    def __exit__(self, kind, value, trace):
        return False

receiver = Receiver()
"""

OPERANDS = ("a", "b", "c", "(a + b)", "(b * c)", "(a ^ c)", "(a if a < b else c)", "(~b)")
VALUE_USES = (
    "return VALUE",
    "value = VALUE\nreturn value + c",
    "return (a, VALUE, c)",
    "return {'left': a, 'value': VALUE}",
    "return combine(second=c, first=VALUE)",
    'return f"<{VALUE!r:>9}>"',
)


def expression_cases():
    operators = ("+", "-", "*", "//", "%", "<<", ">>", "&", "^", "|")
    combinations = ("+", "-", "*", "&", "^", "|")
    # The mask keeps computed divisors and shift counts in range.
    groups = ("(a {op} b) {link} c", "a {op} (((b {link} c) & 7) + 1)")
    for op, link, group, use in product(operators, combinations, groups, VALUE_USES):
        value = group.format(op=op, link=link)
        yield use.replace("VALUE", value)


def condition_cases():
    left_tests = (
        "a < b", "a > b", "a <= b", "a >= b", "a == b", "a != b",
        "a is b", "a is not c",
    )
    right_tests = ("b < c", "b > c", "b == c", "a >= c", "b + c < a", "c != a")
    uses = (
        "return TEST",
        "passed = TEST\nreturn (passed, a)",
        "return a if TEST else b",
        "if TEST:\n    return a\nelse:\n    return c",
        "if TEST:\n    a += c\nreturn a",
        "return [a, TEST, b]",
    )
    for left, right, link, use in product(left_tests, right_tests, ("and", "or"), uses):
        yield use.replace("TEST", f"{left} {link} {right}")


def comprehension_cases():
    containers = (
        "return [VALUE for CLAUSE FILTER]",
        "return sorted({VALUE for CLAUSE FILTER})",
        "return {item: VALUE for CLAUSE FILTER}",
        "return tuple(VALUE for CLAUSE FILTER)",
    )
    clauses = (
        ("item in VALUES", "c"),
        ("item in VALUES[a:b + 3]", "b"),
        ("index, item in enumerate(VALUES)", "index"),
        ("item, weight in PAIRS", "weight"),
    )
    values = (
        "item", "item + a", "item - b", "item * WEIGHT", "-item", "item ^ b",
        "item if item > a else a", "combine(item, WEIGHT)",
    )
    filters = (
        "", "if item > a", "if a < item < c", "if item % 2",
        "if item in (a, c)", "if item < a or item > b",
    )
    for container, (clause, weight), value, condition in product(containers, clauses, values, filters):
        value = value.replace("WEIGHT", weight)
        yield container.replace("VALUE", value).replace("CLAUSE", clause).replace("FILTER", condition)


def call_cases():
    calls = (
        "combine(ARG, c)",
        "combine(second=c, first=ARG)",
        "combine(*arguments(ARG, c))",
        "combine(ARG, *SECOND, scale=b)",
        "combine(*(ARG,), **{'second': c})",
        "combine(ARG, **dict(second=c, scale=b))",
        "receiver.combine(ARG, c)",
        "combine(ARG, **dict(second=c), **dict(scale=b))",
    )
    for call, operand, use in product(calls, OPERANDS, VALUE_USES):
        yield use.replace("VALUE", call.replace("ARG", operand))


def loop_cases():
    loops = (
        ("", "for item in VALUES:\n"),
        ("", "for item in range(a, c):\n"),
        ("", "for item, weight in PAIRS:\n"),
        ("remaining = list(VALUES)\n", "while remaining:\n    item = remaining.pop()\n"),
    )
    tests = ("item > b", "item == a", "item % 2", "a < item < c", "item in (a, c)", "item + a < b")
    updates = ("item", "a - item", "item * b", "item ^ b", "combine(item, b)", "a")
    exits = ("break", "continue", "return total")
    for (setup, loop), test, update, exit_action in product(loops, tests, updates, exits):
        yield (
            "total = c\n" + setup + loop
            + f"    if {test}:\n        {exit_action}\n    total += {update}\n"
            + "else:\n    total -= b\nreturn total"
        )


def exception_cases():
    regions = (
        "try:\n    result = VALUE // (b - c)\nexcept ZeroDivisionError:\n    result = a",
        "try:\n    result = VALUE // (b - c)\n"
        "except ZeroDivisionError as error:\n    result = len(error.args) + a\n"
        "else:\n    result += c",
        "result = a\ntry:\n    result += VALUE\nfinally:\n    result += c",
        "with Resource(VALUE) as value:\n    result = combine(value, c)",
    )
    for region, operand, use in product(regions, OPERANDS, VALUE_USES):
        yield region.replace("VALUE", operand) + "\n" + use.replace("VALUE", "result")


def closure_cases():
    definitions = (
        "def transform(offset=c, /, *, scale=1):\n    return (VALUE + offset) * scale\n"
        "result = transform(b, scale=a)",
        "result = (lambda offset=c: VALUE + offset)(b)",
        "total = c\ndef advance(step=b):\n"
        "    nonlocal total\n    total += step + VALUE\n    return total\n"
        "result = advance() + advance(a)",
        "def generate():\n    yield VALUE\n    yield from (c, b)\nresult = sum(generate())",
    )
    for definition, operand, use in product(definitions, OPERANDS, VALUE_USES):
        yield definition.replace("VALUE", operand) + "\n" + use.replace("VALUE", "result")


def write_module(path, cases):
    results = ", ".join(f"case({args})" for args in ARGUMENTS)
    runner = f"def run_case(case):\n    print(case.__name__, {results})"
    definitions = []
    invocations = []
    for name, body in cases:
        definitions.append(f"def {name}(a, b, c):\n{indent(body, '    ')}")
        invocations.append(f"run_case({name})")
    source = "\n\n".join((PREAMBLE, runner, *definitions, "\n".join(invocations))) + "\n"
    path.write_text(source, encoding="utf-8")

    # The CLI compares exit codes, so ensure the original runs every case
    # successfully before accepting a matching execution of the recovered file.
    with redirect_stdout(StringIO()) as output:
        exec(compile(source, str(path), "exec", optimize=0), {"__name__": "__main__"})
    if len(output.getvalue().splitlines()) != len(cases):
        raise RuntimeError(f"{path.name}: expected one result per case")
    py_compile.compile(str(path), str(path.with_suffix(".pyc")), doraise=True, optimize=0)


def main(directory):
    families = (
        ("expressions", expression_cases),
        ("conditions", condition_cases),
        ("comprehensions", comprehension_cases),
        ("calls", call_cases),
        ("loops", loop_cases),
        ("exceptions", exception_cases),
        ("closures", closure_cases),
    )
    seen = set()
    for family, generate in families:
        cases = []
        for number, body in enumerate(generate(), 1):
            name = f"case_{family}_{number:04d}"
            if body in seen:
                raise RuntimeError(f"{name}: duplicate case body")
            seen.add(body)
            cases.append((name, body))

        for start in range(0, len(cases), CASES_PER_MODULE):
            index = start // CASES_PER_MODULE + 1
            batch = cases[start : start + CASES_PER_MODULE]
            write_module(directory / f"{family}_{index:02d}.py", batch)

    if len(seen) < MIN_CASES:
        raise RuntimeError(f"generated only {len(seen)} cases; expected at least {MIN_CASES}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
