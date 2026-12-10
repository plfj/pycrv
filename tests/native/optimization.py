"""A module, class, and function with optimization-sensitive code."""

mode = __debug__


class Recorder:
    """Stores the label used by its methods."""

    label: str = "record"

    def format(self, value, /, *, width=10):
        """Formats one value for display."""
        assert value is not None, self.label
        return f"{self.label}: {value!r:>{width}}"


def total(initial, /, *, prefix="sum"):
    """Creates a closure with one writable and one read-only free variable."""
    count = initial

    def add(value: int) -> str:
        nonlocal count
        assert value >= 0
        count += value
        return f"{prefix}={count}"

    return add
