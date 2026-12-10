type Pair[T, U = str] = tuple[T, U]


class Values[T = int, *Ts = *tuple[str, ...]]:
    item: T


def first[T = bytes](value: T, /) -> T:
    return value
