type Indexed[T] = dict[str, tuple[int, T]]


def bind[T: (int, str)](first: T, /, *, second: T) -> tuple[T, T]:
    return first, second


class Holder[T]:
    item: T

    def get(self) -> T:
        return self.item
