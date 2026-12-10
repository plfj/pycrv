def classify(subject, existing):
    match subject:
        case [first, second] if first in existing:
            return first, second
        case {"item": value} if value is not None:
            return value
        case _:
            return None
