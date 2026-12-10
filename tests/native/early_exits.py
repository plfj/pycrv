def consume_rows(rows, emit):
    for first, *rest in rows:
        if not rest:
            continue
        if first == "stop":
            break
        emit(first, rest)
    else:
        emit("exhausted", ())
    return emit


def context_return(manager, transform):
    with manager as resource:
        return transform(resource)


def pending_return(decide, produce, record):
    try:
        if decide():
            return produce()
        record("fallthrough")
    finally:
        record("cleanup")
    return record


def recover_and_reraise(action, record):
    try:
        result = action()
    except ValueError as error:
        record(error)
        raise
    except TypeError:
        result = None
    else:
        record("success")
    return result
