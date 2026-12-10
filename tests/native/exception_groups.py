def separate(action, record):
    try:
        action()
    except* ValueError as errors:
        record("value", errors)
    except* TypeError:
        record("type")
    return record
