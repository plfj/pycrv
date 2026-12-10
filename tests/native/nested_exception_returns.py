def separate_returns(run):
    try:
        run('outer')
    except ValueError:
        try:
            run('inner')
        except KeyError:
            return 'caught'
    else:
        return 'tail'
    return 'tail'


def bound_handler(run):
    try:
        run('outer')
    except ValueError as error:
        try:
            run('inner')
        except KeyError:
            return str(error)
    return 'tail'
