class Example:
    __firstlineno__ = 200
    line_alias = 1

def describe(value):
    assert value
    return value in {'omega', 'beta', 'alpha'}, f'{value!r}'

print(Example.__firstlineno__, Example.line_alias, describe('alpha'))
