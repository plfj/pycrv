def builds_lists(rest):
    short_splat = [*(42, -5), *rest]
    literal_prefix = [42, -5, *rest]
    folded_list = [1, 2, 3]
    return short_splat, literal_prefix, folded_list


def builds_tuples(rest):
    return (*(), rest), (*b"abc", *rest), (rest, *())


def merges_mappings(first, second, key):
    return {"start": 0, **first, key: 1, **second, "end": 2}
