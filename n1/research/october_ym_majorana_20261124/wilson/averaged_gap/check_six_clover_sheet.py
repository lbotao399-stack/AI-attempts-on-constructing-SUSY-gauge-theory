"""Check the original four-leaf link incidences used for the six-clover bound."""

from itertools import combinations, product


def clover_leaves(root, plane, side):
    first, second = plane
    edges = ((first, 1), (second, 1), (first, -1), (second, -1))
    for offset in range(4):
        site = list(root)
        path = []
        for axis, sign in edges[offset:] + edges[:offset]:
            if sign < 0:
                site[axis] = (site[axis] - 1) % side
            path.append((tuple(site), axis, sign))
            if sign > 0:
                site[axis] = (site[axis] + 1) % side
        assert tuple(site) == root
        yield path


def target_bond(root, plane, side):
    first, second = plane
    site = list(root)
    site[first] = (site[first] + 1) % side
    return tuple(site), second


def check():
    planes = tuple(combinations(range(4), 2))
    incidences = 0
    separated = 0
    for side in (3, 6, 9, 12):
        for root in ((0, 0, 0, 0), (side - 1,) * 4):
            for plane in planes:
                bond = target_bond(root, plane, side)
                matches = [
                    (other, index, sign)
                    for other in planes
                    for index, path in enumerate(clover_leaves(root, other, side))
                    for site, axis, sign in path
                    if (site, axis) == bond
                ]
                assert matches == [(plane, 0, 1)]
                incidences += 1
        for plane in planes:
            roots = tuple(product(range(0, side, 3), repeat=4))
            targets = {target_bond(root, plane, side) for root in roots}
            assert len(targets) == len(roots)
            for root in roots:
                touched = {
                    (site, axis)
                    for other in planes
                    for path in clover_leaves(root, other, side)
                    for site, axis, _ in path
                }
                assert targets & touched == {target_bond(root, plane, side)}
                separated += 1
    print(f"{incidences} single occurrences, {separated} separated source stencils")


if __name__ == "__main__":
    check()
