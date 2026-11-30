"""Verify the point-source and centered-sink projections in the magnetic estimate."""

from collections import Counter, defaultdict
from itertools import combinations, product

from check_six_clover_sheet import clover_leaves


def edge(path):
    return frozenset((site, axis) for site, axis, _ in path)


def check(side):
    times = (side//3-1, side//3+1)
    planes = tuple(combinations(range(4), 2))
    source = [(plane, edge(path)) for plane in planes
              for path in clover_leaves((0, 0, 0, 0), plane, side)]
    uses = Counter(bond for _, leaf in source for bond in leaf)
    magnetic_sources = [leaf for plane, leaf in source if 0 not in plane]
    for leaf in magnetic_sources:
        assert len([bond for bond in leaf if uses[bond] == 1]) == 2
    faces = defaultdict(list)
    pair_to_face = {}
    for time in times:
        for spatial_root in product(range(side), repeat=3):
            root = (time, *spatial_root)
            for plane in planes:
                for path in clover_leaves(root, plane, side):
                    face = edge(path)
                    faces[face].append((time, plane))
                    pair = frozenset((site, axis) for site, axis, _ in (path[0], path[-1]))
                    assert pair_to_face.setdefault(pair, face) == face
    selected = 0
    for face, entries in faces.items():
        if 0 in entries[0][1]:
            continue
        assert len(entries) == 4 and all(row == entries[0] for row in entries)
        selected += 1
    assert selected == 6 * side**3 and len(magnetic_sources) == 12
    return selected


if __name__ == '__main__':
    print('12 private magnetic source leaves at each period')
    for side in (12, 15):
        print(f'N={side}: {check(side)} distinct centered magnetic sink faces, '
              'each retaining four corners with a common centered sign')
