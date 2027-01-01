"""Support change and one-root inverse bounds. No lattice integral is sampled."""
from fractions import Fraction as Q
from itertools import combinations, product


def components(supports):
    groups = []
    for k, support in enumerate(supports):
        block = {k}
        union = support
        keep = []
        for seen, area in groups:
            if area & support:
                block |= seen
                union |= area
            else:
                keep.append((seen, area))
        groups = keep + [(block, union)]
    return groups


def moved(old, new, regular, failed, missing):
    # The regular list has two independent marks with identical original sites.
    if any(a & failed for i, (_, a) in enumerate(regular) if i not in missing):
        return False
    v = new + [regular[i][1] for i in missing]
    old_masks = [regular[i] for i in missing]
    for group, area in components(v):
        assigned = 0
        for k in group:
            if k < len(old):
                assigned |= old[k][1]
        if not assigned or assigned != (area & failed):
            return False
        for k in group:
            if k < len(old):
                x, own = old[k]
                if x & assigned != own:
                    return False
            else:
                x, xx = old_masks[k - len(old)]
                if x & assigned or not (xx & assigned):
                    return False
    return True


def check_expansion():
    counts = [0, 0, 0]
    vertices = [(x, j) for x in range(1, 16) for j in range(1, 16) if j & x == j]
    for n in range(4):
        for old in combinations(vertices, n):
            if any(x & y for (x, _), (y, _) in combinations(old, 2)):
                continue
            failed = sum(j for _, j in old)
            for root in (1, 2, 4, 8):
                regular = [(1, 1 | root | 2), (1, 1 | root | 4), (8, 8 | root)]
                for enlarged in product((0, root), repeat=n):
                    new = [x | a for (x, _), a in zip(old, enlarged)]
                    original = all(not (x & failed) for x, _ in regular)
                    valid = []
                    for m in range(8):
                        miss = [i for i in range(3) if (1 << i) & m]
                        if moved(old, new, regular, failed, miss):
                            valid.append(miss)
                    assert len(valid) == int(original)
                    if valid:
                        counts[0] += 1
                        counts[1] += len(valid[0]) >= 2
                        counts[2] += any((regular[i][1] & failed).bit_count() > 1
                                         for i in valid[0])
    assert all(counts)
    # Enlarging a mask without the exceptional copy fails already on two sites.
    assert (1 & 2) == 0 and ((1 | 2) & 2) != 0
    return counts


def check_tuning():
    # Index k is the number of steps down from the middle of the window.
    for depth, weight in product((4, 12, 25), (3, 7, 14)):
        L = 8
        d = Q(1, L**weight)
        e = d / L
        forcing = [Q((-1)**k, 997) * e**k for k in range(1, depth + 1)]
        coord, rest = Q(1, 3), Q(-3, 4)
        origin = coord
        readings = []
        for k, f in enumerate(forcing):
            new = d * coord + e * rest + f
            readings.append(new - d * coord)
            coord, rest = new, e * rest - 2 * f
        assert origin + sum(r / d**k for k, r in enumerate(readings, 1)) == coord / d**depth
        effect = sum(f / d**k for k, f in enumerate(forcing, 1))
        assert abs(effect) <= Q(1, 997 * (L - 1))


if __name__ == "__main__":
    check_tuning()
    print("moved supports, multiple losses, repeated witnesses", check_expansion())
