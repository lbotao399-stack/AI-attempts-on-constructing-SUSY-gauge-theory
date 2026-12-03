"""Finite checks of center conditioning, component swaps, and winding seams."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def plaquette_box():
    """Three cubes in a row, open boundaries, with actual link incidence."""
    edges = {}
    faces = []
    cells = {}
    lengths = (3, 1, 1)
    for axes in combinations(range(3), 2):
        for base in product(*(range(n + (i not in axes)) for i, n in enumerate(lengths))):
            boundary = 0
            for axis in axes:
                transverse = next(i for i in axes if i != axis)
                for step in (0, 1):
                    site = list(base)
                    site[transverse] += step
                    edge = (tuple(site), axis)
                    boundary |= 1 << edges.setdefault(edge, len(edges))
            cells[base, axes] = len(faces)
            faces.append(boundary)

    checks = []
    for x in range(3):
        incident = []
        for normal in range(3):
            axes = tuple(i for i in range(3) if i != normal)
            for step in (0, 1):
                site = [x, 0, 0]
                site[normal] += step
                incident.append(cells[tuple(site), axes])
        checks.append(sum(1 << i for i in incident))
    columns = [sum(1 << f for f, row in enumerate(faces) if row & (1 << e))
               for e in range(len(edges))]
    return faces, columns, checks, cells[(0, 0, 0), (1, 2)], cells[(3, 0, 0), (1, 2)]


def span(columns):
    values = {0}
    for column in columns:
        if column not in values:
            values.update([column ^ item for item in values])
    return sorted(values)


def component(mask, face, checks):
    selected = mask & (1 << face)
    while True:
        new = selected
        for check in checks:
            if selected & check:
                new |= check & mask
        if new == selected:
            return selected
        selected = new


def test_components():
    faces, columns, checks, p, q = plaquette_box()
    space = span(columns)
    members = set(space)
    assert len(faces) == 16 and len(space) == 8192
    canceled = 0
    for delta in space:
        assert all((delta & check).bit_count() % 2 == 0 for check in checks)
        part = component(delta, p, checks)
        assert part in members
        if (delta >> p) & (delta >> q) & 1 and not part & (1 << q):
            # Swapping only p's component preserves the sign count on every
            # face of the two replicas, and reverses their difference product.
            mask = space[517]
            other = mask ^ delta
            a, b = mask ^ part, other ^ part
            assert a in members and b in members
            assert (a | b, a & b) == (mask | other, mask & other)
            assert ((a ^ mask) >> p) & 1 and not ((b ^ other) >> q) & 1
            canceled += 1
    assert canceled > 0
    return len(space), canceled


def test_weighted_identity():
    # On the boundary of one cube, center signs realize all even face sets.
    # Activities above one select frustrated representatives.
    masks = [m for m in range(64) if m.bit_count() % 2 == 0]
    for costs in ((1, 2, 1, 2, 1, 2), (5, 2, 7, 1, 3, 8)):
        weights = {m: prod(c if m >> i & 1 else 3 for i, c in enumerate(costs))
                   for m in masks}
        total = sum(weights.values())
        for p, q in combinations(range(6), 2):
            sign = lambda m, i: 1 - 2 * ((m >> i) & 1)
            left = sum(w * sign(m, p) * sign(m, q) for m, w in weights.items()) * total
            left -= (sum(w * sign(m, p) for m, w in weights.items()) *
                     sum(w * sign(m, q) for m, w in weights.items()))
            right = sum(wa * wb * (sign(a, p) - sign(b, p)) * (sign(a, q) - sign(b, q))
                        for a, wa in weights.items() for b, wb in weights.items())
            assert 2 * left == right

    # On a periodic 2-torus the exact face space has even total parity,
    # while there are no 3-cubes. Two singleton components can only be
    # interchanged together. Their covariance need not vanish.
    torus = [m for m in range(1 << 9) if m.bit_count() % 2 == 0]
    weights = [2 ** (9 - m.bit_count()) for m in torus]
    mean = lambda test: Fraction(sum(w * test(m) for m, w in zip(torus, weights)), sum(weights))
    p_sign = lambda m: 1 - 2 * (m & 1)
    q_sign = lambda m: 1 - 2 * ((m >> 8) & 1)
    assert mean(lambda m: p_sign(m) * q_sign(m)) > mean(p_sign) * mean(q_sign)



def test_physical_layers():
    # Flip a spatial link on consecutive time slices including the seam.
    # Four spatial faces per slice survive, plus the two temporal end caps.
    for n in (36, 39, 42, 45):
        t = n // 3
        for separation in (t - 1, t, t + 1):
            faces = set()
            layers = {(n - 2 + s) % n for s in range(separation)}
            for time in layers:
                for axis in (0, 2, 3):
                    for offset in (0, -1):
                        base = [time, 0, 0, 0]
                        base[axis] = (base[axis] + offset) % n
                        face = (tuple(base), tuple(sorted((1, axis))))
                        faces.symmetric_difference_update([face])
            assert len(faces) == 4 * separation + 2
            for time in layers:
                assert sum(base[0] == time and 0 not in axes for base, axes in faces) == 4
            cubes = set()
            for base, axes in faces:
                for axis in set(range(4)).difference(axes):
                    for offset in (0, -1):
                        site = list(base)
                        site[axis] = (site[axis] + offset) % n
                        cube = (tuple(site), tuple(sorted((*axes, axis))))
                        cubes.symmetric_difference_update([cube])
            assert not cubes

            # Times in half-lattice units test both ways round the clock.
            for source in (-1, 0, 1):
                for sink in (2 * separation - 1, 2 * separation, 2 * separation + 1):
                    direct = sum(i % 2 == 0 for i in range(source + 1, sink))
                    winding = sum(i % 2 == 0 for i in range(sink + 1, source + 2 * n))
                    assert min(direct, winding) >= t - 2


def test_seam_walks():
    # The trace of a power of the nearest-neighbor shift plus its inverse
    # with antiperiodic vs periodic seam first differs at the winding length.
    for n in (9, 12, 36, 39):
        for steps in range(n + 1):
            terms = [(comb(steps, r), (2 * r - steps) // n) for r in range(steps + 1)
                     if (2 * r - steps) % n == 0]
            periodic = sum(count for count, _ in terms)
            thermal = sum((-count if winding % 2 else count) for count, winding in terms)
            assert periodic - thermal == (4 if steps == n else 0)

    for g in (Fraction(1, 2592), Fraction(1, 3), Fraction(1)):
        ratio = (9 - g) / (9 + g)
        for cosine, x in ((-1, g * g), (1, 81)):
            assert (9 + g)**2 * (1 + 2 * ratio * cosine + ratio**2) / 4 == x


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert Fraction(32 * 1200**2 * 66 * 2592**3, 36**20) < Fraction(2, 10**11)
    states, canceled = test_components()
    test_weighted_identity()
    test_physical_layers()
    test_seam_walks()
    print(f"{states} exact face configurations; {canceled} disconnected swaps; "
          "30 weighted covariance identities, 12 periodic defect tubes, a winding counterexample, and seam trace checks passed.")
