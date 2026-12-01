"""Exact finite tests of a product cubical fold with Q8-valued patch links."""

from collections import Counter
from itertools import combinations, product
from random import Random


# Signed 1, 2, 3, 4 denote the unit quaternions 1, i, j, k in SU(2).
TABLE = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
Q8 = (-4, -3, -2, -1, 1, 2, 3, 4)


def mul(x, y):
    sign = 1 if (x > 0) == (y > 0) else -1
    return sign * TABLE[abs(x) - 1][abs(y) - 1]


def inv(x):
    return x if abs(x) == 1 else -x


def shift(x, axis, step, size):
    return x[:axis] + ((x[axis] + step) % size[axis],) + x[axis + 1:]


def gauge_action(g, value, h):
    return mul(mul(g, value), inv(h))


def square(links, x, mu, nu, size):
    """Start at x, go first along +mu and then +nu; return oriented edges."""
    right, up = shift(x, mu, 1, size), shift(x, nu, 1, size)
    return (links[x, mu], links[right, nu], inv(links[up, mu]), inv(links[x, nu]))


def transport(edges):
    value = 1
    for edge in edges:
        value = mul(value, edge)
    return value


def check_fold(size, k, seed):
    axes = range(len(size))
    whole = [2 * width > length for width, length in zip(k, size)]
    patch = list(product(*(range(n if full else b + 1)
                           for n, b, full in zip(size, k, whole))))
    torus = list(product(*(range(n) for n in size)))

    def fold(x):
        return tuple(t if full or t <= b else max(0, 2 * b - t)
                     for t, b, full in zip(x, k, whole))

    rng = Random(seed)
    links = {(x, mu): rng.choice(Q8) for x in patch for mu in axes
             if whole[mu] or x[mu] < k[mu]}
    gauge = {x: rng.choice(Q8) for x in patch}
    transformed = {(x, mu): gauge_action(gauge[x], value, gauge[shift(x, mu, 1, size)])
                   for (x, mu), value in links.items()}

    def pull(field, x, mu):
        start, end = fold(x), fold(shift(x, mu, 1, size))
        # Use the oriented cell label: on circles of length 1 or 2, endpoints
        # alone do not specify the image of a loop or parallel edge.
        if whole[mu] or x[mu] < k[mu]:
            assert shift(start, mu, 1, size) == end
            return field[start, mu], 1
        if x[mu] < 2 * k[mu]:
            assert shift(end, mu, 1, size) == start
            return inv(field[end, mu]), -1
        assert start == end
        return 1, 0

    assert all(fold(x) == x for x in patch)
    lifted, steps, edges = {}, {}, Counter()
    for x in torus:
        for mu in axes:
            y = shift(x, mu, 1, size)
            a, b = fold(x), fold(y)
            value, sign = pull(links, x, mu)
            lifted[x, mu], steps[x, mu] = value, sign
            if (x, mu) in links:
                assert value == links[x, mu] and sign == 1
            assert pull(transformed, x, mu)[0] == gauge_action(gauge[a], value, gauge[b])
            edges[sign] += 1
            if x[mu] == size[mu] - 1:
                edges["wrap", sign] += 1

    faces = Counter()
    for x in torus:
        for mu, nu in combinations(axes, 2):
            hol = transport(square(lifted, x, mu, nu, size))
            s, t = steps[x, mu], steps[x, nu]
            if s * t == 0:
                assert hol == 1
                faces["collapsed"] += 1
                continue
            # Lower corner means the start of both positive patch edges,
            # including when the positive edge of a full circle winds to 0.
            base = fold(x)
            if s < 0:
                base = shift(base, mu, -1, size)
            if t < 0:
                base = shift(base, nu, -1, size)
            boundary = square(links, base, mu, nu, size)
            p = transport(boundary)
            orient = p if s == t else inv(p)
            # Clockwise prefix from the positive base to the actual starting corner.
            corner = {(1, 1): 0, (-1, 1): 1, (-1, -1): 2, (1, -1): 3}[s, t]
            prefix = transport(boundary[:corner])
            assert hol == mul(mul(inv(prefix), orient), prefix)
            faces["forward" if s == t else "inverse"] += 1
            faces["changed by conjugation"] += hol != orient
    assert all(edges["wrap", sign] for sign in (-1, 0, 1))
    assert all(faces[label] for label in ("collapsed", "forward", "inverse",
                                          "changed by conjugation"))
    print(f"PASS L={size}, k={k}: {len(patch)} fixed vertices, {len(links)} fixed links; "
          f"{len(lifted)} gauge-covariant edges; faces forward/inverse/collapsed "
          f"{faces['forward']}/{faces['inverse']}/{faces['collapsed']}, "
          f"{faces['changed by conjugation']} nontrivial conjugations.")


if __name__ == "__main__":
    assert mul(2, 3) != mul(3, 2)
    for x, y, z in product(Q8, repeat=3):
        assert mul(x, inv(x)) == 1 and mul(mul(x, y), z) == mul(x, mul(y, z))
    check_fold((6, 5, 5, 4), (2, 2, 3, 2), 36)
    check_fold((4, 4, 4, 5), (0, 2, 3, 1), 20261124)
    check_fold((2, 1, 4, 5), (1, 1, 1, 2), 20261125)
    check_fold((2, 2, 3, 4), (2, 1, 1, 1), 20261126)
