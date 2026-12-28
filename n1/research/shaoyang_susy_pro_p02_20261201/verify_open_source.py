#!/usr/bin/env python3
"""Exact finite checks for open_source_dependence.md; standard library only.

No physical gauge integral, endpoint sign, or volume-uniform numerical
validation is represented by these finite matrix and path identities.
"""

from collections import defaultdict
from fractions import Fraction as Q
import json


def zero(n, m=None):
    return [[Q(0) for _ in range(m or n)] for _ in range(n)]


def eye(n):
    a = zero(n)
    for i in range(n):
        a[i][i] = Q(1)
    return a


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def product(*args):
    out = args[0]
    for a in args[1:]:
        out = mul(out, a)
    return out


def inverse(a):
    n = len(a)
    aug = [list(row) + list(unit) for row, unit in zip(a, eye(n))]
    for j in range(n):
        pivot = next(i for i in range(j, n) if aug[i][j])
        aug[j], aug[pivot] = aug[pivot], aug[j]
        c = aug[j][j]
        aug[j] = [x / c for x in aug[j]]
        for i in range(n):
            if i != j:
                c = aug[i][j]
                aug[i] = [x - c * y for x, y in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def rank(a):
    a = [list(row) for row in a]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        c = a[r][j]
        a[r] = [x / c for x in a[r]]
        for i in range(len(a)):
            if i != r:
                c = a[i][j]
                a[i] = [x - c * y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def kron(a, b):
    return [[a[i][j] * b[k][l] for j in range(len(a[0]))
             for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]


def norm_sq(a):
    return sum((x * x for row in a for x in row), Q(0))


def check_inverse_derivatives():
    # Generic rational matrix identity. This fixture is not a physical model.
    d = [[Q(x) for x in row] for row in [
        [5, 1, 0, 1, 0, 0], [0, 6, 1, 0, 1, 0],
        [1, 0, 7, 0, 0, 1], [1, 0, 0, 8, 1, 0],
        [0, 1, 0, 0, 9, 1], [0, 0, 1, 1, 0, 10]]]
    x, y = zero(6), zero(6)
    x[0][1], x[1][0] = Q(1), Q(-1)
    y[4][5], y[5][4] = Q(1), Q(-1)
    c = inverse(d)
    ce = scale(-1, product(c, x, c))
    cf = scale(-1, product(c, y, c))
    a, b = product(c, x, c, y, c), product(c, y, c, x, c)
    mixed = add(a, b)
    assert mul(d, c) == eye(6)
    assert add(mul(d, ce), mul(x, c)) == zero(6)
    assert add(mul(d, cf), mul(y, c)) == zero(6)
    assert add(add(mul(d, mixed), mul(x, cf)), mul(y, ce)) == zero(6)
    assert a != b
    # Either missing ordering must be detected.
    assert add(add(mul(d, a), mul(x, cf)), mul(y, ce)) != zero(6)
    assert add(add(mul(d, b), mul(x, cf)), mul(y, ce)) != zero(6)
    # Fixed endpoint blocks: two crossing geometries in the exact order.
    sub = lambda a, rows, cols: [[a[i][j] for j in cols] for i in rows]
    e, f = [0, 1], [4, 5]
    cee, cef, cfe, cff = (sub(c, e, e), sub(c, e, f),
                         sub(c, f, e), sub(c, f, f))
    xe, yf = sub(x, e, e), sub(y, f, f)
    expected = add(product(cee, xe, cef, yf, cff),
                   product(cef, yf, cfe, xe, cef))
    assert sub(mixed, e, f) == expected
    return {"identity": "pass", "omitted_order_controls": 2,
            "endpoint_block_identity": "pass"}


def check_full_stencil_coefficient():
    # Original project gamma_0, all four spinors retained.
    gamma0 = zero(4)
    for i, sign in enumerate([1, 1, -1, -1]):
        gamma0[i][i] = Q(sign)
    pm = scale(Q(1, 2), add(eye(4), scale(-1, gamma0)))
    pp = scale(Q(1, 2), add(eye(4), gamma0))
    assert add(pm, pp) == eye(4)
    assert mul(pm, pp) == zero(4)
    assert mul(pm, pm) == pm and mul(pp, pp) == pp
    generators = [
        [[0, 0, 0], [0, 0, -1], [0, 1, 0]],
        [[0, 0, 1], [0, 0, 0], [-1, 0, 0]],
        [[0, -1, 0], [1, 0, 0], [0, 0, 0]],
    ]
    fixtures = []
    for index, j in enumerate(generators):
        j = [[Q(x) for x in row] for row in j]
        j2 = mul(j, j)
        forward, reverse = kron(pm, j2), kron(pp, j2)
        assert rank(forward) == rank(reverse) == 4
        assert norm_sq(forward) == norm_sq(reverse) == 4
        assert forward != zero(12) and reverse != zero(12)
        for seam_sign in [-1, 1]:
            assert rank(scale(seam_sign, reverse)) == 4
            assert norm_sq(scale(seam_sign, reverse)) == 4
        assert scale(-1, reverse) != reverse
        fixtures.append({"color_generator": index + 1,
                         "forward_rank": 4, "reverse_rank": 4,
                         "forward_frobenius_squared": "4",
                         "reverse_frobenius_squared": "4",
                         "antiperiodic_seam_signs_checked": [-1, 1]})

    # Enumerate ALL nearest-neighbor paths in four dimensions, not a 1-D model.
    n, t = 36, 12
    paths = {(0, 0, 0, 0): 1}
    first_arrival = None
    for step in range(1, t + 1):
        nxt = defaultdict(int)
        for site, count in paths.items():
            for mu in range(4):
                for sign in [-1, 1]:
                    dest = list(site)
                    dest[mu] = (dest[mu] + sign) % n
                    nxt[tuple(dest)] += count
        paths = nxt
        if paths.get((t, 0, 0, 0), 0) and first_arrival is None:
            first_arrival = step
    assert first_arrival == t
    assert paths[(t, 0, 0, 0)] == paths[((n - t) % n, 0, 0, 0)] == 1
    assert t - 2 == 10  # first/last marked LINK endpoint-set distance
    return {"N": n, "t": t, "first_arrival": first_arrival,
            "full_4d_shortest_paths_each_orientation": 1,
            "backward_path_from_zero_seam_sign": -1,
            "reversed_endpoints_t_to_zero_seam_sign": 1,
            "marked_link_endpoint_distance": t - 2,
            "spin_color_fixtures": fixtures}


def main():
    result = {"status": "pass", "arithmetic": "exact rational / integer",
              "primary_groups": 2,
              "inverse_derivatives": check_inverse_derivatives(),
              "original_stencil_coefficient": check_full_stencil_coefficient(),
              "physical_integral_evaluated": False,
              "physical_endpoint_sign_certified": False}
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
