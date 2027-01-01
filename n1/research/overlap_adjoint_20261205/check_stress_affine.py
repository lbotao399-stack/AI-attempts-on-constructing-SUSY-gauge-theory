"""Exact checks for stress_pair_to_triple.md §§2, 4 and 5."""

from fractions import Fraction as Q
from itertools import permutations, product

AXES = range(4)
PAIRS = [(a, b) for a, b in product(AXES, repeat=2) if a < b]


def matrix(entry):
    return [[entry(i, j) for j in AXES] for i in AXES]


def weyl(p, field):
    """Diagonal Weyl coefficients for a symmetric polarization."""
    edge = {(a, b): p[a]**2 * field[b][b] + p[b]**2 * field[a][a]
            - 2*p[a]*p[b]*field[a][b] for a, b in PAIRS}
    row = [sum(edge[pair] for pair in PAIRS if i in pair) for i in AXES]
    return [edge[a, b] - Q(row[a] + row[b], 2) + Q(sum(row), 6) for a, b in PAIRS]


def pair(p, s, t):
    return sum(a*b for a, b in zip(weyl(p, s), weyl(p, t)))


def check_axes():
    p = (2, -3, 5, 7)
    s = matrix(lambda i, j: (i+2)*(j+2) + (i == j))
    t = matrix(lambda i, j: (i+j)**2 - 7*(i == j))
    value = pair(p, s, t)
    assert value != 0 and value == pair(tuple(-a for a in p), t, s)
    for k in AXES:
        gauge = matrix(lambda i, j: p[i]*(j == k) + p[j]*(i == k))
        assert weyl(p, gauge) == [0]*6
        assert pair(p, gauge, s) == pair(p, t, gauge) == 0
    assert weyl(p, matrix(lambda i, j: int(i == j))) == [0]*6
    for perm in permutations(AXES):
        for signs in product((-1, 1), repeat=4):
            def rotate(field):
                return matrix(lambda i, j: signs[i]*signs[j]*field[perm[i]][perm[j]])

            point = [signs[i]*p[perm[i]] for i in AXES]
            assert pair(point, rotate(s), rotate(t)) == value


def check_rotation():
    s = matrix(lambda i, j: (0, 0, 1, -1)[i] * (i == j))
    # Each restricted polynomial is quartic. Five nodes per axis determine it.
    for x, y in product(range(-2, 3), repeat=2):
        value = pair((x, y, 0, 0), s, s)
        assert value == (x*x - y*y)**2
        # Uniform SO(2) average: cos²(2t) and sin²(2t) average to 1/2.
        average = Q((x*x - y*y)**2 + (2*x*y)**2, 2)
        assert average == Q((x*x + y*y)**2, 2)
        assert -y*2*x*(x*x + y*y) + x*2*y*(x*x + y*y) == 0
    # Read the linear coefficient along (1-2t, 2+t) from the actual perturbation.
    def along(t):
        return pair((1-2*t, 2+t, 0, 0), s, s)

    assert (-along(2) + 8*along(1) - 8*along(-1) + along(-2))/12 == 48


def check_spin():
    for i, j in product(AXES, repeat=2):
        theta = matrix(lambda a, b: int(sorted((a, b)) == sorted((i, j))))

        def orbital(a, n, b, t):
            return (-(a == n)*theta[b][t] + (b == n)*theta[a][t]
                    + (b == t)*theta[a][n] - (a == t)*theta[b][n])

        for a, n, b, t in product(AXES, repeat=4):
            spin = ((a == b)*theta[n][t] - (n == b)*theta[a][t]
                    + (a == t)*theta[b][n] - (n == t)*theta[b][a])
            assert orbital(a, n, b, t) - orbital(n, a, b, t) + spin == 0
            assert orbital(a, n, b, t) == -orbital(b, t, a, n)


def check_relative_degree():
    # Coefficient of z² for p -> z*p and q -> K-z*p, by exact polarization.
    p, K = (1, -3, 5, 7), (2, 4, -5, 1)
    for a, b, c in product(AXES, repeat=3):
        def terms(z):
            q = [K[i] - z*p[i] for i in AXES]
            return (z*p[a]*q[b], z*z*p[a]*p[c]*q[b],
                    -z*p[a]*(q[b]*q[c] + q[c]*q[b]))

        quadratic = tuple(Q(x+y, 2) for x, y in zip(terms(1), terms(-1)))
        assert quadratic == (-p[a]*p[b], p[a]*p[c]*K[b],
                             2*p[a]*(p[b]*K[c] + p[c]*K[b]))


def sparse_rank(columns):
    """Exact elimination of sparse polynomial columns."""
    basis = {}
    for column in columns:
        col = {k: Q(v) for k, v in column.items() if v}
        while col:
            k = min(col)
            if k not in basis:
                basis[k] = {t: v/col[k] for t, v in col.items()}
                break
            factor = col[k]
            for t, v in basis[k].items():
                col[t] = col.get(t, 0) - factor*v
                if not col[t]:
                    del col[t]
    return len(basis)


def check_triple_kernel():
    """Compute W4 by restricting two independent quadratic tensors to q=-p."""
    from collections import Counter
    from itertools import combinations_with_replacement as pairs_with_repetition

    # Coordinates are (symmetric tensor indices, sorted derivative indices).
    # Use all 21 symmetric products of the six v_ab. One relation is allowed.
    def terms(edge):
        a, b = edge
        return [(b, a, 1), (a, b, -1)]

    labels = list(pairs_with_repetition(PAIRS, 2))
    quadratic = {}
    for e, f in labels:
        col = Counter()
        for a, b in [(e, f), (f, e)]:
            for (i, x, u), (j, y, v) in product(terms(a), terms(b)):
                if i <= j:
                    col[(i, j), tuple(sorted((x, y)))] += u*v
        quadratic[e, f] = col
    assert sparse_rank(quadratic.values()) == 20

    def tensors(a, b, restrict):
        for (i, p), u in quadratic[a].items():
            for (j, q), v in quadratic[b].items():
                powers = tuple(sorted(p+q)) if restrict else (p, q)
                yield (i, j, powers), u*v

    def columns(restrict):
        for a, b in product(labels, repeat=2):
            col = Counter()
            for key, value in tensors(a, b, restrict):
                col[key] += value
            yield col

    ranks = tuple(sparse_rank(columns(restrict)) for restrict in (False, True))
    assert ranks == (400, 364), ranks

    # Project spanning columns of Sym²(L2) x exterior²(V) to proper signed
    # invariants, then check that restriction has no kernel there.
    def projected(restrict):
        for a, b in pairs_with_repetition(labels, 2):
            for edge in PAIRS:
                edges = a + b + (edge,)
                counts = Counter(i for e in edges for i in e)
                odd = counts[0] % 2
                if any(counts[i] % 2 != odd for i in AXES):
                    continue
                orbit = Counter()
                for perm in permutations(AXES):
                    inversions = sum(perm[i] > perm[j] for i, j in PAIRS)
                    flips = sum(perm[i] > perm[j] for i, j in edges)
                    rotated = [tuple(sorted((perm[i], perm[j]))) for i, j in edges]
                    first = tuple(sorted(rotated[:2]))
                    last = tuple(sorted(rotated[2:4]))
                    for left, right in [(first, last), (last, first)]:
                        orbit[left, right, rotated[4]] += (-1)**(flips + odd*inversions)
                col = Counter()
                for (left, right, tag), weight in orbit.items():
                    if weight:
                        for key, value in tensors(left, right, restrict):
                            col[tag, key] += weight*value
                yield col

    invariant = tuple(sparse_rank(projected(r)) for r in (False, True))
    assert invariant[0] == invariant[1], invariant
    print("PASS: rank before/after q=-p", ranks, "symmetric signed invariants", invariant)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_axes()
    check_rotation()
    check_spin()
    check_relative_degree()
    check_triple_kernel()
    print("PASS: signed axes, both divergences, trace, affine 48 -> 0, spin and jets")
