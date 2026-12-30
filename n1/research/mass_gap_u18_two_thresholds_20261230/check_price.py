"""Exact free-field coefficient check for SectorGap.Point.price, standard library.

Matrices use the U01 basis. All imaginary components have one global
factor i, recorded on each bilinear, so that every contraction is
computed using integers and rational numbers. No numerical fit.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod

I = range(4)
LABELS = range(6)
COLORS = 3
# gammaSpin at lattice indices 3, 0, 1, 2. Remove i in indices 0 and 2.
GAMMA = (
    ((0,0,1,0), (0,0,0,1), (1,0,0,0), (0,1,0,0)),
    ((0,0,0,-1), (0,0,-1,0), (0,1,0,0), (1,0,0,0)),
    ((0,0,0,-1), (0,0,1,0), (0,1,0,0), (-1,0,0,0)),
    ((0,0,-1,0), (0,0,0,1), (1,0,0,0), (0,-1,0,0)),
)
C = ((0,-1,0,0), (1,0,0,0), (0,0,0,1), (0,0,-1,0))
PHASE = (0,0,0,1,0,1)
ADJOINT = (1,0,2,3,4,5)
SIGN = (1,1,1,-1,-1,-1)


def mul(a, b):
    return tuple(tuple(sum(a[i][j]*b[j][k] for j in I) for k in I) for i in I)


def transpose(a):
    return tuple(zip(*a))


def scale(s, a):
    return tuple(tuple(s*x for x in r) for r in a)


def diag(v):
    return tuple(tuple(int(i == j)*v[i] for j in I) for i in I)


IDENTITY = diag([1,1,1,1])
BILINEAR = (mul(C, diag([1,1,0,0])), mul(C, diag([0,0,1,1]))) + tuple(
    mul(mul(C, g), diag([1,1,-1,-1])) for g in GAMMA)
REFLECT = mul(C, GAMMA[0])
# gammaSpin[3] C^-1 for negative time difference, divided by |x_left-x_right|^-3.
KERNEL = mul(GAMMA[0], C)


def matrices():
    assert mul(C, C) == scale(-1, IDENTITY)
    for i, g in enumerate(GAMMA):
        assert mul(g, g) == scale((-1)**PHASE[i+2], IDENTITY)
        for h in GAMMA[:i]:
            assert mul(g, h) == scale(-1, mul(h, g))
    for i, a in enumerate(BILINEAR):
        assert transpose(a) == scale(-1, a)
        reflected = mul(transpose(REFLECT), mul(a, REFLECT))
        # Complex conjugation and reversal of the two legs.
        assert scale(-(-1)**PHASE[i], reflected) == scale(SIGN[i], BILINEAR[ADJOINT[i]])
    assert KERNEL[0][3] == 1 and KERNEL[1][2] == -1


def options(a):
    return tuple((i, j, a[i][j]) for i, j in combinations(I, 2) if a[i][j])


@lru_cache(None)
def matchings(legs):
    """Signed matchings of the full normal-ordered word, in leg order."""
    if not legs:
        return ((1, ()),)
    i, *rest = legs
    answer = []
    for m, j in enumerate(rest):
        if i//2 == j//2:
            continue
        for sign, edges in matchings(tuple(rest[:m] + rest[m+1:])):
            answer.append(((-1)**m * sign, ((i, j),) + edges))
    return tuple(answer)


def color_factor(n, edges):
    """All pairings in a connected component must carry the same color."""
    sets = [{i} for i in range(n)]
    for a, b in edges:
        left = next(g for g in sets if a in g)
        right = next(g for g in sets if b in g)
        if left != right:
            sets.remove(right)
            left.update(right)
    return COLORS ** len(sets)


@lru_cache(None)
def contractions(row):
    n = len(row)
    g = Counter()
    for sign, pairs in matchings(tuple(range(2*n))):
        edges = tuple(sorted((i//2, j//2) for i, j in pairs))
        weight = sign * color_factor(n, edges)
        for factors in product(*(options(BILINEAR[a]) for a in row)):
            spins = tuple(x for i, j, _ in factors for x in (i, j))
            g[edges] += weight * prod(c for _, _, c in factors) * prod(
                KERNEL[spins[i]][spins[j]] for i, j in pairs)
    phase = sum(PHASE[a] for a in row)
    assert phase % 2 == 0 or not any(g.values())
    return {e: v*(-1)**(phase//2) for e, v in g.items() if v}


def two(a, b):
    return sum(contractions((a,b)).values())


def det(m):
    return sum((-1)**sum(p[i] > p[j] for i,j in combinations(LABELS,2))
               * prod(m[i][p[i]] for i in LABELS) for p in permutations(LABELS))


def pieces(a, b):
    row = (ADJOINT[b], ADJOINT[a], a, b)
    return {e: SIGN[a]*SIGN[b]*v for e, v in contractions(row).items()}


def value(expansion, t, d):
    points = (-t-d, -t, t, t+d)
    return sum((Q(v, prod((points[j] - points[i])**3 for i,j in e))
                for e, v in expansion.items()), Q(0))


def price(t, d):
    total = Q(0)
    for a,b in product(LABELS, repeat=2):
        m = Q(two(a, b), d**6)
        g = value(pieces(a,b), t, d)
        residual = m*m - 2*m*m + g
        assert residual >= 0
        total += residual
    return total


def check():
    matrices()
    matrix = tuple(tuple(two(i,j) for j in LABELS) for i in LABELS)
    expected = (3,3,6,-6,-6,-6)
    assert matrix == tuple(tuple(expected[i] * int(j == ADJOINT[i]) for j in LABELS)
                           for i in LABELS)
    assert det(matrix) == 11664
    # Equal axial and mass mixing within each block is allowed. No cross-block entries.
    assert all((i < 2) == (j < 2) or not matrix[i][j] for i,j in product(LABELS,repeat=2))
    # Disconnected terms cancel the target exactly. Every other matching
    # contains at least two edges between the two pairs.
    residual = Counter()
    for a,b in product(LABELS, repeat=2):
        g = pieces(a,b)
        split = ((0,1), (0,1), (2,3), (2,3))
        assert g.pop(split,0) == two(a,b)**2
        for edges, v in g.items():
            assert sum(i < 2 <= j for i,j in edges) in (2,4)
            residual[edges] += v
    # There is one distance 2 and three distances 1 in the limit,
    # in units of the channel's own short distance. t here is t_Lean + 1.
    assert +residual == Counter({
        ((0,2), (0,2), (1,3), (1,3)): 162,
        ((0,3), (0,3), (1,2), (1,2)): 900,
        ((0,1), (0,3), (1,2), (2,3)): 300,
    })
    assert -residual == Counter({
        ((0,2), (0,3), (1,2), (1,3)): 300,
        ((0,1), (0,2), (1,3), (2,3)): 96,
    })
    cap = 4*sum(abs(v) for v in residual.values())
    assert cap == 7032
    last = None
    for t in (1,2,4,8,16,32):
        total = price(t, 2) + 3*price(t, 1)
        assert total == value(residual, t, 2) + 3*value(residual, t, 1)
        assert 0 < total <= Q(cap, (2*t)**6)
        assert last is None or total < last
        last = total
        print(f"Height {t:2}: 144-entry free price {float(total):.9e}")
    print(f"PASS  det = {det(matrix)}, cost ≤ {cap} / (2 height)^6")


if __name__ == "__main__":
    check()
