"""Exact small controls for the ordered roster. Python >= 3.9, standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
from random import Random


def require(ok):
    if not ok:
        raise ArithmeticError("roster control failed")


# On a quartet C and J square to -1, anticommute and Pf(C) = 1.
# The normal block is D = c^2 + c*s*J. C implements the charge transpose.
C = ((0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0))
J = ((0, 0, 1, 0), (0, 0, 0, -1), (-1, 0, 0, 0), (0, 1, 0, 0))
R = range(4)
levels = [(Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(1), Q(0))]
size = 4*len(levels)
rng = Random(3052169)


def mul(a, b):
    return [[sum(a[i][k]*b[k][j] for k in R) for j in R] for i in R]


def mat(x, y):
    return [[x*(i == j)+y*J[i][j] for j in R] for i in R]


def pf(a):
    """Skew elimination with changing pivots, independent of any Wick expansion."""
    a = [list(map(Q, row)) for row in a]
    n = len(a)
    require(all(a[i][j] == -a[j][i] for i in range(n) for j in range(i+1)))
    z = Q(1)
    for i in range(0, n, 2):
        j = i+1
        h = next((k for k in range(j, n) if a[i][k]), None)
        if h is None:
            return 0
        if h != j:
            z = -z
            a[j], a[h] = a[h], a[j]
            for row in a:
                row[j], row[h] = row[h], row[j]
        r = a[i][j]
        z *= r
        for y in range(j+1, n):
            for k in range(y+1, n):
                a[y][k] += (a[i][k]*a[j][y]-a[i][y]*a[j][k])/r
                a[k][y] = -a[y][k]
    return z


def extended_pf(f, m):
    k = len(f)
    a = [[0]*(size+k) for _ in range(size+k)]
    for j, (c, s) in enumerate(levels):
        b = mul(C, mat(c*c + m*s*s, (1-m)*c*s))
        require(pf(b) == c*c + (m*s)**2)
        for u in R:
            for v in R:
                a[4*j+u][4*j+v] = b[u][v]
    for i, row in enumerate(f):
        for u in range(size):
            a[u][size+i], a[size+i][u] = row[u], -row[u]
    return (-1)**(k//2) * pf(a)


def resolved(f, labels, m):
    """Direct positive-mass formula with all powers of m cancelled at kernel slots."""
    spent = [labels.count(h) for h in range(len(levels))]
    if any(u > 4 or u % 2 for u in spent):
        return 0
    v = Q(1)
    for j, (c, s) in enumerate(levels):
        if not c:
            v *= m**(2-spent[j]//2)
        else:
            v *= (c*c+(m*s)**2)**(1-spent[j]//2)

    @lru_cache(None)
    def pair(i, j):
        h = labels[i]
        if h != labels[j]:
            return 0
        c, s = levels[h]
        b = mul(mat(-c*c-m*s*s, (1-m)*c*s), C) if c else mul(mat(-1, 0), C)
        return sum(f[i][4*h+r]*b[r][z]*f[j][4*h+z] for r in R for z in R)

    @lru_cache(None)
    def expand(xs):
        if not xs:
            return 1
        y, u, v = xs[:-2], xs[-2], xs[-1]
        return (pair(v, u)*expand(y) -
                sum(pair(v, z)*expand(y[:i]+(u,)+y[i+1:]) for i, z in enumerate(y)))
    return v*expand(tuple(range(len(f))))


def panels():
    n = nonzero = endpoint = 0
    for d in range(7):
        for rep in range(9):
            if rep < 5:
                tags = list(range(d))
                labels = [p % len(levels) for p in tags for _ in range(2)]
            elif rep < 7:
                labels = [0]*(2*d)
            else:
                labels = [rng.randrange(len(levels)) for _ in range(2*d)]
            rng.shuffle(labels)
            f = [[rng.randrange(-4, 5) if x//4 == c else 0 for x in range(size)]
                 for c in labels]
            for m in (Q(0), Q(1, 101), Q(2, 5), Q(1)):
                z = extended_pf(f, m)
                require(z == resolved(f, labels, m))
                n += 1
                nonzero += int(z != 0)
                endpoint += int(bool(z) and not m)
    require(nonzero > 50 and endpoint > 0)
    print("bordered Pfaffians", n, "nonzero", nonzero, "nonzero at zero", endpoint)


def combinatorics():
    cases = assignments = 0
    for d in range(7):
        @lru_cache(None)
        def by_positions(p):
            if not p:
                return 1
            i, before = p[-1], p[:-1]
            return sum((1 + i + 2*j + i*j)*by_positions(before[:l]+before[l+1:])
                       for l, j in enumerate(before) if i == j)
        table = [0]*(2*d+1)
        for labels in product(range(2), repeat=2*d):
            table[sum(labels)] += by_positions(labels)
            assignments += 1
        for s in range(d+1):
            expected = prod(range(1, 2*d+1, 2))*sum(comb(d, j)*5**j for j in range(s, d+1))
            bound = prod(range(1, 2*d+1, 2))*comb(d, s)*5**s*6**(d-s)
            require(sum(table[max(0, 2*s-1):]) == expected <= bound)
            cases += 1
    print("ordered binary profiles", assignments, "threshold checks", cases)


def obstruction():
    # At exact zero on the kernel quartet, overfilling six slots makes the
    # full word zero but a selected matching diverges as 1/m.
    labels = [0]*6
    rows = [[int(i == j) for i in range(size)] for j in [0, 1, 2, 3, 0, 1]]
    for j in (5, 19, 1009, 100003):
        m = Q(1, j)
        require(extended_pf(rows, m) == resolved(rows, labels, m) == 0)
        single = prod(c*c+(m*s)**2 for c, s in levels)/m**3
        require(single >= Q(9, 25)*j)
    print("overfilled quartet cancellations", 4)


if __name__ == "__main__":
    panels()
    combinatorics()
    obstruction()
