"""Rational checks on skew overlap pencils, including nonzero index.

These synthetic pencils test the algebra only. No inference that a true
admitted periodic gauge field of index two exists is used or intended.
"""
from collections import Counter
from fractions import Fraction as Q
from math import lcm, prod
from random import Random

stats = Counter()
rng = Random(20261230)


def check(key, ok):
    if not ok:
        raise AssertionError(key)
    stats[key] += 1


def tr(a):
    return [list(r) for r in zip(*a)]


def mul(a, b):
    t = tr(b)
    return [[sum(x*y for x, y in zip(row, col) if x and y) for col in t] for row in a]


def scale(x, a):
    return [[x*y for y in row] for row in a]


def add(a, b):
    return [[x+y for x, y in zip(u, v)] for u, v in zip(a, b)]


def diag(d):
    return [[x if i == j else 0 for j in range(len(d))] for i, x in enumerate(d)]


def bordered(a, x, y):
    n, k = len(a), len(y)
    return [row + [y[j][i] for j in range(k)] for i, row in enumerate(a)] + [
        row+[0]*k for row in x]


def eliminate(a):
    # Fraction-free elimination with exact divisions, allowing empty columns.
    n = len(a)
    den = lcm(*(x.denominator for row in a for x in row))
    z = [[int(x*den) for x in row] for row in a]
    r, last, sign = 0, 1, 1
    for j in range(n):
        row = next((u for u in range(r, n) if z[u][j]), None)
        if row is None:
            continue
        if row != r:
            z[row], z[r] = z[r], z[row]
            sign = -sign
        pivot = z[r][j]
        for i in range(r+1, n):
            for k in range(j+1, n):
                z[i][k], rem = divmod(pivot*z[i][k]-z[i][j]*z[r][k], last)
                if rem:
                    raise ArithmeticError("non-exact division")
        r, last = r+1, pivot
    return n-r, Q(sign*last, den**n) if r == n else Q(0)


def pencil(pairs):
    # A block has two plus slots and two minus slots. Endpoint bits give
    # their D eigenvalues. A rational angle gives a non-real conjugate pair.
    n, base = len(pairs)*4, []
    c, d = diag([0]*n), diag([0]*n)
    g = [1, 1, -1, -1]*len(pairs)
    for u, block in enumerate(pairs):
        j = 4*u
        for k, s in [(j, 1), (j+2, -1)]:
            c[k][k+1], c[k+1][k] = -s, s
        if isinstance(block, tuple):
            x, y = block
            a = [x, x, y, y]
        else:
            t = Q(block)
            x, y = 1/(1+t*t), t/(1+t*t)
            a = [x]*4
            for i in range(2):
                d[j+i][j+i+2], d[j+i+2][j+i] = y, -y
        for i, val in enumerate(a):
            d[j+i][j+i] = val
        base += a
    ident = diag([1]*n)
    chir = diag(g)
    a0 = mul(c, d)
    opposite = mul(chir, add(ident, scale(-2, d)))
    nu = sum(t*(1-x) for t, x in zip(g, base))
    check("skew", tr(a0) == scale(-1, a0))
    check("involution", mul(opposite, opposite) == ident)
    check("reflected", mul(chir, a0) == scale(-1, mul(a0, opposite)))
    check("normal levels", mul(tr(a0), a0) == diag(base))
    check("signed charge", nu.denominator == 1 and nu % 2 == 0)
    return ident, g, c, d, a0, opposite, base, int(nu)


def cases():
    return [[(0, 1)], [(1, 0)], [(0, 0)], [(1, 1)], [2], [(0, 1), (0, 1)],
            [(1, 0), (1, 0)], [(0, 0), (0, 0)], [(0, 1), (1, 0)],
            [(1, 1), (0, 1)], [Q(3, 4), 2], [(0, 1), Q(4, 3)],
            [2, 3, 4], [(0, 1), (0, 1), 2], [(1, 0), (1, 0), (0, 0)]]


def rows(ident, g, base):
    zero = [j for j, x in enumerate(base) if not x]
    n = len(g)
    yield [], []
    if zero:
        yield [ident[i] for i in zero], [g[i] for i in zero]
        keep = zero[2:]
        yield [ident[i] for i in keep], [g[i] for i in keep]
    for k in sorted({1, 2, 4, 6, n, n+2}):
        for _ in range(2):
            signs = [rng.choice([-1, 1]) for _ in range(k)]
            f = [[rng.randrange(-2, 3) if s == t else 0 for s in g] for t in signs]
            yield f, signs
        j = rng.sample(range(n), min(n, k))
        yield [ident[i] for i in j], [g[i] for i in j]


def test_pencil(blocks):
    ident, g, c, d, a0, opposite, base, index = pencil(blocks)
    n = len(g)
    words = list(rows(ident, g, base))
    for m in [Q(0), Q(1, 256), Q(1, 7), Q(2, 3), Q(1)]:
        z = add(scale(m, ident), scale(1-m, d))
        contact = add(z, scale(-1, ident))
        a = mul(c, z)
        levels = [x+(1-x)*m*m for x in base]
        check("mass gram", mul(tr(a), a) == diag(levels))
        check("index count", abs(index) <= levels.count(m*m))
        check("exact lower contact", mul(contact, opposite) == mul(diag(g), contact))
        for f, signs in words:
            k = len(f)
            bottom = mul(f, contact)
            gap, _ = eliminate(bordered(a0, bottom, f))
            imbalance = abs(index-sum(signs))
            check("trace and defect", imbalance <= gap)
            _, value = eliminate(bordered(a, bottom, f))
            if value and imbalance and m:
                stats["mass correction necessary"] += 1
            if m == 0:
                check("zero mass rule", not imbalance or value == 0)
                if value and 0 in base:
                    stats["saturated massless read"] += 1
            price = (1-m)**k*prod(sum(x*x for x in r) for r in f)
            for delta in {0, gap, imbalance}:
                q = k+delta
                for b in (Q(1, 128), Q(1, 4), Q(1)):
                    if b < m:
                        continue
                    y = sorted(levels)
                    bound = prod(max(b*b, v) if i < q else v for i, v in enumerate(y))
                    lhs = b**(2*q)*value**2
                    rhs = (m**delta*price)**2*bound
                    check("restricted fourth power", lhs <= rhs)
                    if lhs == rhs and lhs and delta:
                        stats["nonzero sharp case"] += 1
                    if value and delta and 0 < m < b and lhs > (m/b)**2*rhs:
                        stats["extra power refuted"] += 1
                    if value and 0 < m < b and 0 < q < n and y[q] < b*b:
                        stats["unused low factors preserved"] += 1


def mixed_border():
    # General real non-skew bulk and independent upper and lower edges.
    # A and V have norm at most one by row and column sums.
    for _ in range(224):
        n, k = rng.randrange(1, 9), rng.randrange(0, 5)
        t = rng.choice([Q(0), Q(1, 16), Q(1, 2), Q(1), Q(3, 2)])
        a = diag([rng.choice([Q(0), t if t <= 1 else Q(1), Q(1, 2)]) for _ in range(n)])
        v = diag([rng.choice([0, 1, -1]) for _ in range(n)])
        perm = rng.sample(range(n), n)
        a, v = [a[j] for j in perm], [v[j] for j in perm]
        x, y = ([[rng.randrange(-1, 2) for _ in range(n)] for _ in range(k)] for _ in range(2))
        base = add(a, scale(-t, v))
        gap, _ = eliminate(bordered(base, x, y))
        _, value = eliminate(bordered(a, x, y))
        check("mixed determinant", value**2 <=
              t**(2*gap)*prod(sum(w*w for w in r) for r in x+y))
        if gap and value:
            stats["genuine mixed defect"] += 1


if __name__ == "__main__":
    for blocks in cases():
        test_pencil(blocks)
    mixed_border()
    for key in ["nonzero sharp case", "mass correction necessary", "extra power refuted",
                "unused low factors preserved", "genuine mixed defect", "saturated massless read"]:
        if not stats[key]:
            raise AssertionError("missing witness: "+key)
    print("PASS", sum(stats.values()), "exact checks and witnesses", dict(sorted(stats.items())))
