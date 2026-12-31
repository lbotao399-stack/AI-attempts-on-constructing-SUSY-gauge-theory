"""Exact small controls for the centered congruence. Python >= 3.9, standard library."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
from random import Random


def require(ok):
    if not ok:
        raise ArithmeticError("centered control failed")


# On a quartet C and J square to -1, anticommute and Pf(C) = 1.
# The normal block is D = c^2 + c*s*J. C implements the charge transpose.
C = ((0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 1), (0, 0, -1, 0))
J = ((0, 0, 1, 0), (0, 0, 0, -1), (-1, 0, 0, 0), (0, 1, 0, 0))
R = range(4)
levels = [(Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13)), (Q(1), Q(0))]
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
        b = mul(mat(-m*s*s, c*s), C) if c else mul(mat(-1, 0), C)
        return sum(f[i][4*h+r]*b[r][z]*f[j][4*h+z] for r in R for z in R)

    @lru_cache(None)
    def expand(xs):
        if not xs:
            return 1
        y, u, v = xs[:-2], xs[-2], xs[-1]
        return (pair(v, u)*expand(y) -
                sum(pair(v, z)*expand(y[:i]+(u,)+y[i+1:]) for i, z in enumerate(y)))
    return v*expand(tuple(range(len(f))))


def transpose(a):
    return list(map(list, zip(*a)))


def root(c, s):
    return mat(s*s + s, -c*s)


def rotate(f, wrong=False):
    y = []
    for row in f:
        b = []
        for j, (c, s) in enumerate(levels):
            a = mat(s*s, -c*s) if wrong else root(c, s)
            b.extend(sum(row[4*j+h]*a[h][z] for h in R) for z in R)
        y.append(b)
    return y


def charges():
    for c, s in levels:
        n = root(c, s)
        w = 2*(s*s+s)
        require(mul(C, n) == mul(transpose(n), C))
        require(mul(n, n) == mat(w*s*s, -w*c*s))
        require(mul(n, transpose(n)) == mat(w*s, 0))
        for m in (Q(0), Q(1, 307), Q(1, 3), Q(1)):
            a = mat(c*c + m*s*s, (m-1)*c*s)
            b = mat(m*s*s, -c*s)
            require(mul(mul(n, mul(a, C)), transpose(n)) ==
                    [[w*x for x in row] for row in mul(b, C)])
    print("radial, charge, bilinear checks", len(levels), 4*len(levels))


def cases():
    count = live = endpoints = wrong = 0
    for d in range(9):
        for k in range(12):
            if k < 4:
                p = [j % 3 for j in range(d) for _ in R[:2]]
            elif k < 7:
                p = [rng.randrange(3) for _ in range(d) for _ in R[:2]]
            elif k == 7:
                p = [0]*(2*d)
            else:
                p = [rng.randrange(len(levels)) for _ in range(2*d)]
            rng.shuffle(p)
            f = [[rng.randrange(-6, 7) if i//4 == h else 0 for i in range(size)]
                 for h in p]
            r = rotate(f)
            w = prod((2*s*(s+1))**(p.count(i)//2) for i, (_, s) in enumerate(levels))
            for m in (Q(0), Q(1, 307), Q(1, 3), Q(1)):
                z = extended_pf(r, m)
                v = resolved(f, p, m)
                require(z == w*v and (w or v == 0))
                count += 1
                live += int(bool(z))
                endpoints += int(bool(z) and not m)
                if v and m and k == 0:
                    wrong += int(extended_pf(rotate(f, True), m) != v)
    require(live > 50 and endpoints > 2 and wrong >= 5)
    print("bordered congruence", count, "nonzero", live, "nonzero at zero", endpoints)
    print("failures from applying the full complement twice", wrong)


def travel():
    tests = 0
    for j in range(2, 65):
        c = Q(2*j, j*j+1)
        s = Q(j*j-1, j*j+1)
        a = b = Q(0)
        for i in range(1, 257):
            u = Q(i, 256*j)
            x = (1-u*u)/(1+u*u)
            y = 2*u/(1+u*u)
            t = c*y/(s*x)
            if t > 1:
                break
            require((x*x+y*y == 1) and x <= 1-a and b <= y)
            require((y+1-x)/2 <= min(1, t/c))
            a, b = 1-x, y
            tests += 1
    print("rational angular tests", tests)


if __name__ == "__main__":
    charges()
    cases()
    travel()
