"""Exact, independent small exterior and path controls. No Monte Carlo inputs."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import isqrt, prod
from random import Random


def check(test):
    if not test:
        raise ArithmeticError("failed quartet control")


# The matrices are oriented so Pf(aJ+bK) = a^2+b^2 on a single quartet.
J = ((0, 1, 1), (2, 3, 1))
K = ((0, 2, 1), (1, 3, -1))
matches = ((0, 1, 2, 3, 1), (0, 2, 1, 3, -1), (0, 3, 1, 2, 1))
plain = (1, 1, 1)


def levels(r):
    """r kernel pairs followed by two equal quartets and one unit pair."""
    u = 2*r
    z = [(Q(0), Q(1), [(2*i, 2*i+1, 1) for i in range(r)], [], r)] if r else []
    shifted = lambda T: [(i+b, j+b, e) for b in (u, u+4) for i, j, e in T]
    return z + [(Q(3, 5), Q(4, 5), shifted(J), shifted(K), 4),
                (Q(1), Q(0), [(u+8, u+9, 1)], [], 1)]


def cost(L, m):
    c, s = L[:2]
    return c*c + (m*s)**2


def vacuum(r, m):
    return m**r * prod(cost(L, m)**(L[-1]//2) for L in levels(r) if L[0])


def skew(L, f, g, j, k):
    def read(pairs):
        return sum(e*(f[u]*g[v] - f[v]*g[u]) for u, v, e in pairs)
    return j*read(L[2]) + k*read(L[3])


def source(L, f, g, b, m):
    theta, coeff, direct = b
    c, s = L[:2]
    if c == 0:  # m times this line
        return skew(L, f, g, (1-theta*m)*coeff + m*direct, 0)
    t = (1-theta*m)*coeff / cost(L, m)
    return skew(L, f, g, direct + t*m*s*s, t*c*s)


def cleared(r, m, X, Y, F, b=plain, e=plain):
    z = int(X[0] == 0) + int(Y[0] == 0)
    if z > r:
        return Q(0)
    p = m**(r-z) * prod(cost(L, m)**(L[-1]//2) for L in levels(r) if L[0])
    return p * source(X, *F[:2], b, m) * source(Y, *F[2:], e, m)


def signs(t):
    return (-1)**sum(x > y for i, x in enumerate(t) for y in t[i+1:])


P = [(p, signs(p)) for p in permutations(range(4))]


def minors(F):
    for I in combinations(range(len(F[0])), 4):
        d = sum(e*prod(F[i][I[p[i]]] for i in range(4)) for p, e in P)
        if d:
            yield I, (-1)**sum(I)*d


def exterior(r, m):
    n = 2*r+10
    A = [[Q(0)]*n for _ in range(n)]
    for c, s, jl, kl, _ in levels(r):
        for x, T in ((c*c+m*s*s, jl), ((1-m)*c*s, kl)):
            for i, j, e in T:
                A[i][j] = x*e
                A[j][i] = -x*e

    @lru_cache(None)
    def pf(I):
        if not I:
            return Q(1)
        return sum((-1)**(j+1)*A[I[0]][I[j]]*pf(I[1:j]+I[j+1:])
                   for j in range(1, len(I)) if A[I[0]][I[j]])

    check(pf(tuple(range(n))) == vacuum(r, m))
    return lambda terms: sum(d * pf(tuple(i for i in range(n) if i not in I)) for I, d in terms)


def quartets(rng):
    tests = signs_checked = 0
    survive = [0]*5
    for r in range(5):
        L = levels(r)
        masses = [Q(0), Q(1, 65536), Q(3, 17), Q(1)]
        exact = [(m, exterior(r, m)) for m in masses]
        for _ in range(8):
            F = [[rng.randrange(-2, 3) for _ in range(2*r+10)] for _ in range(4)]
            terms = list(minors(F))
            for m, read in exact:
                slices = [e*cleared(r, m, X, Y, [F[i] for i in order])
                          for X, Y in product(L, repeat=2) for *order, e in matches]
                value = read(terms)
                check(sum(slices) == value)
                if not m and value:
                    survive[r] += 1
                signs_checked += sum(value != sum(slices)-2*a for a in slices)
                tests += 1
    check(all(survive[:3]) and not any(survive[3:]) and signs_checked)
    return tests, survive


def singular():
    points = [(1, 0), (0, 1)]
    det = lambda u, v: u[0]*v[1]-u[1]*v[0]
    n = 0
    for mask in product((-1, 0, 1), repeat=3):
        residues = [sum(v*e*det(F[i], F[j])*det(F[k], F[l])
                        for v, (i, j, k, l, e) in zip(mask, matches))
                    for F in product(points, repeat=4)]
        check((not any(residues)) == (len(set(mask)) == 1))
        n += len(residues)
    return n


def charge(L, row):
    return sum(row[i]**2 + row[j]**2 for i, j, _ in L[2])


def lower_weight(L, t):
    y = L[1]**2 / cost(L, t)
    q = 10**18
    return Q(isqrt(q*q*y.numerator//y.denominator), q)


def variation(V):
    return sum(abs(a-b) for a, b in zip(V, V[1:]))


def paths(rng):
    count = panels = coupled = 0
    marks = (plain, (0, 1, 0), (Q(1, 2), -1, 1), (1, 0, -1), (Q(2, 5), 1, -1))
    for r, t in product(range(5), (Q(1), Q(1, 7), Q(1, 256))):
        L = levels(r)
        for _ in range(18):
            def draw():
                return [rng.randrange(-2, 3) for _ in range(2*r+10)]
            f, h = draw(), draw()
            Z0 = 1 + vacuum(r, Q(0))
            d = vacuum(r, t)
            power = lambda row: d * sum((1+V[1]**2 / cost(V, t))*charge(V, row) for V in L)
            used = total = raw = normalized = 0
            for X, Y in product(L, repeat=2):
                F = [f, draw(), h, draw()]
                b, e = rng.choice(marks), rng.choice(marks)
                grid = [Q(0)] + sorted(t*rng.randrange(17)/16 for _ in range(9)) + [t]
                values = [cleared(r, m, X, Y, F, b, e) for m in grid]
                v = variation(values)
                u = variation([x*Z0/(1+vacuum(r, m)) for x, m in zip(values, grid)])
                used += charge(X, F[1])*charge(Y, F[3])
                square = d**2 * prod((1+lower_weight(V, t))**2*charge(V, a)*charge(V, k)
                                     for V, a, k in ((X, f, F[1]), (Y, h, F[3])))
                check(max(map(abs, values))**2 <= square and v**2 <= 49*square and u**2 <= 64*square)
                total += max(abs(values[0]), max(v, u)/8)
                raw += v
                normalized += u
                count += 1
            check(total**2 <= 4*used*power(f)*power(h))
            coupled += raw != normalized
            panels += 1
    check(coupled > 0)
    return count, panels, coupled


if __name__ == "__main__":
    rng = Random(2143)
    print("Pfaffian controls and nonzero endpoints by kernel pair count", *quartets(rng))
    print("rank-two multiplier controls", singular())
    print("atomic paths, panels, panels with unequal divisor costs", *paths(rng))
