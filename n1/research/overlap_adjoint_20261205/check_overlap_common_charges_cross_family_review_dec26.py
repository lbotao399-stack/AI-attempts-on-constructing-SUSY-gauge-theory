"""Finite checks for overlap_common_charges_cross_family_review_dec26.md (free fields, characters, exponents)."""
import itertools
import math
import random
from fractions import Fraction as Fr

COUNT = 0


def ok(c, what):
    global COUNT
    COUNT += 1
    if not c:
        raise AssertionError(what)


# ------------------------------------------------ exact Gaussian rationals as pairs
def mul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


Z, ONE, IM = (Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1))
neg = lambda x: (-x[0], -x[1])


def mm(a, b):
    out = []
    for r in a:
        row = []
        for c in zip(*b):
            t = Z
            for x, y in zip(r, c):
                t = add(t, mul(x, y))
            row.append(t)
        out.append(row)
    return out


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != Z), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        a = rows[r][c]
        n = a[0] ** 2 + a[1] ** 2
        inv = (a[0] / n, -a[1] / n)
        rows[r] = [mul(inv, x) for x in rows[r]]
        for i in range(r + 1, len(rows)):
            if rows[i][c] != Z:
                f = neg(rows[i][c])
                rows[i] = [add(x, mul(f, y)) for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def gammas():
    s = [[[Z, ONE], [ONE, Z]], [[Z, neg(IM)], [IM, Z]], [[ONE, Z], [Z, neg(ONE)]]]
    out = []
    for k in range(3):
        out.append([[Z, Z] + [mul(neg(IM), x) for x in s[k][r]] for r in range(2)] + [[mul(IM, x) for x in s[k][r]] + [Z, Z] for r in range(2)])
    return out + [[[Z, Z, ONE, Z], [Z, Z, Z, ONE], [ONE, Z, Z, Z], [Z, ONE, Z, Z]]]


def test_improvement():
    """PR 963: M_{mu nu} = [g_mu, g_nu] C^-1 is antisymmetric in mu, nu, symmetric and block diagonal in the spinor indices"""
    g = gammas()
    tr = lambda a: [list(r) for r in zip(*a)]
    sc = lambda c, a: [[mul(c, x) for x in r] for r in a]
    prods = [mm(g[a], g[b]) for a in range(4) for b in range(a)]
    C = [p for p in prods if all(mm(p, g[m]) == sc(neg(ONE), mm(tr(g[m]), p)) for m in range(4))]
    ok(len(C) == 1, "one charge matrix")
    C = C[0]
    Ci = sc(neg(ONE), C)                                      # products of two different matrices have the square -1
    ok(mm(C, Ci) == [[ONE if i == j else Z for j in range(4)] for i in range(4)], "inverse")
    M = {}
    for m, n in itertools.product(range(4), repeat=2):
        A, B = mm(g[m], g[n]), mm(g[n], g[m])
        M[m, n] = mm([[add(x, neg(y)) for x, y in zip(r, s)] for r, s in zip(A, B)], Ci)
    for m, n in itertools.product(range(4), repeat=2):
        ok(M[m, n] == sc(neg(ONE), M[n, m]), "antisymmetric in the vectors")
        ok(M[m, n] == tr(M[m, n]), "symmetric in the spinors")
        ok(all(M[m, n][i][j] == Z for i in range(4) for j in range(4) if (i < 2) != (j < 2)), "one chirality in each block")
        ok((m == n) == all(x == Z for r in M[m, n] for x in r), "only m = n vanishes")
    for blk in ((0, 1), (2, 3)):                              # the three spatial terms at mu = 4 are independent in each chirality
        rows = [[M[3, j][a][b] for a in blk for b in blk] for j in range(3)]
        ok(rank(rows) == 3, "no direction of the wall charge is lost")
        eps = [[Ci[a][b] for b in blk] for a in blk]
        ok(eps[0][1] == neg(eps[1][0]) and eps[0][0] == Z and eps[0][1] != Z, "the other part is the antisymmetric tensor")


def test_surface():
    """PR 963: the vacuum norm of the surface with the filter of Norm charges (6), masses 0, 1/10, 1, 3; Gaussian in space"""
    def eta(E, b, M, a=0.02, n=60):
        g, x = 1.0, 0.0
        for j in range(1, n):                                 # product of sin(a_j E)/(a_j E), a_j = a/j^2
            y = a * E / j ** 2
            g *= math.sin(y) / y if y > 1e-9 else 1.0
        w = M * E - b * b
        x = math.cosh(math.sqrt(-w)) if w < 0 else math.cos(math.sqrt(w))
        return g * x / math.cosh(b)

    def norm2(R, p, m, filt):
        b = p * math.log(R)
        M = b * b * R ** p
        tot, n = 0.0, 4000                                    # k = kappa/R, logarithmic grid
        lo, hi = math.log(1e-9), math.log(12.0)
        for i in range(n):
            ka = math.exp(lo + (i + .5) * (hi - lo) / n)
            k = ka / R
            E = math.hypot(m, k)
            f = eta(E, b, M) if filt else math.exp(-E * E / 2)
            tot += (hi - lo) / n * k ** 3 * 4 * math.pi * k * k / (2 * E) * math.exp(-ka * ka) * f * f
        return R ** 6 * tot
    for p in (2, 3):
        for m in (0.0, 0.1, 1.0, 3.0):
            v = [norm2(R, p, m, True) * R ** (2 * p - 2) for R in (4.0, 8.0, 16.0, 32.0, 64.0)]
            ok(max(v) < 60.0, "the bound R^(2-2p) for the square")
            ok(norm2(64.0, p, m, True) < norm2(4.0, p, m, True), "decay")
    for m, e in ((0.0, 2), (1.0, 1)):                         # a fixed profile: growth like R^2 (mass zero) and R (mass one)
        r = norm2(64.0, 2, m, False) / norm2(32.0, 2, m, False)
        ok(abs(math.log2(r) - e) < 0.05, "without the filter the norm grows")
    for p in range(1, 9):                                     # exponents: high part 6-3-2+1-2p, low part 6-4p
        ok(6 - 3 - 2 + 1 - 2 * p == 2 - 2 * p, "high energies")
        ok((6 - 4 * p <= 2 - 2 * p) == (p >= 2), "low energies need p >= 2")
    for R, r0, tau in itertools.product((5, 9, 30), (1, 2, 4), (Fr(1, 2), 1)):
        if R > r0 + tau:                                      # shell |x| >= R, |t| <= tau, against |t'| + |x'| <= r0
            for i in range(9):
                x = Fr(i, 8) * r0
                ok(R - x > tau + (r0 - x), "the shell is spacelike")


def test_line():
    """PR 960: two invariant couplings for the current, counted for SO(4) by highest weights and for the 192 signed permutations"""
    cg = lambda a, b: [x for x in range(abs(a - b), a + b + 1, 2)]   # twice the spins
    prod = lambda A, B: [(i, j) for (a, b) in A for (c, d) in B for i in cg(a, c) for j in cg(b, d)]
    V, Sp, Sm, L2 = [(1, 1)], [(1, 0)], [(0, 1)], [(2, 0), (0, 2)]
    left, right = prod(V, Sp), prod(L2, Sm)
    ok(sum(left.count(x) * right.count(x) for x in set(left)) == 2, "two couplings for SO(4)")
    tot = n = 0
    for pm in itertools.permutations(range(4)):
        for s in itertools.product((1, -1), repeat=4):
            inv = sum(pm[i] > pm[j] for i in range(4) for j in range(i + 1, 4))
            if (-1) ** inv * math.prod(s) == 1:
                A = [[s[i] if pm[i] == j else 0 for j in range(4)] for i in range(4)]
                t = sum(A[i][i] for i in range(4))
                l2 = sum(A[i][i] * A[j][j] - A[i][j] * A[j][i] for i in range(4) for j in range(i + 1, 4))
                tot, n = tot + t * t * l2, n + 1
    ok((n, tot) == (192, 384), "the same number for the finite group")


def test_jets():
    """PR 964: on-shell jets l^(n+s) x lbar^n at real momenta span the solution modules, exact ranks"""
    rng = random.Random(1)

    def cpow(z, n):
        out = ONE
        for _ in range(n):
            out = mul(out, z)
        return out
    for spin in (1, 2):
        for n in range(4):
            dim = (n + spin + 1) * (n + 1)
            rows = []
            for _ in range(dim + 6):
                l = [(Fr(rng.randint(-5, 5)), Fr(rng.randint(-5, 5))) for _ in range(2)]
                c = [(x[0], -x[1]) for x in l]
                rows.append([mul(mul(cpow(l[0], i), cpow(l[1], n + spin - i)), mul(cpow(c[0], j), cpow(c[1], n - j)))
                             for i in range(n + spin + 1) for j in range(n + 1)])
            ok(rank(rows) == dim, "plane waves span the jets")
    # different orders are separated by the size of the momentum
    for n in range(1, 6):
        rows = [[(Fr(t) ** k, Fr(0)) for k in range(n)] for t in range(1, n + 1)]
        ok(rank(rows) == n, "orders of derivatives")
    # dimension of the jets of a free letter: all jets minus the equation and its derivatives
    binom = math.comb
    sym = lambda k: binom(k + 3, 3) if k >= 0 else 0
    for k in range(7):
        ok(2 * sym(k) - 2 * sym(k - 1) == (k + 2) * (k + 1), "Weyl letters")
        maxwell = 6 * sym(k) - 8 * sym(k - 1) + 2 * sym(k - 2)
        ok(maxwell == 2 * (k + 3) * (k + 1), "curvature letters")


def solve(A, y):
    """exact solution of x A = y for a square matrix A"""
    n = len(A)
    M = [[A[j][i] for j in range(n)] + [y[i]] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                M[i] = [x - M[i][c] * z for x, z in zip(M[i], M[c])]
    return [M[i][n] for i in range(n)]


def test_quotient():
    """PR 964 section 2: N = L^-1 span(w_i). The coefficients of n in the rows w_i are read from L n = w - L c"""
    rng, large, done = random.Random(2), 0, 0
    size = lambda v: max(abs(y) for y in v)
    while done < 200:
        dim, nu = rng.choice(((4, 2), (5, 2), (6, 3)))
        lam = [Fr(1, 10 ** rng.randint(0, 5)) for _ in range(dim)]     # the lift contracts lower fields by powers of the scale
        rows = [[Fr(rng.randint(-3, 3)) for _ in range(dim)] for _ in range(nu)]
        comp = [[Fr(rng.randint(-3, 3)) for _ in range(dim)] for _ in range(dim - nu)]
        null = [[x / l for x, l in zip(r, lam)] for r in rows]
        al = [Fr(rng.randint(-4, 4), 3) for _ in range(nu)]
        be = [Fr(rng.randint(-4, 4), 3) for _ in range(dim - nu)]
        n = [sum(x * r[i] for x, r in zip(al, null)) for i in range(dim)]
        c = [sum(x * r[i] for x, r in zip(be, comp)) for i in range(dim)]
        w = [l * (x + y) for l, x, y in zip(lam, n, c)]                # the effective vector at the cutoff
        x = solve(null + comp, [y / l for y, l in zip(w, lam)])        # split V = L^-1 w, which can be very large
        cols = next((q for q in itertools.combinations(range(dim), nu) if solve([[r[i] for i in q] for r in rows], [Fr(0)] * nu) is not None), None)
        if x is None or cols is None:
            continue
        done += 1
        ok(x[:nu] == al and x[nu:] == be, "the splitting is unique")
        rest = [y - l * z for y, l, z in zip(w, lam, [sum(q * r[i] for q, r in zip(x[nu:], comp)) for i in range(dim)])]
        ok(solve([[r[i] for i in cols] for r in rows], [rest[i] for i in cols]) == al, "the rows read off w - L c")
        large += size(n) > 100 * (1 + size(w) + size(c)) and size(al) <= 2
    ok(large >= 50, "n is often much larger than all of w, c and the coefficients")
    for A, eps in itertools.product((Fr(1), Fr(5), Fr(50)), (Fr(1, 10), Fr(1, 3))):   # |c| <= A + eps(1 + |c|)
        ok((A + eps) / (1 - eps) <= 2 * A + 1, "absorption")


if __name__ == "__main__":
    for t in (test_improvement, test_surface, test_line, test_jets, test_quotient):
        n0 = COUNT
        t()
        print(f"{t.__name__[5:]:<12} {COUNT - n0:>5}")
    print("PASS", COUNT)
