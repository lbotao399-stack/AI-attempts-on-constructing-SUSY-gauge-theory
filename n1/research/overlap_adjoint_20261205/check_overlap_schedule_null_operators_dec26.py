"""Finite checks for overlap_schedule_null_operators_dec26.md. Exact arithmetic; tests algebra and exponents, no estimate."""
import itertools
import math
import random
import time
from fractions import Fraction as Fr

COUNT = 0


def ok(c, what):
    global COUNT
    COUNT += 1
    if not c:
        raise SystemExit("FAIL " + what)


def add(d, k, v):
    v = d.get(k, 0) + v
    if v:
        d[k] = v
    else:
        d.pop(k, None)


# ------------------------------------------------ jets of one function on the line: monomial = sorted tuple of factors
def mul(p, q):
    r = {}
    for (a, x), (b, y) in itertools.product(p.items(), q.items()):
        add(r, tuple(sorted(a + b)), x * y)
    return r


def dx(p, n=1):
    """total derivative; a factor is (name, number of derivatives)"""
    for _ in range(n):
        r = {}
        for m, c in p.items():
            for i, (s, k) in enumerate(m):
                add(r, tuple(sorted(m[:i] + ((s, k + 1),) + m[i + 1:])), c)
        p = r
    return p


def lin(*ps):
    r = {}
    for c, p in ps:
        for m, x in p.items():
            add(r, m, c * x)
    return r


def diff(p, fac):
    r = {}
    for m, c in p.items():
        for i in range(len(m)):
            if m[i] == fac:
                add(r, m[:i] + m[i + 1:], c)
    return r


def labels(top):
    """monomials in phi and its derivatives, phi and d of weight one, with weight at most top, not constant"""
    out = []
    for n in range(1, top + 1):
        for ks in itertools.combinations_with_replacement(range(top), n):
            if n + sum(ks) <= top:
                out.append(tuple(("phi", k) for k in ks))
    return out


def field_of_variation(P, f, src, parts=False):
    """X_{P,f}: the change phi -> phi + f P moved to the sources; X[j] is a polynomial in the jets of f and of the sources.
    With parts=True the derivatives of f are moved to the source and to the field. This is another choice of X_{P,f}."""
    X = {}
    for o in src:
        eta = {(("eta", o, 0),): 1}
        for k in {k for _, k in o}:
            dO = diff({o: 1}, ("phi", k))
            for a in range(k + 1):
                res = mul(dO, dx(P, k - a))
                for b in range(a + 1) if parts else (0,):
                    # eta (d^a f) O = (-1)^a f sum_b binom(a, b) (d^b eta) (d^(a-b) O) up to a total derivative
                    fac = (-1) ** a * math.comb(a, b) if parts else 1
                    prof = mul(dxs(eta, b), {(f + (0,),): 1}) if parts else mul(eta, dxs({(f + (0,),): 1}, a))
                    for j, c in (dx(res, a - b) if parts else res).items():
                        X[j] = lin((1, X.get(j, {})), (fac * c * math.comb(k, a), prof))
    return {j: p for j, p in X.items() if p}


def dxs(p, n=1):
    """total derivative for monomials whose factors end with the number of derivatives"""
    for _ in range(n):
        r = {}
        for m, c in p.items():
            for i, s in enumerate(m):
                add(r, tuple(sorted(m[:i] + (s[:-1] + (s[-1] + 1,),) + m[i + 1:])), c)
        p = r
    return p


def along(X, Y):
    """derivative of the vector field Y in the direction X, acting on the sources only"""
    R = {}
    for j, p in Y.items():
        r = {}
        for m, c in p.items():
            for i, s in enumerate(m):
                if s[0] == "eta" and s[1] in X:
                    r = lin((1, r), (c, mul({m[:i] + m[i + 1:]: 1}, dxs(X[s[1]], s[2]))))
        if r:
            R[j] = r
    return R


def vsum(*xs):
    R = {}
    for c, X in xs:
        for j, p in X.items():
            R[j] = lin((1, R.get(j, {})), (c, p))
    return {j: p for j, p in R.items() if p}


def weight(m, prof):
    return sum(s[-1] + (prof[s[0]] if s[0] != "eta" else 4 - sum(1 + k for _, k in s[1])) for s in m)


def keep(X, src):
    Y = {j: {m: c for m, c in p.items() if all(s[0] != "eta" or s[1] in src for s in m)} for j, p in X.items()}
    return {j: p for j, p in Y.items() if p}


def euler(X, o):
    """variation in the source of O_o of the integral of sum X^j O_j, as a polynomial in the jets of phi, f, g"""
    r = {}
    for j, p in X.items():
        for m, c in p.items():
            i = next(i for i, s in enumerate(m) if s[0] == "eta")
            if m[i][1] == o:
                r = lin((1, r), ((-1) ** m[i][2] * c, dxs({tuple(sorted(m[:i] + m[i + 1:] + tuple(("phi", k) for _, k in j))): 1}, m[i][2])))
    return r


SEEN = {(0, True): 0, (0, False): 0, (1, True): 0, (1, False): 0, "nonzero": 0}


def test_variations():
    """(9), (11), (22) and the weights in a classical model: null fields are P times the variation of an action"""
    rng = random.Random(1)
    jets = labels(3)
    for top, n in ((3, 14), (4, 4)):
        for _ in range(n):
            wp, wq = rng.randint(1, 2), rng.randint(1, 2)
            pick = lambda w: {m: rng.randint(1, 5) for m in rng.sample([x for x in jets if sum(1 + k for _, k in x) == w], 1)}
            P, Q = pick(wp), pick(wq)
            src = rng.sample(labels(top), 3) + [(("phi", 1), ("phi", 1))]
            f, g = ("f",), ("g",)
            XP = field_of_variation(P, f, src)
            # enough sources for a second step
            wide = sorted({j for o in (True, False) for V, v in ((P, f), (Q, g)) for j in field_of_variation(V, v, src, o)} | set(src))
            XP, XQ = field_of_variation(P, f, wide), field_of_variation(Q, g, wide)
            left = vsum((1, along(XP, XQ)), (-1, along(XQ, XP)))
            YP, YQ = field_of_variation(P, f, wide, True), field_of_variation(Q, g, wide, True)
            left2 = vsum((1, along(YP, YQ)), (-1, along(YQ, YP)))
            # sources compose in the opposite order: [X_P, X_Q] is the variation (delta_Q (f P) - delta_P (g Q))
            right = {}
            for (A, a, B, b, sg) in ((P, f, Q, g, 1), (Q, g, P, f, -1)):
                for k in {k for m in A for _, k in m}:
                    dA = diff(A, ("phi", k))
                    for i in range(k + 1):
                        R = mul(dA, dx(B, k - i))
                        # the profile is a times the i-th derivative of b: put it in as a composite profile h
                        Y = field_of_variation(R, ("h",), wide)
                        prof = mul({(a + (0,),): 1}, dxs({(b + (0,),): 1}, i))
                        Y = {j: subst(p, prof) for j, p in Y.items()}
                        right = vsum((1, right), (sg * math.comb(k, i), Y))
            # only the sources in src: their second variations are complete in wide
            ok(keep(left, src) == keep(right, src), "(9) for variations")
            # the other choice of X differs by the null fields (S) of FE (1), d v on f plus v on d f. So its commutator is
            # equal to the right side modulo total derivatives. This is compared by the variation in each source.
            for A, B, n in ((XP, YP, 0), (XQ, YQ, 0), (right, left2, 1)):
                A, B = keep(A, src), keep(B, src)
                SEEN[n, A == B] += 1
                for o in src:
                    x, y = euler(A, o), euler(B, o)
                    ok(x == y, "null fields (S)")
                    SEEN["nonzero"] += bool(x)
            # weights: P of weight wp has the null field P dS/dphi of top weight wp + 3 for an action of weight 4
            pr = {"f": 4 - (wp + 3), "g": 4 - (wq + 3)}
            for X in (XP, XQ, left, YP, YQ, left2):
                for j, p in X.items():
                    ok(all(weight(m, pr) <= 4 - sum(1 + k for _, k in j) for m in p), "weights")
    # null fields are needed on the right of (9), and the comparison is not empty
    ok(SEEN[0, False] > 5 and SEEN[1, False] > 5 and SEEN["nonzero"] > 50, "not trivial")


def subst(p, prof):
    r = {}
    for m, c in p.items():
        q = {(): c}
        for s in m:
            q = mul(q, dxs(prof, s[-1]) if s[0] == "h" else {(s,): 1})
        r = lin((1, r), (1, q))
    return r


# ------------------------------------------------ Gaussian chain with five sites: cluster 0,1,2 and outer sites -1,3
def inverse(A):
    n = len(A)
    M = [list(map(Fr, r)) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i])
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for r in range(n):
            if r != i and M[r][i]:
                M[r] = [x - M[r][i] * y for x, y in zip(M[r], M[i])]
    return [r[n:] for r in M]


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                q = rows[i][c] / rows[r][c]
                rows[i] = [x - q * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


K = [[Fr(3), Fr(-1), 0, 0, 0], [Fr(-1), Fr(5, 2), Fr(-1), 0, 0], [0, Fr(-1), Fr(3), Fr(-1), 0], [0, 0, Fr(-1), Fr(2), Fr(-1)], [0, 0, 0, Fr(-1), Fr(4)]]
C = inverse(K)
MOM = {}


def moment(e):
    """Gaussian moment of the monomial with exponents e by Wick's rule"""
    if sum(e) == 0:
        return Fr(1)
    if sum(e) % 2:
        return Fr(0)
    if e not in MOM:
        i = next(k for k in range(5) if e[k])
        d = list(e)
        d[i] -= 1
        s = Fr(0)
        for j in range(5):
            if d[j]:
                g = list(d)
                g[j] -= 1
                s += d[j] * C[i][j] * moment(tuple(g))
        MOM[e] = s
    return MOM[e]


def pm(p, q):
    r = {}
    for (a, x), (b, y) in itertools.product(p.items(), q.items()):
        add(r, tuple(i + j for i, j in zip(a, b)), x * y)
    return r


def pd(p, i):
    r = {}
    for e, c in p.items():
        if e[i]:
            add(r, e[:i] + (e[i] - 1,) + e[i + 1:], c * e[i])
    return r


def ev(p):
    return sum((c * moment(e) for e, c in p.items()), Fr(0))


def mons(vars_, n):
    return [e for e in itertools.product(range(n + 1), repeat=5) if sum(e) <= n and all(e[i] == 0 or i in vars_ for i in range(5))]


FORCE = {tuple(int(j == i) for j in range(5)): K[2][i] for i in range(5) if K[2][i]}


def row(P):
    """the null field P (K phi)_1 - d_1 P of the middle site (index 2)"""
    return lin((1, pm(P, FORCE)), (-1, pd(P, 2)))


WRONG = []


def test_chain():
    """null fields are exactly the rows; (4), (5), (9) with all coincidences, by exact moments"""
    rng = random.Random(2)
    outer = mons((0, 4), 4)
    for n in (1, 2, 3):
        cl = mons((1, 2, 3), n)
        # null beside the outer sites up to a number: the connected values vanish
        M = [[moment(tuple(a + b for a, b in zip(e, w))) - moment(e) * moment(w) for w in outer if 0 < sum(w) <= n] for e in cl]
        rows = [row({e: Fr(1)}) for e in mons((1, 2, 3), n - 1)]
        dim_null = len(cl) - rank(M)
        ok(dim_null == len(rows) + 1 and rank([[p.get(e, Fr(0)) for e in cl] for p in rows]) == len(rows), "null fields are the rows and the constant")
    rp = lambda n: {e: Fr(rng.randint(-3, 3)) for e in rng.sample(mons((1, 2, 3), n), 3)}
    clean = lambda p: {e: c for e, c in p.items() if c}
    for _ in range(40):
        P, Q = clean(rp(2)), clean(rp(2))
        s1, s2 = clean(rp(2)), clean(rp(2))
        W = clean({e: Fr(rng.randint(-3, 3)) for e in rng.sample(outer, 2)})
        X = lambda A, s: pm(A, pd(s, 2))
        # (4) in degree 0, 1, 2 of the sources
        ok(ev(pm(row(P), W)) == 0, "(4) degree 0")
        ok(ev(pm(pm(row(P), s1), W)) == ev(pm(X(P, s1), W)), "(4) degree 1")
        ok(ev(pm(pm(row(P), pm(s1, s2)), W)) == ev(pm(lin((1, pm(X(P, s1), s2)), (1, pm(s1, X(P, s2)))), W)), "(4) degree 2")
        # two null factors in both orders, Corollary 1 (c)
        a = ev(pm(pm(row(P), pm(row(Q), s1)), W))
        ok(a == ev(pm(lin((1, pm(X(P, row(Q)), s1)), (1, X(Q, X(P, s1)))), W)), "P first")
        ok(a == ev(pm(lin((1, pm(X(Q, row(P)), s1)), (1, X(P, X(Q, s1)))), W)), "Q first")
        # (9) for D_P = row(P) - P d: the bracket is again a row, with P dQ - Q dP
        B = lin((1, pm(P, pd(Q, 2))), (-1, pm(Q, pd(P, 2))))
        # [D_P, D_Q](s) = d(D_Q) along D_P(s) - d(D_P) along D_Q(s)
        DP, DQ = lin((1, row(P)), (-1, X(P, s1))), lin((1, row(Q)), (-1, X(Q, s1)))
        ok(clean(lin((-1, X(Q, DP)), (1, X(P, DQ)))) == clean(lin((1, row(B)), (-1, X(B, s1)))), "(9), (11)")
        # a contact with a wrong factor violates (4)
        WRONG.append(ev(pm(pm(row(P), s1), W)) != 2 * ev(pm(X(P, s1), W)))

    ok(sum(WRONG) > 20, "control")


# ------------------------------------------------ odd sources
class Super:
    """polynomials in graded commuting generators; a monomial is (sorted even part, sorted odd part)"""

    @staticmethod
    def mul(p, q):
        r = {}
        for ((e, o), x), ((f, u), y) in itertools.product(p.items(), q.items()):
            if set(o) & set(u):
                continue
            z, s = list(o + u), 1
            for i in range(len(z)):
                for j in range(len(z) - 1 - i):
                    if z[j] > z[j + 1]:
                        z[j], z[j + 1], s = z[j + 1], z[j], -s
            add(r, (tuple(sorted(e + f)), tuple(z)), s * x * y)
        return r

    @staticmethod
    def gen(name, odd):
        return {((), (name,)): 1} if odd else {((name,), ()): 1}

    @staticmethod
    def derive(p, image):
        """odd derivation from the left with the given images of generators"""
        r = {}
        for (e, o), c in p.items():
            for i, g in enumerate(e):
                if g in image:
                    r = lin((1, r), (c, Super.mul(image[g], {(e[:i] + e[i + 1:], o): 1})))
            for i, g in enumerate(o):
                if g in image:
                    left = {(e, o[:i]): 1}
                    r = lin((1, r), (c * (-1) ** i, Super.mul(Super.mul(left, image[g]), {((), o[i + 1:]): 1})))
        return r


def test_signs():
    """(29): operators on graded sources anticommute to minus the anticommutator of the fluxes"""
    rng = random.Random(3)
    par = [0, 0, 1, 1]
    O = [Super.gen(("O", i), par[i]) for i in range(4)]
    E = [Super.gen(("e", i), par[i]) for i in range(4)]
    F = {}
    for i in range(4):
        F = lin((1, F), (1, Super.mul(E[i], O[i])))
    Z = lin((1, {((), ()): 1}), (1, F), (Fr(1, 2), Super.mul(F, F)))
    for _ in range(12):
        q = [[[rng.randint(-3, 3) if par[i] != par[j] else 0 for j in range(4)] for i in range(4)] for _ in range(2)]
        on_fields, on_sources = [], []
        for m in q:
            on_fields.append({("O", i): lin(*[(m[i][j], O[j]) for j in range(4)]) for i in range(4)})
            # flux of eta^i O_i: the odd charge passes eta^i; collect the coefficient of O_j on the right
            on_sources.append({("e", j): lin(*[((-1) ** par[i] * m[i][j], E[i]) for i in range(4)]) for j in range(4)})
        first = [Super.derive(F, on_fields[a]) for a in (0, 1)]
        for a in (0, 1):
            ok(first[a] == Super.derive(F, on_sources[a]) and first[a], "one flux")
        d = Super.derive
        # through second order in the sources
        cut = lambda p: {k: c for k, c in p.items() if sum(1 for g in k[0] + k[1] if g[0] == "e") <= 2}
        flux = cut(lin((1, d(d(Z, on_fields[1]), on_fields[0])), (1, d(d(Z, on_fields[0]), on_fields[1]))))
        srcs = cut(lin((1, d(d(Z, on_sources[1]), on_sources[0])), (1, d(d(Z, on_sources[0]), on_sources[1]))))
        ok(srcs == {k: -c for k, c in flux.items()} and srcs, "(29) sign")


# ------------------------------------------------ one variable, fields O_j = x^j - c_j, weight exp(-x^2/2), exact numbers
# This model is taken over from the program of the second reader. Series in the sources: {sorted tuple of labels: coefficient}.
def smul(p, q, deg):
    r = {}
    for (a, x), (b, y) in itertools.product(p.items(), q.items()):
        if len(a) + len(b) <= deg:
            add(r, tuple(sorted(a + b)), x * y)
    return r


def sdiff(p, j):
    r = {}
    for m, c in p.items():
        if j in m:
            i = m.index(j)
            add(r, m[:i] + m[i + 1:], c * m.count(j))
    return r


def salong(X, p):
    r = {}
    for j, q in X.items():
        r = lin((1, r), (1, smul(q, sdiff(p, j), 9)))
    return r


class Line:
    def __init__(self, rng, top):
        self.c = [Fr(0)] + [Fr(rng.randint(-3, 3)) for _ in range(40)]
        self.top = top

    def field(self, p):
        """polynomial in x as (combination of the O_j, number)"""
        return {j: x for j, x in p.items() if j and x}, p.get(0, Fr(0)) + sum((x * self.c[j] for j, x in p.items() if j), Fr(0))

    def Z(self, labels, deg):
        gauss = lambda n: Fr(0) if n % 2 else Fr(math.prod(range(1, n, 2)))
        Z = {}
        for k in range(deg + 1):
            for ms in itertools.combinations_with_replacement(range(1, labels + 1), k):
                v = Fr(0)
                for S in itertools.product((0, 1), repeat=k):
                    v += math.prod([-self.c[j] for s, j in zip(S, ms) if not s], start=Fr(1)) * gauss(sum(j for s, j in zip(S, ms) if s))
                add(Z, ms, v / math.prod(math.factorial(ms.count(j)) for j in set(ms)))
        return Z

    def D(self, P):
        """null field P x - P' with nu: (xi, X, b) of (4)"""
        row = lin((1, {n + 1: x for n, x in P.items()}), (-1, {n - 1: n * x for n, x in P.items() if n}))
        xi, n0 = self.field(row)
        X, b = {}, {(): -n0} if n0 else {}
        for l in range(1, self.top + 1):
            v, num = self.field({n + l - 1: l * x for n, x in P.items()})
            for j, y in v.items():
                X[j] = lin((1, X.get(j, {})), (1, {(l,): y}))
            if num:
                b = lin((1, b), (1, {(l,): num}))
        return xi, X, b


def test_numbers():
    rng = random.Random(6)
    small = lambda s, k: {m: x for m, x in s.items() if all(i <= k for i in m)}
    vec = lambda xi, X: {j: lin((1, {(): xi[j]} if xi.get(j) else {}), (-1, X.get(j, {}))) for j in set(xi) | set(X)}
    poly = lambda: {k: Fr(rng.randint(-3, 3)) for k in range(3)}
    M = Line(rng, 3)
    Z = M.Z(9, 4)
    hit = [0, 0, 0]
    for _ in range(40):
        # (4) through the second degree in the first three sources
        M.top = 3
        xi, X, b = M.D(poly())
        Y = vec(xi, X)
        R = lin((-1, smul(b, Z, 2)), *[(1, smul(q, sdiff(Z, j), 2)) for j, q in Y.items()])
        ok(not small(R, 3), "(4) with numbers")
        # (9)-(11), with the bracket P Q' - Q P'
        M.top = 12
        P, Q = poly(), poly()
        B = {}
        for (a, x), (c, y) in itertools.product(P.items(), Q.items()):
            add(B, a + c - 1, x * y * (c - a))
        (xi, X, b), (xi2, X2, b2), (xi3, X3, b3) = M.D(P), M.D(Q), M.D(B)
        U, V, T = vec(xi, X), vec(xi2, X2), vec(xi3, X3)
        for j in range(1, 12):
            left = lin((1, salong(U, V.get(j, {}))), (-1, salong(V, U.get(j, {}))))
            ok(small(left, 6) == small(T.get(j, {}), 6), "(9)")
            l11 = sum((x * X.get(j, {}).get((i,), 0) for i, x in xi2.items()), Fr(0)) - sum((x * X2.get(j, {}).get((i,), 0) for i, x in xi.items()), Fr(0))
            ok(l11 == xi3.get(j, 0), "(11)")
        left = small(lin((1, salong(U, b2)), (-1, salong(V, b))), 6)
        ok(left == small(b3, 6), "(10)")
        hit[0] += bool(left)
        hit[1] += any(left)  # also numbers of degree at least one
    for _ in range(12):
        # (12): Z' = exp(r) Z(eta + Y), r of degree one and two, Y of degree two
        pairs = list(itertools.combinations_with_replacement(range(1, 6), 2))
        Yv = {j: {m: Fr(rng.choice((-2, -1, 1, 2))) for m in pairs if rng.random() < 0.5} for j in range(1, 5)}
        rr = {m: Fr(rng.choice((-2, -1, 1, 2))) for m in pairs + [(j,) for j in range(1, 6)] if rng.random() < 0.7}

        def subst(G, deg):
            R = {}
            for m, x in G.items():
                t = {(): x}
                for i in m:
                    t = smul(t, lin((1, {(i,): Fr(1)}), (1, Yv.get(i, {}))), deg)
                R = lin((1, R), (1, t))
            return R

        e = t = {(): Fr(1)}
        for k in (1, 2, 3):
            t = {m: x / k for m, x in smul(t, rr, 3).items()}
            e = lin((1, e), (1, t))
        Zp = smul(e, subst({m: x for m, x in Z.items() if len(m) <= 3}, 3), 3)
        M.top = 9
        xi, X, b = M.D(poly())
        base = {j: subst(q, 2) for j, q in vec(xi, X).items()}
        Xp = dict(base)
        for _i in range(3):
            Xp = {j: lin((1, base.get(j, {})), *[(-1, smul(q, sdiff(Yv.get(j, {}), i), 2)) for i, q in Xp.items()]) for j in set(base) | set(Yv)}
        num = lin((1, subst(b, 2)), *[(1, smul(q, sdiff(rr, i), 2)) for i, q in Xp.items()])
        R = lin((-1, smul(num, Zp, 2)), *[(1, smul(small(q, 3), sdiff(Zp, j), 2)) for j, q in Xp.items() if small(q, 3)])
        ok(not small(R, 3), "(12) annihilates the new products")
        ok({j: q[()] for j, q in Xp.items() if () in q} == xi, "(12) has the form (7)")
        ok(num.get((), 0) == sum((x * Zp.get((j,), 0) for j, x in xi.items()), Fr(0)), "new mean value")
        hit[2] += bool(num)
    ok(hit[0] > 20 and hit[1] > 20 and hit[2] > 8, "numbers are not zero")


# ------------------------------------------------ exponents and normal forms
def test_exponents():
    half = Fr(1, 2)
    for w0 in (Fr(3), Fr(7, 2)):
        for k in range(-20, 21):
            u = w0 + k
            # sizes at N in powers of M_{0,N}, with M_{0,N} = M_{0,s} M_{s,N}. One step down costs L^4 for the children and
            # L^(-first dimension that is left): u + 1 after the readings through u are removed, w0 at least.
            left = min(w0 + j for j in range(60) if w0 + j > u)
            growth = u - 4 + 4 - left
            ok(growth <= -1 and growth <= -Fr(1, 20) - half, "(16): exponent of M_{s,N}")
            # the scalars of one even insertion, summed over M_{0,s}^4 blocks at each level, vanish for u < 0
            if w0 == 3 and u < 0:
                ok(max(4 + (u - 4), u) + Fr(1, 100) < 0, "scalars for u < 0")
    # section 5: contacts of the supercurrent and of the stress tensor with n gluino bilinears
    table = {}
    for name, w in (("J", Fr(9, 2)), ("T", Fr(5))):
        for n in range(1, 9):
            top = w - n
            w0 = Fr(7, 2) if (2 * top) % 2 else Fr(3)
            fields = [(w0 + k, der) for k in range(6) for der in range(6) if w0 + k + der <= top]
            num = None if (2 * top) % 2 or top < 0 else int(top)
            table[name, n] = (fields, num)
            if n > w:
                ok(not fields and num is None, "(26)")
    ok(table["J", 1] == ([(Fr(7, 2), 0)], None) and all(table["J", n] == ([], None) for n in range(2, 9)), "supercurrent")
    ok(table["T", 2] == ([(Fr(3), 0)], 3) and table["T", 3] == ([], 2) and table["T", 6] == ([], None), "stress tensor")


def test_normal_form():
    """(24): each monomial is a sum of terms d^c (a eta_1 d^b eta_2); a is a function of x too"""
    for b1, b2 in itertools.product(range(5), range(4)):
        mon = tuple(sorted((("a", 0), ("e1", b1), ("e2", b2))))
        rest, form = {mon: Fr(1)}, {}
        while rest:
            m = max(rest, key=lambda m: dict(m)["e1"])
            c, d = rest[m], dict(m)
            g = d["e1"]
            key = (g, d["a"], d["e2"])
            add(form, key, c)
            rest = lin((1, rest), (-c, dx({tuple(sorted((("a", d["a"]), ("e1", 0), ("e2", d["e2"])))): Fr(1)}, g)))
            ok(m not in rest, "descent")
        back = {}
        for (g, i, b), c in form.items():
            back = lin((1, back), (c, dx({tuple(sorted((("a", i), ("e1", 0), ("e2", b)))): Fr(1)}, g)))
        ok(back == {mon: 1}, "(24)")
        # closed formulas that do not use dx: the total derivative by the multinomial Leibniz rule, and
        # a (d^b1 eta_1)(d^b2 eta_2) = sum_g binom(b1, g) (-1)^(b1-g) d^g (eta_1 d^(b1-g)(a d^b2 eta_2))
        for (g, i, b) in form:
            want = {}
            for p, q in itertools.product(range(g + 1), repeat=2):
                if p + q <= g:
                    n = math.factorial(g) // (math.factorial(p) * math.factorial(q) * math.factorial(g - p - q))
                    add(want, tuple(sorted((("a", i + p), ("e1", q), ("e2", b + g - p - q)))), n)
            ok(dx({tuple(sorted((("a", i), ("e1", 0), ("e2", b)))): 1}, g) == want, "Leibniz")
        want = {}
        for g in range(b1 + 1):
            for i in range(b1 - g + 1):
                add(want, (g, i, b2 + b1 - g - i), (-1) ** (b1 - g) * math.comb(b1, g) * math.comb(b1 - g, i))
        ok(form == want, "(24): closed formula")
        # weights: derivatives are only moved
        ok(all(g + i + b == b1 + b2 for g, i, b in form), "derivatives")


if __name__ == "__main__":
    for name, fn in sorted((k, v) for k, v in globals().items() if k.startswith("test_")):
        t, n = time.time(), COUNT
        fn()
        print(f"{name[5:]:13s}{COUNT - n:7d} comparisons {time.time() - t:6.1f} s")
    print("PASS", COUNT)
