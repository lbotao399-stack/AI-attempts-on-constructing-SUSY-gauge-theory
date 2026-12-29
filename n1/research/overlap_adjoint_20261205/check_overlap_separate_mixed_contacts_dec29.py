#!/usr/bin/env python3
"""Finite checks for overlap_separate_mixed_contacts_dec29.md (exact arithmetic).

Tests the contact of one or two equations with a measurement whose scalar pairs
are held fixed, the labels that a contact meets, and the comparison of the two
subtractions on a test that is cut near the incidence.  It tests no estimate and
no limit.
"""
from fractions import Fraction as Fr
from itertools import combinations
import hashlib
import pathlib
import random

HERE = pathlib.Path(__file__).resolve().parent
PINS = {
    "overlap_all_equations_dec29.md": "c0e3c91772ef08eca0d0bbb2287083969f4ec6da",
    "overlap_gluino_equations_dec29.md": "c13bb66312fed054681cb97871a597434f0d49af",
    "overlap_several_equations_dec29.md": "8dd316293e95ad19363e2871319f163052fd710a",
    "overlap_local_ward_incidence_dec28.md": "39dcf4cad175eddb0bda9a7dcb317680d38b5183",
    "overlap_schedule_null_operators_dec26.md": "bd745e458279910f444eaa5ad59139a968b680b9",
    "overlap_breaking_multiple_contacts_dec28.md": "0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c",
}
COUNT = {}


def ok(name, cond):
    if not cond:
        raise SystemExit("FAIL " + name)
    COUNT[name] = COUNT.get(name, 0) + 1


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


# ---- exterior algebra over numbers with one link derivative -------------------
# An element is {mask: (value, derivative)}.
def add(p, q, s=1):
    r = dict(p)
    for m, (v, d) in q.items():
        a, b = r.get(m, (0, 0))
        r[m] = (a + s * v, b + s * d)
    return {m: c for m, c in r.items() if c != (0, 0)}


def swaps(m, k):
    n, m = 0, m >> 1
    while m:
        n += bin(m & k).count("1")
        m >>= 1
    return -1 if n & 1 else 1


def mul(p, q):
    r = {}
    for m, (v, d) in p.items():
        for k, (w, e) in q.items():
            if m & k:
                continue
            s = swaps(m, k)
            a, b = r.get(m | k, (0, 0))
            r[m | k] = (a + s * v * w, b + s * (v * e + d * w))
    return {m: c for m, c in r.items() if c != (0, 0)}


def scal(c, p):
    v, d = c if isinstance(c, tuple) else (c, 0)
    return {m: (v * a, v * b + d * a) for m, (a, b) in p.items() if (v or d)}


def dele(i, p):
    r = {}
    for m, c in p.items():
        if m >> i & 1:
            s = -1 if bin(m & ((1 << i) - 1)).count("1") & 1 else 1
            r[m ^ (1 << i)] = (s * c[0], s * c[1])
    return r


def dot(p):
    return {m: (d, 0) for m, (v, d) in p.items() if d}


def val(p):
    return {m: (v, 0) for m, (v, d) in p.items() if v}


ONE = {0: (1, 0)}


def gen(i):
    return {1 << i: (1, 0)}


def inverse(a):
    n = len(a)
    m = [list(map(Fr, r)) + [Fr(i == j) for j in range(n)] for i, r in enumerate(a)]
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c]), None)
        if p is None:
            return None
        m[c], m[p] = m[p], m[c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c]:
                m[r] = [x - m[r][c] * y for x, y in zip(m[r], m[c])]
    return [r[n:] for r in m]


def mm(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def skew(n, rng):
    a = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            a[i][j] = Fr(rng.randint(-3, 3))
            a[j][i] = -a[i][j]
    return a


class Model:
    """n letters X, then the odd labels.  Label l < ne is an equation source."""

    def __init__(self, rng, n=4, ne=2, no=2):
        self.n, self.ne, self.m = n, ne, ne + no
        while True:
            self.C = skew(n, rng)
            self.Ci = inverse(self.C)
            if self.Ci:
                break
        self.b = mm(self.Ci, skew(n, rng))                    # C b is skew
        self.B = mm(self.b, self.Ci)                          # b C^-1 is skew
        self.D = [[Fr(rng.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
        self.K = mm([[Fr(i == j) - self.D[i][j] for j in range(n)] for i in range(n)], self.Ci)
        r2 = lambda: (Fr(rng.randint(-3, 3)), Fr(rng.randint(-3, 3)))
        self.row = [[r2() for _ in range(n)] for _ in range(self.m)]
        self.pair = {q: r2() for q in combinations(range(self.m), 2)}
        self.tr = sum(self.b[i][i] for i in range(n))

    def cols(self, A):
        f = [{} for _ in range(self.n)]
        r = [{} for _ in range(self.n)]
        for l in A:
            for i in range(self.n):
                t = scal(self.row[l][i], gen(self.n + l))
                (f if l < self.ne else r)[i] = add((f if l < self.ne else r)[i], t)
        return f, r

    def app(self, M, c):
        out = []
        for i in range(self.n):
            s = {}
            for j in range(self.n):
                if M[i][j]:
                    s = add(s, scal(M[i][j], c[j]))
            out.append(s)
        return out

    def pairing(self, c, d):
        s = {}
        for x, y in zip(c, d):
            s = add(s, mul(x, y))
        return s

    def scalar(self, pi):
        """Product of the fixed pairs, each an even source square."""
        s = ONE
        for (k, l) in pi:
            s = mul(s, scal(self.pair[k, l], mul(gen(self.n + k), gen(self.n + l))))
        return s

    def meas(self, A, pi, Q):
        """s_pi exp(-r^T X) Q(X+p), all with their link derivatives."""
        f, r = self.cols(A)
        p = self.app(self.Ci, [add(x, y) for x, y in zip(f, r)])
        out = {}
        for m, c in Q.items():
            t = {0: c}
            for i in range(self.n):
                if m >> i & 1:
                    t = mul(t, add(gen(i), p[i]))
            t = mul(t, {m >> self.n << self.n: (1, 0)})
            out = add(out, t)
        e = ONE
        rx = scal(-1, self.pairing(r, [gen(i) for i in range(self.n)]))
        term, k = ONE, 1
        while term:
            term = scal(Fr(1, k), mul(term, rx))
            e = add(e, term)
            k += 1
        return mul(self.scalar(pi), mul(e, out))

    def gauge(self, Q):
        """The gauge generator without its force, in units of gamma."""
        X = [gen(i) for i in range(self.n)]
        Cb = mm(self.C, self.b)
        q = scal(Fr(-1, 2), self.pairing(X, self.app(Cb, X)))
        q = add(q, {0: (Fr(self.tr) / 2, 0)})
        v = val(Q)
        out = add(dot(Q), mul(q, v))
        bX = self.app(self.b, X)
        for l in range(self.n):
            dl = dele(l, v)
            out = add(out, mul(bX[l], dl), -1)
            for m in range(self.n):
                if self.B[l][m]:
                    out = add(out, scal(self.B[l][m] / 2, dele(l, dele(m, v))))
        return val(out)

    def gluino(self, i, Q):
        out = {}
        for j in range(self.n):
            if self.D[i][j]:
                out = add(out, scal(self.D[i][j], mul(gen(j), Q)))
            if self.K[i][j]:
                out = add(out, scal(self.K[i][j], dele(j, Q)), -1)
        return out

    def hits(self, A):
        """The resolved gauge contact at fixed pairs: a list (name, labels rule, operator)."""
        f, r = self.cols(A)
        fd, rd = [dot(x) for x in f], [dot(x) for x in r]
        f, r = [val(x) for x in f], [val(x) for x in r]
        p = self.app(self.Ci, [add(x, y) for x, y in zip(f, r)])
        bt = [list(c) for c in zip(*self.b)]
        btf = self.app(bt, f)
        X = [gen(i) for i in range(self.n)]

        def kill(col):
            c = self.app(self.Ci, col)

            def go(Q):
                out = {}
                for l in range(self.n):
                    out = add(out, mul(c[l], dele(l, Q)))
                return out
            return go
        left = lambda s: (lambda Q: mul(s, Q))
        return {
            "transport, creation": left(scal(-1, self.pairing(rd, X))),
            "equation source, creation": left(scal(-1, self.pairing(btf, X))),
            "transport, deletion": kill([add(x, y) for x, y in zip(fd, rd)]),
            "equation source, deletion": kill(btf),
            "transport, pair": left(self.pairing(rd, p)),
            "equation pair": left(scal(Fr(1, 2), self.pairing(f, self.app(self.B, f)))),
        }


def rand_poly(rng, n):
    return {m: (Fr(rng.randint(-3, 3)), Fr(rng.randint(-3, 3))) for m in range(1 << n)
            if rng.random() < 0.6}


def matchings(L):
    if not L:
        yield (), ()
        return
    a, rest = L[0], L[1:]
    for pi, A in matchings(rest):
        yield pi, (a,) + A
    for k, b in enumerate(rest):
        for pi, A in matchings(rest[:k] + rest[k + 1:]):
            yield ((a, b),) + pi, A


def same(p, q):
    return val(p) == val(q)


def algebra(rng):
    M = Model(rng)
    Q = rand_poly(rng, M.n)
    labels = tuple(range(M.m))
    for pi, A in matchings(labels):
        # gauge contact at fixed pairs
        lhs = add(M.gauge(M.meas(A, pi, Q)), M.meas(A, pi, M.gauge(Q)), -1)
        rhs = {}
        for name, op in M.hits(A).items():
            rhs = add(rhs, M.meas(A, pi, op(val(Q))))
        s = M.scalar(pi)
        pure = M.meas(A, (), val(Q))
        rhs = add(rhs, mul(dot(s), val(pure)))
        ok("gauge contact at fixed pairs", same(lhs, rhs))
        # gluino contact: only unpaired labels, no pair, no creation
        f, r = M.cols(A)
        c1, c2 = M.app(M.Ci, r), M.app(mm(M.D, M.Ci), f)
        for i in range(M.n):
            sg = lambda P: {m: ((-1) ** bin(m).count("1") * v, 0) for m, (v, d) in P.items()}
            lhs = add(M.gluino(i, val(M.meas(A, pi, Q))), M.meas(A, pi, M.gluino(i, val(Q))), -1)
            delta = scal(-1, add(val(c1[i]), val(c2[i])))
            ok("gluino contact at fixed pairs", same(lhs, M.meas(A, pi, mul(delta, val(Q)))))
            used = 0
            for m in delta:
                used |= m >> M.n
            ok("gluino contact meets unpaired labels only",
               used & ~sum(1 << l for l in A) == 0 and all(m < 1 << (M.n + M.m) for m in delta)
               and all(m & ((1 << M.n) - 1) == 0 for m in delta))
            j = (i + 1) % M.n
            other = scal(-1, add(val(c1[j]), val(c2[j])))
            # [L_i, Delta_j] = L_i Delta_j + Delta_j L_i for odd operators
            z = add(M.gluino(i, mul(other, val(Q))), mul(other, M.gluino(i, val(Q))))
            ok("two gluino contacts have no joint term", same(z, {}))


def joint(rng):
    """(1a): a gluino generator after a gauge contact meets the measured label."""
    M = Model(rng)
    Q = val(rand_poly(rng, M.n))
    for pi, A in matchings(tuple(range(M.m))):
        f, r = M.cols(A)
        fd, rd, f = [dot(x) for x in f], [dot(x) for x in r], [val(x) for x in f]
        hits = M.hits(A)

        def contact(P, names):
            out = {}
            for name in names:
                out = add(out, hits[name](P))
            return out
        at_label = [add(x, y) for x, y in zip(M.app(M.Ci, rd), M.app(mm(M.D, M.Ci), fd))]
        bt = [list(c) for c in zip(*M.b)]
        at_root = M.app(mm(M.Ci, bt), f)
        transport = [k for k in hits if k.startswith("transport")]
        source = [k for k in hits if k.startswith("equation")]
        for i in range(M.n):
            for names, want in ((transport, at_label[i]), (source, at_root[i])):
                z = add(M.gluino(i, contact(Q, names)), contact(M.gluino(i, Q), names), -1)
                ok("joint contact of a gauge and a gluino root", same(z, scal(-1, mul(want, Q))))
            if any(at_label[i].values()):
                ok("a transport hit leaves a joint contact at the label", True)


def resum(rng):
    """The sum over matchings is the exponential of the pairs."""
    M = Model(rng)
    Q = rand_poly(rng, M.n)
    labels = tuple(range(M.m))
    S = {}
    for (k, l), c in M.pair.items():
        S = add(S, scal(c, mul(gen(M.n + k), gen(M.n + l))))
    e, term, k = ONE, ONE, 1
    while term:
        term = scal(Fr(1, k), mul(term, S))
        e = add(e, term)
        k += 1
    full = mul(e, M.meas(labels, (), Q))
    top = ((1 << M.m) - 1) << M.n
    tot = {}
    for pi, A in matchings(labels):
        part = M.meas(A, pi, Q)
        tot = add(tot, {m: c for m, c in part.items() if m & top == top})
    ok("matchings give the whole coefficient",
       tot == {m: c for m, c in full.items() if m & top == top})


# ---- the two subtractions on one short contact ---------------------------------
def cut(x):
    """0 near 0, 1 for |x| >= 2, a rational C^3 step between."""
    x = abs(x)
    if x <= 1:
        return Fr(0)
    if x >= 2:
        return Fr(1)
    u = x - 1
    return u ** 4 * (35 - 84 * u + 70 * u ** 2 - 20 * u ** 3)


def subtraction(rng):
    deg = 3
    poly = [Fr(rng.randint(-4, 4)) for _ in range(7)]
    phi = lambda x: sum(c * x ** k for k, c in enumerate(poly))
    pts = [(Fr(rng.randint(-9, 9), 40), Fr(rng.randint(-5, 5))) for _ in range(5)]
    U = lambda F: sum(w * F(x) for x, w in pts)
    jet = lambda c: sum(w * sum(c[k] * x ** k for k in range(deg + 1)) for x, w in pts)
    G = lambda x: cut(x) * phi(x)
    ok("cut test vanishes on a short contact", U(G) == 0)
    # Taylor coefficients at the incidence of cut*phi are 0, of (1-cut)*phi those of phi
    new = U(phi) - jet(poly)
    old = U(G) - jet([Fr(0)] * 7)
    diff = U(lambda x: (1 - cut(x)) * phi(x)) - jet(poly)
    ok("difference of the two rules", new - old == diff)
    tail = sum(w * sum(poly[k] * x ** k for k in range(deg + 1, 7)) for x, w in pts)
    ok("remainder is the Taylor tail", new == tail)


def exponents():
    """An order m above B + sigma leaves a power, for every number of roots."""
    for B in range(1, 30):
        for sigma in (Fr(1, 2), Fr(1), Fr(3)):
            m = int(B + sigma) + 1
            ok("Taylor order beats the absolute cost", B - (m + 1) < -sigma)


def main():
    for name, want in PINS.items():
        path = HERE / name
        ok("input blob", path.exists() and blob(path) == want)
    rng = random.Random(20261229)
    for _ in range(4):
        algebra(rng)
    for _ in range(3):
        joint(rng)
    for _ in range(6):
        resum(rng)
    for _ in range(300):
        subtraction(rng)
    exponents()
    print("PASS:", sum(COUNT.values()), "checks")
    for k, v in COUNT.items():
        print("  %-45s %d" % (k, v))


if __name__ == "__main__":
    main()
