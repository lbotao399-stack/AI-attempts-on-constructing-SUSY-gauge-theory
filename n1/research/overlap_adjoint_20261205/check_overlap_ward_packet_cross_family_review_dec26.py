"""Finite checks for overlap_ward_packet_cross_family_review_dec26.md. Exact arithmetic, written from the statements of the
notes and not from their checkers. They test signs, orders of derivatives, characters and exponents, and no estimate."""
import itertools
import random
import time
from fractions import Fraction as Fr
from functools import lru_cache

COUNT = 0
HALF = Fr(1, 2)


def ok(c, what):
    global COUNT
    COUNT += 1
    if not c:
        raise SystemExit("FAIL " + what)


def clean(d):
    return {k: v for k, v in d.items() if v}


def plus(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s * v
    return clean(r)


# ---------------------------------------------------------------- Rows (4), (5): second derivative of an even exponential
class Algebra:
    """graded algebra on generators of square zero, with a list of parities; an element is {bit mask: number}"""

    def __init__(self, par):
        self.par, self.n = par, len(par)

    def mul(self, a, b):
        r = {}
        for m, x in a.items():
            for k, y in b.items():
                if m & k:
                    continue
                s = 1
                for i in range(self.n):
                    if k >> i & 1 and self.par[i] and sum(1 for j in range(i + 1, self.n) if m >> j & 1 and self.par[j]) & 1:
                        s = -s
                r[m | k] = r.get(m | k, 0) + s * x * y
        return clean(r)

    def left(self, i, a):
        r = {}
        for m, x in a.items():
            if m >> i & 1:
                r[m ^ (1 << i)] = x * (-1) ** sum(1 for j in range(i) if m >> j & 1 and self.par[j])
        return r


def shuffle_sign(perm, odd):
    s = 1
    for a, b in itertools.combinations(range(len(perm)), 2):
        if perm[a] > perm[b] and odd(perm[a]) and odd(perm[b]):
            s = -s
    return s


def rows_trial(rng, signs=True, both=True):
    ns, nx = 3, 5
    sp = [rng.randint(0, 1) for _ in range(ns)]
    A = Algebra(sp + [1] * nx)
    par = lambda I: sum(sp[i] for i in I) & 1
    sets = [I for r in range(1, ns + 1) for I in itertools.combinations(range(ns), r)]
    part, S = {}, {}
    for I in sets:
        f = {}
        for _ in range(4):
            f[rng.choice([t for t in range(1, 1 << nx) if bin(t).count("1") % 2 == par(I)]) << ns] = Fr(rng.randint(-3, 3))
        part[I] = clean(f)
        S = plus(S, A.mul({sum(1 << i for i in I): Fr(1)}, part[I]))
    E = T = {0: Fr(1)}
    for k in range(1, ns + 1):
        T = {m: x / k for m, x in A.mul(T, S).items()}
        E = plus(E, T)
    p = rng.randint(0, 1)
    P = {1 << (ns + rng.randrange(nx)): Fr(1)} if p else {0: Fr(1)}
    B = [[0] * nx for _ in range(nx)]
    for i in range(nx):
        for j in range(i):
            B[i][j] = rng.randint(-3, 3)
            B[j][i] = -B[i][j]
    pairs = [(l, m) for l in range(nx) for m in range(nx) if B[l][m]]
    L, K = {}, {}
    for l, m in pairs:
        L = plus(L, A.mul(P, A.left(ns + l, A.left(ns + m, E))), B[l][m])
    for I in sets:
        c = {}
        for l, m in pairs:
            c = plus(c, A.mul(P, A.left(ns + l, A.left(ns + m, part[I]))), B[l][m])
            for q in range(1, len(I)):
                for I1 in itertools.combinations(I, q):
                    I2 = tuple(i for i in I if i not in I1)
                    if not both and I1 > I2:
                        continue
                    s = shuffle_sign(I1 + I2, lambda i: sp[i]) * (-1) ** (par(I1) * par(I2) + (par(I1) if signs else 0))
                    c = plus(c, A.mul(P, A.mul(A.left(ns + l, part[I1]), A.left(ns + m, part[I2]))), s * B[l][m])
        K = plus(K, A.mul({sum(1 << i for i in I): Fr(1)}, c), (-1) ** (p * par(I)))
    return L == A.mul(K, E)


def test_rows():
    for t in range(60):
        ok(rows_trial(random.Random(t)), "Rows (4), (5)")
    ok(not all(rows_trial(random.Random(t), signs=False) for t in range(60)), "control: sign b_1")
    ok(not all(rows_trial(random.Random(t), both=False) for t in range(60)), "control: one ordered split")


# ---------------------------------------------------------------- Orders (1), (2), Angular (2): normal derivatives
def test_normal():
    rng = random.Random(1)
    for _ in range(300):
        n = rng.randint(3, 7)
        m = [rng.randint(1, 4) for _ in range(n)]
        B = sorted(rng.sample(range(n), rng.randint(1, n - 1)))
        e = lambda i: [Fr(int(i == j)) for j in range(n)]
        comb = lambda u, v, c: [a + c * b for a, b in zip(u, v)]
        DA, DB = [Fr(1)] * n, [Fr(int(j in B)) for j in range(n)]
        mA, mB = sum(m), sum(m[i] for i in B)
        dA = [comb(e(i), DA, -Fr(m[i], mA)) for i in range(n)]
        s = [sum(dA[i][j] for i in B) for j in range(n)]
        ok(comb(DB, DA, -Fr(mB, mA)) == s, "Orders (2), first line")
        ok(all(comb(e(i), DB, -Fr(m[i], mB)) == comb(dA[i], s, -Fr(m[i], mB)) for i in B), "Orders (2), second line")
        ok(all(sum(v) == 0 for v in zip(*dA)), "one relation for each axis")
        # each normal derivative kills the weighted common coordinate
        ok(all(sum(m[j] * v[j] for j in range(n)) == 0 for v in dA), "weighted mean")


def test_angular():
    """x_i D(Phi) for a product D of normal derivatives: moving x_i in costs one derivative; the common part factors out"""
    n, ax = 3, 2
    nv = n * ax
    at = lambda i, a: i * ax + a

    def mul(p, q):
        r = {}
        for a, c in p.items():
            for b, d in q.items():
                k = tuple(x + y for x, y in zip(a, b))
                r[k] = r.get(k, 0) + c * d
        return clean(r)

    def d(p, j):
        return clean({k[:j] + (k[j] - 1,) + k[j + 1:]: v * k[j] for k, v in p.items() if k[j]})

    def normal(p, i, a, m):
        r = d(p, at(i, a))
        for j in range(n):
            r = plus(r, d(p, at(j, a)), -Fr(m[i], sum(m)))
        return r

    def diag(p):
        r = {}
        for k, v in p.items():
            q = tuple(sum(k[at(i, a)] for i in range(n)) for a in range(ax)) + (0,) * (nv - ax)
            r[q] = r.get(q, 0) + v
        return clean(r)

    rng = random.Random(3)
    var = lambda j: {tuple(int(t == j) for t in range(nv)): Fr(1)}
    for _ in range(120):
        m = [rng.randint(1, 3) for _ in range(n)]
        phi = {}
        for _ in range(12):
            k = [0] * nv
            for _ in range(rng.randint(0, 6)):
                k[rng.randrange(nv)] += 1
            phi[tuple(k)] = Fr(rng.randint(-5, 5))
        phi, i = clean(phi), rng.randrange(n)
        ops = [(rng.randrange(n), rng.randrange(ax)) for _ in range(rng.randint(0, 4))]

        def app(p, o):
            for j, a in o:
                p = normal(p, j, a, m)
            return p

        right = mul(var(at(0, 0)), diag(app(phi, ops)))
        for t, (j, a) in enumerate(ops):
            if a == 0:
                right = plus(right, diag(app(phi, ops[:t] + ops[t + 1:])), Fr(int(i == j)) - Fr(m[j], sum(m)))
        ok(diag(app(mul(var(at(i, 0)), phi), ops)) == right, "Angular (2)")


# ---------------------------------------------------------------- Orders (4), (5) without positions
PAR = {"u0": 0, "u1": 0, "v0": 1, "v1": 1, "ne": 0, "no": 1, "me": 0, "mo": 1, "1": 0}
REP, NULL = ["u0", "u1", "v0", "v1"], ["ne", "no", "me", "mo"]


class Model:
    """random graded-symmetric maps U_A as in Orders §2; C(n; F) is defined from them by the case of one null input"""

    def __init__(self, seed, flip=1):
        self.rng, self.table, self.flip = random.Random(seed), {}, flip
        self.C = lru_cache(None)(self._C)

    def U(self, F):
        if len(F) == 1:
            return {F[0]: Fr(1)} if F[0] in REP or F[0] == "1" else {}
        if "1" in F or not any(x in NULL for x in F):
            return {}
        idx = sorted(range(len(F)), key=lambda i: F[i])
        G = tuple(F[i] for i in idx)
        if any(G[i] == G[i + 1] and PAR[G[i]] for i in range(len(G) - 1)):
            return {}
        if G not in self.table:
            p = sum(PAR[x] for x in G) & 1
            self.table[G] = {x: Fr(self.rng.randint(-3, 3)) for x in [x for x in REP if PAR[x] == p] + ["1"] * (1 - p)}
        s = shuffle_sign(idx, lambda i: PAR[F[i]])
        return clean({k: s * v for k, v in self.table[G].items()})

    @staticmethod
    def front(F, B):
        return shuffle_sign(tuple(B) + tuple(i for i in range(len(F)) if i not in B), lambda i: PAR[F[i]])

    def _C(self, n, F):
        r = self.U((n,) + F)
        for q in range(1, len(F)):
            for B in itertools.combinations(range(len(F)), q):
                for o, c in self.C(n, tuple(F[i] for i in B)).items():
                    if o != "1":
                        r = plus(r, self.U((o,) + tuple(F[i] for i in range(len(F)) if i not in B)), -self.front(F, B) * c)
        return r

    def paths(self, F, prio):
        res = {}

        def go(state, c):
            nul = [i for i, (l, _) in enumerate(state) if l in NULL]
            if not nul:
                if len(state) == 1:
                    res[state[0][0]] = res.get(state[0][0], 0) + c
                return
            i = min(nul, key=lambda i: prio.index(min(state[i][1])))
            s0 = self.front([l for l, _ in state], (i,))
            rest, (n, mem) = state[:i] + state[i + 1:], state[i]
            lab = [l for l, _ in rest]
            free = [j for j, l in enumerate(lab) if l != "1"]
            for q in range(1, len(free) + 1):
                for B in itertools.combinations(free, q):
                    s = s0 * self.front(lab, B) * (self.flip if len(B) > 1 else 1)
                    new = mem.union(*[rest[j][1] for j in B])
                    for o, y in self.C(n, tuple(lab[j] for j in B)).items():
                        go([(o, new)] + [rest[j] for j in range(len(rest)) if j not in B], c * s * y)

        go([(l, frozenset([i])) for i, l in enumerate(F)], Fr(1))
        return clean(res)


def test_orders():
    M, rng = Model(5), random.Random(7)
    lists = []
    while len(lists) < 110:
        F = tuple(rng.choice(REP + NULL + NULL) for _ in range(rng.choice([2, 3, 4])))
        if sum(x in NULL for x in F) >= 2:
            lists.append(F)
    for F in lists:
        for prio in itertools.permutations(range(len(F))):
            ok(M.paths(F, prio) == M.U(F), "Orders (4): every priority gives the same one-block sum")
    W = Model(5, flip=-1)
    ok(any(W.paths(F, tuple(range(len(F)))) != W.U(F) for F in lists), "control: a wrong sign for joint mergers")
    for _ in range(200):
        a, b = rng.choice(NULL), rng.choice(NULL)
        F = tuple(rng.choice(REP) for _ in range(rng.randrange(4)))

        def side(x, y):
            r = dict(M.C(x, (y,) + F))
            for q in range(1, len(F) + 1):
                for B in itertools.combinations(range(len(F)), q):
                    for o, c in M.C(y, tuple(F[i] for i in B)).items():
                        if o != "1":
                            r = plus(r, M.C(x, (o,) + tuple(F[i] for i in range(len(F)) if i not in B)), -M.front(F, B) * c)
            return clean(r)

        ok(side(a, b) == clean({k: (-1) ** (PAR[a] * PAR[b]) * v for k, v in side(b, a).items()}), "Orders (5)")


# ---------------------------------------------------------------- Ward (4), (5): two odd actions on lists
def test_ward():
    par = [0, 0, 1, 1, 1]
    odd = lambda l: 0 if l is None else par[l]
    rng = random.Random(3)

    def order(w):
        idx = sorted(range(len(w)), key=lambda i: w[i])
        c = tuple(w[i] for i in idx)
        zero = any(c[i] == c[i + 1] and par[c[i]] for i in range(len(c) - 1))
        return (0 if zero else shuffle_sign(idx, lambda i: par[w[i]])), c

    def rule():
        table = {}

        def get(t):
            s, c = order(t)
            if not s:
                return {}
            if c not in table:
                q = (sum(par[x] for x in c) + 1) % 2
                table[c] = {l: rng.randint(-3, 3) for l in [l for l in range(5) if par[l] == q] + [None] * (1 - q)}
            return clean({k: s * v for k, v in table[c].items()})

        return get

    def front(w, B):
        return shuffle_sign(tuple(B) + tuple(i for i in range(len(w)) if i not in B), lambda i: odd(w[i]))

    def act(R, w):
        r = {}
        for q in range(1, len(w) + 1):
            for B in itertools.combinations(range(len(w)), q):
                rest = tuple(w[i] for i in range(len(w)) if i not in B)
                for l, c in R(tuple(w[i] for i in B)).items():
                    k = rest if l is None else (l,) + rest
                    r[k] = r.get(k, 0) + front(w, B) * c
        return r

    def canon(d):
        r = {}
        for w, c in d.items():
            s, k = order(w)
            r[k] = r.get(k, 0) + s * c
        return clean(r)

    def two(X, Y, w):
        r = {}
        for v, c in act(Y, w).items():
            r = plus(r, act(X, v), c)
        return canon(r)

    def nested(X, Y, t):
        r = {}
        for q in range(1, len(t) + 1):
            for B in itertools.combinations(range(len(t)), q):
                rest = tuple(t[i] for i in range(len(t)) if i not in B)
                for l, c in Y(tuple(t[i] for i in B)).items():
                    if l is not None:
                        r = plus(r, X((l,) + rest), front(t, B) * c)
        return r

    X, Y = rule(), rule()
    words = [w for n in (1, 2, 3) for w in itertools.product(range(5), repeat=n)]
    words += rng.sample(list(itertools.product(range(5), repeat=4)), 160)
    for s in (1, -1):
        same = [plus(two(X, Y, w), two(Y, X, w), s)
                == canon(act(lambda t: plus(nested(X, Y, t), nested(Y, X, t), s), w)) for w in words]
        if s == 1:
            for x in same:
                ok(x, "Ward (5): disjoint sets cancel in the anticommutator")
        else:
            ok(not all(same), "control: they do not cancel in the commutator")


def test_spinors():
    """Cone (2), (3): t^4 S^T = 1 and the Pauli relations, with Gaussian integers"""
    mm = lambda A, B: [[sum(x * y for x, y in zip(r, c)) for c in zip(*B)] for r in A]
    kr = lambda A, B: [[a * b for a in ra for b in rb] for ra in A for rb in B]
    sc = lambda c, A: [[c * x for x in r] for r in A]
    tr = lambda A: [list(r) for r in zip(*A)]
    dag = lambda A: [[complex(x).conjugate() for x in r] for r in zip(*A)]
    s0, s = [[1, 0], [0, 1]], [[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]
    g = [kr(s[1], x) for x in s] + [kr(s[0], s0)]
    one, C = kr(s0, s0), mm(g[3], g[1])
    Ci = dag(C)
    ok(mm(C, Ci) == one and all(tr(x) == sc(-1, mm(mm(C, x), Ci)) for x in g), "charge matrix")
    ST, t = tr(mm(C, g[3])), [mm(x, Ci) for x in g]
    sig = [sc(1j, mm(t[k], ST)) for k in range(3)]
    ok(mm(t[3], ST) == one, "t^4 S^T")
    for j, k in itertools.product(range(3), repeat=2):
        ok([[a + b for a, b in zip(x, y)] for x, y in zip(mm(sig[j], sig[k]), mm(sig[k], sig[j]))] == sc(2 * (j == k), one), "Pauli")
        ok(sig[j] == dag(sig[j]), "hermitian")


# ---------------------------------------------------------------- Rank §2: characters of the 192 proper signed permutations
def test_characters():
    planes = [(0, 1), (0, 2), (0, 3), (2, 3), (3, 1), (1, 2)]
    V, P, M = [], [], []
    for p in itertools.permutations(range(4)):
        for e in itertools.product((1, -1), repeat=4):
            if shuffle_sign(p, lambda i: 1) * e[0] * e[1] * e[2] * e[3] != 1:
                continue
            m = [[e[j] if p[j] == i else 0 for j in range(4)] for i in range(4)]
            A = [[m[a][c] * m[b][d] - m[a][d] * m[b][c] for c, d in planes] for a, b in planes]
            V.append(sum(m[i][i] for i in range(4)))
            P.append(Fr(sum(A[k][k] + A[k][k + 3] + A[k + 3][k] + A[k + 3][k + 3] for k in range(3)), 2))
            M.append(Fr(sum(A[k][k] - A[k][k + 3] - A[k + 3][k] + A[k + 3][k + 3] for k in range(3)), 2))
    ip = lambda a, b: sum(Fr(x) * y for x, y in zip(a, b)) / len(V)
    ok(len(V) == 192, "order")
    ok([ip(V, V), ip(P, P), ip(M, M), ip(P, M)] == [1, 1, 1, 0], "irreducible")
    ok(ip([v * p for v, p in zip(V, P)], V) == ip([v * p for v, p in zip(V, M)], V) == 1, "vector in vector times two-forms")
    ok(ip([(4 + a + b) * v for v, a, b in zip(V, P, M)], V) == 6, "six vector copies of charge two in V_4")
    ok(ip([2] * 192, V) == 0, "none in V_3")


# ---------------------------------------------------------------- exponents
def test_exponents():
    e, eta = Fr(1, 100), Fr(1, 1000)
    for k in range(-20, 41):
        for w0 in (Fr(3), Fr(7, 2)):
            b = k + (0 if w0 == 3 else HALF)
            left = b + 1 if b >= w0 else w0
            ok(b - 4 + 3 * eta + 4 - left + eta <= -Fr(1, 20), "Projection (4)")
            ok(4 - left + b - 4 + Fr(1, 10) <= -Fr(9, 10), "Averaging (4)")
    for k in range(6, 80):
        w = k * HALF
        for top, w0, s, extra in ((Fr(7, 2), Fr(7, 2), HALF, 1), (Fr(4), Fr(3), Fr(0), 0)):
            if w < w0 + 1:
                continue
            q = w + s
            size = (top - 4 + e + extra) + (w - 4 + e)
            ok(size == q - 4 + 2 * e and 4 + size - q - 1 + Fr(7, 2) * e == -Fr(189, 200), "Fields (5), (7)")
            for ambient, b, up in ((q, q, Fr(0)), (w, w - 1, s)):
                while b >= 3:
                    m = ambient - b
                    ok((4 - b + e) + (ambient - 4 + 2 * e) - (m + 1) == -Fr(97, 100), "Return (3)")
                    ok(b + up + m == ambient + up <= q, "top of the returned terms")
                    b -= 1
    for w in (Fr(3), Fr(7, 2)):
        start = 1 + (-HALF + e) + (w - 4 + e)
        ok(start == w - Fr(7, 2) + 2 * e and start - Fr(1, 3) < -Fr(1, 4), "Local: final power")
        ok(4 - (w + HALF + 1) + Fr(3, 8) < 0 and 4 - 2 * Fr(29, 10) == -Fr(9, 5), "Local: linear part and forcing")
    # Conservation §3: opposite charge
    ok((-1 + 2 * eta) - (1 - 2 * eta) == -2 + 4 * eta, "size of the relevant coefficient")


if __name__ == "__main__":
    for name, fn in [(k, v) for k, v in globals().items() if k.startswith("test_")]:
        t, n = time.time(), COUNT
        fn()
        print(f"{name[5:]:12s}{COUNT - n:7d} comparisons {time.time() - t:6.1f} s")
    print("PASS", COUNT)
