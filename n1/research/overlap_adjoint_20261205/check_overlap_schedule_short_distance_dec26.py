#!/usr/bin/env python3
"""Finite checks for overlap_schedule_short_distance_dec26.md.

Exact algebra in small models, the bookkeeping of exponents, and free kernels.
No estimate of the packets and no limit of the interacting integral is tested.
"""
import itertools
import math
import random
from fractions import Fraction as Q

import numpy as np

random.seed(20261226)
COUNT = 0


def need(ok, text):
    global COUNT
    COUNT += 1
    if not ok:
        raise SystemExit("FAIL " + text)


# ---------------------------------------------------------------- graded polynomials
# A monomial is (powers of the commuting variables, sorted tuple of odd variables).
def add(p, k, c):
    c = p.get(k, 0) + c
    if c:
        p[k] = c
    else:
        p.pop(k, None)


def times(a, b):
    out = {}
    for (e, f), c in a.items():
        for (g, h), d in b.items():
            if set(f) & set(h):
                continue
            word = f + h
            s = -1 if sum(x > y for x, y in itertools.combinations(word, 2)) % 2 else 1
            add(out, (tuple(x + y for x, y in zip(e, g)), tuple(sorted(word))), s * c * d)
    return out


def linear(n, row, odd):
    """The linear form with the coefficients row in the even or odd variables."""
    out = {}
    for i, c in enumerate(row):
        if c:
            e = [0] * n[0]
            if odd:
                add(out, (tuple(e), (i,)), c)
            else:
                e[i] = 1
                add(out, (tuple(e), ()), c)
    return out


def second(p, C, G):
    """1/2 sum C_ij d_i d_j on even variables plus the contraction <x_a x_b> = G_ab on odd ones."""
    out = {}
    for (e, f), c in p.items():
        for i in range(len(e)):
            for j in range(len(e)):
                if C[i][j] and e[i] >= 1 and e[j] >= (2 if i == j else 1):
                    k = list(e)
                    m = k[i]
                    k[i] -= 1
                    m *= k[j]
                    k[j] -= 1
                    add(out, (tuple(k), f), Q(1, 2) * C[i][j] * m * c)
        for a, b in itertools.combinations(range(len(f)), 2):
            rest = f[:a] + f[a + 1:b] + f[b + 1:]
            add(out, (e, rest), (-1) ** (b - a - 1) * G[f[a]][f[b]] * c)
    return out


def flow(p, C, G, sign=1):
    """exp(sign * second)."""
    out, term, k = dict(p), dict(p), 0
    while term:
        k += 1
        term = {m: Q(sign) * c / k for m, c in second(term, C, G).items()}
        for m, c in term.items():
            add(out, m, c)
    return out


def substitute(p, A, B, n):
    """even x_i -> sum A_ij x'_j, odd similarly with B."""
    out = {}
    one = {((0,) * n[0], ()): Q(1)}
    for (e, f), c in p.items():
        t = dict(one)
        for i, m in enumerate(e):
            for _ in range(m):
                t = times(t, linear(n, A[i], False))
        for a in f:
            t = times(t, linear(n, B[a], True))
        for m, d in t.items():
            add(out, m, c * d)
    return out


def value(p, n):
    return p.get(((0,) * n[0], ()), Q(0))


def matmul(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def transpose(a):
    return [list(c) for c in zip(*a)]


def plus(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def rnd(m, n, k=3):
    return [[Q(random.randint(-k, k), random.choice((1, 2, 3))) for _ in range(n)] for _ in range(m)]


def covariance(n, odd):
    a = rnd(n, n)
    s = -1 if odd else 1
    c = [[a[i][j] + s * a[j][i] for j in range(n)] for i in range(n)]
    return matmul(a, transpose(a)) if not odd else c


class Labelled:
    """Polynomials with nilpotent even labels: a dict from frozensets of labels."""

    @staticmethod
    def mul(a, b, n):
        out = {}
        for I, p in a.items():
            for J, r in b.items():
                if not I & J:
                    t = out.setdefault(I | J, {})
                    for m, c in times(p, r).items():
                        add(t, m, c)
        return out

    @staticmethod
    def exp(a, k, n):
        out = {frozenset(): {((0,) * n[0], ()): Q(1)}}
        term = dict(out)
        for r in range(1, k + 1):
            term = Labelled.mul(term, a, n)
            term = {I: {m: c / r for m, c in p.items()} for I, p in term.items()}
            for I, p in term.items():
                t = out.setdefault(I, {})
                for m, c in p.items():
                    add(t, m, c)
        return out

    @staticmethod
    def log(a, k, n):
        x = {I: p for I, p in a.items() if I}
        out, term = {}, {frozenset(): {((0,) * n[0], ()): Q(1)}}
        for r in range(1, k + 1):
            term = Labelled.mul(term, x, n)
            for I, p in term.items():
                t = out.setdefault(I, {})
                for m, c in p.items():
                    add(t, m, Q((-1) ** (r + 1), r) * c)
        return out


def equal(p, r):
    return {k: c for k, c in p.items() if c} == {k: c for k, c in r.items() if c}


def random_poly(n, degree):
    """An even polynomial without constant term, with mixed products of both kinds."""
    out = {}
    for _ in range(3):
        k = random.choice([x for x in (0, 2, 4) if x <= min(degree, n[1])])
        t = {((0,) * n[0], ()): Q(random.randint(1, 3))}
        m = random.randint(2 if k == 0 else 0, degree - k) if degree > k else 0
        for _ in range(m):
            t = times(t, linear(n, [Q(random.randint(-2, 2)) for _ in range(n[0])], False))
        for _ in range(k):
            t = times(t, linear(n, [Q(random.randint(-2, 2)) for _ in range(n[1])], True))
        for key, c in t.items():
            if key != ((0,) * n[0], ()):
                add(out, key, c)
    return out


# ---- Lemma 3 (a)-(c): three successive steps with degrees up to five
n = (2, 4)
for trial in range(4):
    C, G = [covariance(n[0], False)], [covariance(n[1], True)]
    steps = []
    for _ in range(3):
        A, B = rnd(n[0], n[0], 2), rnd(n[1], n[1], 1)
        g, h = covariance(n[0], False), covariance(n[1], True)
        steps.append((A, B, g, h))
        C.append(plus(matmul(matmul(A, C[-1]), transpose(A)), g))
        G.append(plus(matmul(matmul(B, G[-1]), transpose(B)), h))
    top = 3

    def step(p, s):
        A, B, g, h = steps[s]
        return substitute(flow(p, g, h), A, B, n)

    F = random_poly(n, 5)
    need(value(flow(step(F, 2), C[2], G[2]), n) == value(flow(F, C[3], G[3]), n), "flat step (a)")
    A, B, g, h = steps[2]
    need(equal(step(flow(F, C[3], G[3], -1), 2), flow(substitute(F, A, B, n), C[2], G[2], -1)), "Wick order (b)")
    labels = [frozenset([i]) for i in range(3)]
    P = {I: random_poly(n, d) for I, d in zip(labels, (4, 3, 2))}
    if trial % 2:
        P = {I: flow(p, C[3], G[3], -1) for I, p in P.items()}
        P = {I: {m: c for m, c in p.items() if m != ((0, 0), ())} for I, p in P.items()}
    start = Labelled.log({I: {((0, 0), ()): value(flow(p, C[top], G[top]), n)}
                          for I, p in Labelled.exp(P, 3, n).items()}, 3, n)
    flat = {}
    for s in (2, 1, 0):
        out = Labelled.log({I: step(p, s) for I, p in Labelled.exp(P, 3, n).items()}, 3, n)
        for I, p in out.items():
            flat[I] = flat.get(I, 0) + p.pop(((0, 0), ()), Q(0))
        P = {I: p for I, p in out.items() if p}
        need(max((sum(m[0]) + len(m[1]) for p in P.values() for m in p), default=0) <= 4 + 3 + 2 - 2, "degree")
        rest = Labelled.log({I: {((0, 0), ()): value(flow(p, C[s], G[s]), n)}
                             for I, p in Labelled.exp(P, 3, n).items()}, 3, n)
        for size in (1, 2, 3):
            for I in map(frozenset, itertools.combinations(range(3), size)):
                a = value(start.get(I, {}), n)
                need(a == flat.get(I, 0) + value(rest.get(I, {}), n), "telescoping (23)")

# ---- the same with odd labels: the label variables are extra odd generators, without covariance
def series(p, m, what):
    """exp or log of an even element, up to order m."""
    out = {((0,) * m[0], ()): Q(1)} if what == "exp" else {}
    x = dict(p)
    if what == "log":
        need(x.pop(((0,) * m[0], ()), None) == 1, "logarithm starts at one")
    term, k = {((0,) * m[0], ()): Q(1)}, 0
    while term and k < 12:
        k += 1
        term = times(term, x)
        for key, c in term.items():
            add(out, key, c / math.factorial(k) if what == "exp" else Q((-1) ** (k + 1), k) * c)
    return out


def scalars(p, letters):
    return {k: c for k, c in p.items() if not any(k[0]) and all(i >= letters for i in k[1])}


for trial in range(6):
    letters, labels3 = 4, 4
    m = (1, letters + labels3)
    pad = lambda a, unit: [list(row_) + [Q(0)] * labels3 for row_ in a] + \
        [[Q(0)] * letters + [Q(unit and i == j) for j in range(labels3)] for i in range(labels3)]
    C, G, steps = [covariance(1, False)], [covariance(letters, True)], []
    for _ in range(3):
        A, B, g, h = rnd(1, 1, 2), rnd(letters, letters, 1), covariance(1, False), covariance(letters, True)
        steps.append((A, pad(B, True), g, pad(h, False)))
        C.append(plus(matmul(matmul(A, C[-1]), transpose(A)), g))
        G.append(plus(matmul(matmul(B, G[-1]), transpose(B)), h))
    G = [pad(a, False) for a in G]
    total = {}
    for i in range(labels3):
        field = {}
        for _ in range(3):
            k = random.choice((1, 3))
            word = tuple(sorted(random.sample(range(letters), k)))
            add(field, ((random.randint(1, 2) if k == 1 else random.randint(0, 1),), word), Q(random.randint(1, 3)))
        for key, c in times({((0,), (letters + i,)): Q(1)}, field).items():
            add(total, key, c)
    start = series(scalars(flow(series(total, m, "exp"), C[3], G[3]), letters), m, "log")
    flat = {}
    for s in (2, 1, 0):
        A, B, g, h = steps[s]
        out = series(substitute(flow(series(total, m, "exp"), g, h), A, B, m), m, "log")
        got = scalars(out, letters)
        for key, c in got.items():
            add(flat, key, c)
            out.pop(key)
        total = out
        rest = series(scalars(flow(series(total, m, "exp"), C[s], G[s]), letters), m, "log")
        both = dict(flat)
        for key, c in rest.items():
            add(both, key, c)
        need(start and equal(both, start), "telescoping (23) with odd labels")

# ---- (19) is what (20) needs: one long line shared by all open ends, and aligned slots
for m0 in range(2, 12):
    for k0, d, X in ((0.7, 50.0, 0.0), (0.7, 0.0, 900.0), (1.3, 20.0, 400.0)):
        def excess(kappa, L):
            ends = (m0 + 1) * (d + 2 * X / L)           # root - slot at X - line - slot at -X - all ends and one label
            return kappa * ends - kappa / 4 * 2 * X - k0 / 2 * d
        need(excess(k0 / (2 * (m0 + 1)), 4 * (m0 + 1)) <= 1e-9, "weight (20) in the extreme case")
        need(d == 0 or X or excess(k0 / (m0 + 1), 4 * (m0 + 1)) > 1, "a larger rate fails")
        need(X == 0 or d or excess(k0 / (2 * (m0 + 1)), 2 * (m0 + 1)) > 1, "a smaller ratio fails")
        need(d == 0 or X or excess(k0 / (2 * m0), 4 * (m0 + 1)) > 1e-3, "the path to the label is counted")

# ---- (20): the weight of an output on random connected graphs
for _ in range(400):
    m0, L = random.randint(2, 9), 0
    L = random.choice([x for x in (9, 27, 81) if x >= 4 * (m0 + 1)] or [81])
    size, d = random.randint(1, 5), 3
    pos = [np.zeros(d)]
    slots, labels, lines = [], [], []
    for v in range(size):
        k = random.randint(2, 4)
        slots.append([np.array([random.randint(-40, 40) for _ in range(d)]) for _ in range(k)])
        labels.append(np.array([random.randint(-60, 60) for _ in range(d)]))
    # a tree of lines; the root of factor v is placed so that the line has a chosen length
    used, root = set(), [np.zeros(d)]
    for v in range(1, size):
        free = [(u, a) for u in range(v) for a in range(len(slots[u])) if (u, a) not in used]
        if not free:
            break
        u, a = random.choice(free)
        b = random.randrange(len(slots[v]))
        gap = np.array([random.randint(-6, 6) for _ in range(d)]) / 2
        used |= {(u, a), (v, b)}
        root.append(root[u] + slots[u][a] / L + gap - slots[v][b] / L)
        lines.append(np.abs(gap).sum())
    cnt = len(root)
    ends = [np.abs(root[v] + slots[v][a] / L + np.array([random.randint(-1, 1) for _ in range(d)]) / 2 - root[0]).sum()
            for v in range(cnt) for a in range(len(slots[v])) if (v, a) not in used]
    far = max(np.abs(root[v] + labels[v] / L - root[0]).sum() for v in range(cnt))      # the new distance D
    ends = ends[:m0] + [far]
    total = sum(np.abs(x).sum() for v in range(cnt) for x in slots[v] + [labels[v]])
    need(sum(ends) <= (m0 + 1) * (total / L + sum(lines) + d / 2) + 1e-9, "path bound")
    k0 = 1.0
    kappa = k0 / (2 * (m0 + 1))
    if L >= 4 * (m0 + 1):
        need(kappa * sum(ends) <= kappa / 4 * total + k0 / 2 * sum(lines) + k0 * d / 4 + 1e-9, "weight (20)")

# ---- the pair identity (2) of Phase for one flat step: aliases with random graphs of the occupied space over plus spin
rng = np.random.default_rng(5)
rc = lambda *n: rng.normal(size=n) + 1j * rng.normal(size=n)
def occupied(X):                                        # projection on the graph of X, and the matrix of the graph
    n = len(X)
    B = np.vstack([np.eye(n), X])
    return B @ np.linalg.solve(B.conj().T @ B, B.conj().T), np.hstack([B, np.zeros((2 * n, n))])
with np.errstate(all="ignore"):                          # Accelerate raises flags without a reason in complex products
    for _ in range(60):
        aliases = int(rng.integers(2, 5))
        X = np.zeros((2 * aliases,) * 2, complex)
        for l in range(aliases):
            X[2 * l:2 * l + 2, 2 * l:2 * l + 2] = rc(2, 2)
        avg = np.kron(0.4 * rc(1, aliases), np.eye(2))      # the average over the aliases, on each chirality
        n, m = 2 * aliases, 2
        P0, G = occupied(X)
        H, Gc = occupied(avg @ X @ avg.conj().T)
        fine = np.zeros((n + m, 2 * n), complex)            # plus slots of the bra; coarse minus slots
        fine[:n, :n], fine[n:, n:] = np.eye(n), avg
        coarse = np.zeros((n + m, 2 * m), complex)
        coarse[:n, :m], coarse[n:, m:] = avg.conj().T, np.eye(m)
        inverse = np.linalg.pinv(np.hstack([fine @ P0, coarse @ (np.eye(2 * m) - H)]))
        K, T = P0 @ inverse[:2 * n], (np.eye(2 * m) - H) @ inverse[2 * n:]
        M, particle, hole = K @ fine, K @ coarse @ H, T @ fine
        gap = lambda a, b, c: np.linalg.norm(a - b - particle @ c @ hole)
        need(np.linalg.norm(P0 @ M - M) + np.linalg.norm(M @ P0 - P0) < 1e-9, "the step contraction is a projection")
        need(gap(G - P0, M - P0, Gc - H) < 1e-9, "projected contraction with the projected functional")
        need(gap(G, M, Gc - H) < 1e-9, "raw contraction at a raw start only")
        need(gap(G - P0, M, Gc - H) > 1e-2 and gap(G, M - P0, Gc - H) > 1e-2, "mixed rules fail")

# ---- (1), (2), interior levels and the errors in section 6, with logarithms
c0 = 11 / (3 * math.pi ** 2)
P = lambda x: (1 + math.log(math.log(x))) ** 3
for lx in (60.0, 200.0, 700.0):
    x = math.exp(lx)
    for delta in (0.1, 0.01):
        for ly in np.linspace(0, 12, 40):
            y = x + math.expm1(ly) * 1e3
            need(P(y) <= P(x) + delta * (y - x) / c0 + 1e-9, "scale numbers (2)")
for u, logL in itertools.product((1e2, 1e3, 1e5), (math.log(3), math.log(81), 5.0)):   # u = log log x_q
    K, logP = (1 + u) ** 5, (1 + u) ** 3
    logx = math.exp(u) if u < 700 else float("inf")
    eps = (1 + u) ** 4
    for C in (1, 3):
        need(C * logP - K * logL / 20 <= -3 * eps, "error of the start")
        need(C * K * (logP + logL) - logx / 2 <= -3 * eps, "error of the window")
    need(4 * K * logL * c0 <= 0.5 * logx, "a window is short against x_q")

# ---- the choice of l_0 after (14): it exists, does not depend on q, and is not trivial
for w, k in ((4, 2), (7, 3), (12, 2)):
    found = set()
    for q in (60, 200, 800):
        cw, l3 = max(w - 4, 0) + 0.5, math.log(3)
        ok, logM = [], 0.0
        for s in range(q):
            Ls = l3 * (1 + min(4, int(math.log2(2 + s) / 2)))
            M = math.exp(min(0.95 * logM, 30))
            lps = P(50 + c0 * logM)
            sup = max((14 / 5 + (cw + 1) * k) * m * Ls - 2 * 0.5 * (m - 1) * M for m in (2, 3, 5, 20))
            ok.append(sup + math.log(4) + 0.1 * Ls + Ls + lps + 0.5 * M <= 0)
            logM += Ls
        first = next(i for i in range(q) if all(ok[i:]))
        found.add(first)
        need(first > 0 and not ok[first - 1], "the condition on l_0 is not empty")
    need(len(found) == 1 and max(found) <= 25, "l_0 does not depend on q")

# ---- recursions of Lemma 1 (c) and Theorem 2, in logarithms with saturated bounds
def logsum(*a):
    m = max(a)
    return m + math.log(sum(math.exp(b - m) for b in a))

for q in (60, 200, 800):
    for w, k in ((4, 2), (7, 3), (12, 2)):
        l3, cw = math.log(3), max(w - 4, 0) + 0.5
        LL = lambda s: l3 * (1 + min(4, int(math.log2(2 + s) / 2)))      # log L grows along the levels
        logM = [0.0]
        for s in range(q + 60):
            logM.append(logM[-1] + LL(s + 1))
        xs = [50 + c0 * m for m in logM]
        lp = [P(v) for v in xs]
        lpq, l0, cc = P(xs[q]), 25, 0.5
        r = -40 * lpq
        kap = (14 / 5 + (cw + 1) * k)
        g = [0.0] * (q + 61)
        for s in range(q + 61):
            if s < q:                                   # Lemma 1 (c) and the weight (12)
                g[s] = r + 5 * lpq - 2.9 * (logM[q] - logM[s]) + 2.8 * (logM[q] - logM[max(s, l0)])
            else:                                       # Lemma 1 (a) and the weight (12)
                g[s] = r + 5 * lpq + cw * (logM[s] - logM[q]) - (cw + 1) * (logM[s] - logM[q])
            need(g[s] <= r + 5 * lpq - 0.1 * abs(logM[q] - logM[max(s, l0)]) + 1e-6, "single cells (13)")
        h = -math.inf
        for s in range(q + 59, l0 - 1, -1):
            L = LL(s + 1)
            small = lp[s] + logsum(g[s + 1], h if h > -math.inf else g[s + 1] - 700)
            need(small <= math.log(0.5), "smallness")
            inner = logsum(0.1 * L + L + h if h > -math.inf else -1e9, lp[s] + 2 * logsum(g[s + 1], h if h > -math.inf else g[s + 1] - 700))
            gain = min(1e6, cc * math.exp(min(0.95 * logM[s], 13)))
            sup = max(kap * m * L - 2 * gain * (m - 1) for m in (2, 3, 10))
            h = sup + inner
            need(h <= r - gain * 0.9, "filled sets (14)")
        # the value per cell, (15)
        val = -k * r - 14 / 5 * (logM[q] - logM[l0])
        need(val <= 40 * k * lpq - 2.8 * logM[q] + 2.8 * logM[l0] + 1e-6, "value (15)")

# ---- (25): the linear flat map with open slots, one letter on a line with box splines of order m
def row(L, m):
    """fine letter u -> coarse letters v: the m-fold box average, L^{-1/2 - 0} normalised to one here."""
    ker = [1]
    for _ in range(m):
        ker = [sum(ker[max(0, i - L + 1):i + 1]) for i in range(len(ker) + L - 1)]
    return [Q(v, L ** (m - 1)) for v in ker]            # sums to L; each residue class sums to one

for L, m in ((3, 5), (5, 6), (9, 5)):
    mask = row(L, m)
    c = (len(mask) - 1) // 2
    for order in range(0, m - 1):
        stencil = [Q(1)]
        for _ in range(order):
            stencil = [(a - b) / 2 for a, b in zip(stencil + [0, 0], [0, 0] + stencil)]
        pos0 = range(-order, order + 1)
        # average over the L children of the dual action on coarse sites, K steps
        coef = {int(p): v for p, v in zip(pos0, stencil) if v}
        prev = None
        for K in range(1, 7):
            new = {}
            for shift in range(-(L // 2), L // 2 + 1):  # children of the parent
                for u, val in coef.items():
                    pt = u + shift
                    vmin = (pt - c) // L - 1
                    for v in range(vmin, vmin + 2 * m + 4):
                        i = pt - L * v + c
                        if 0 <= i < len(mask):
                            new[v] = new.get(v, 0) + mask[i] * val / L
            coef = {v: x * L ** order for v, x in new.items() if x}
            # exact readings: moments below the order vanish and the top moment is kept
            for deg in range(order + 1):
                mom = sum(x * v ** deg for v, x in coef.items())
                sgn = sum(val * p ** order for p, val in zip(pos0, stencil))
                need(mom == (sgn if deg == order else 0), "readings of the open part")
            norm = float(sum(abs(x) * (1 + abs(v)) ** (order + 1) for v, x in coef.items()))
            need(norm < 200 * math.factorial(order + 2), "size (25) without a growing constant")
            if prev is not None and K >= 4:
                diff = float(sum(abs(coef.get(v, 0) - prev.get(v, 0)) for v in set(coef) | set(prev)))
                need(diff < 3.0 * L ** (-(K - 2)) * max(1, norm), "convergence of the open part")
            prev = dict(coef)

# ---- free two-point matrices in dimensions 3 and 7/2, exact at rational points
I2 = [[Q(1), Q(0)], [Q(0), Q(1)]]
class Z:
    """Gaussian rationals."""
    __slots__ = ("a", "b")
    def __init__(s, a, b=0): s.a, s.b = Q(a), Q(b)
    def __add__(s, o): return Z(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Z(s.a - o.a, s.b - o.b)
    def __mul__(s, o):
        if not isinstance(o, Z): return Z(s.a * o, s.b * o)
        return Z(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def inv(s):
        d = s.a ** 2 + s.b ** 2
        return Z(s.a / d, -s.b / d)
    def zero(s): return s.a == 0 and s.b == 0

def rank(M):
    M = [list(r) for r in M]
    r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if not M[i][c].zero()), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        inv = M[r][c].inv()
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and not M[i][c].zero():
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r

O, E, J = Z(0), Z(1), Z(0, 1)
MJ = Z(0, -1)
pauli = [[[O, E], [E, O]], [[O, MJ], [J, O]], [[E, O], [O, Z(-1)]]]
one2 = [[E, O], [O, E]]
# gamma_mu with off-diagonal blocks sigma_mu, and C with C gamma C^{-1} = -gamma^T
sig = [[[MJ * x for x in r] for r in p] for p in pauli] + [one2]
sigbar = [[[J * x for x in r] for r in p] for p in pauli] + [one2]
def block(a, b):
    return [[O, O] + a[0], [O, O] + a[1], b[0] + [O, O], b[1] + [O, O]]
gamma = [block(sig[m], sigbar[m]) for m in range(4)]
mm = lambda a, b: [[sum((x * y for x, y in zip(r, c)), Z(0)) for c in zip(*b)] for r in a]
tr = lambda a: [list(c) for c in zip(*a)]
for m in range(4):
    for k in range(4):
        s = mm(gamma[m], gamma[k]); t = mm(gamma[k], gamma[m])
        need(all((s[i][j] + t[i][j] - Z(2 if (m == k and i == j) else 0)).zero() for i in range(4) for j in range(4)), "Clifford")
eps = [[O, E], [Z(-1), O]]
Cinv = [eps[0] + [O, O], eps[1] + [O, O], [O, O] + eps[0], [O, O] + eps[1]]
planes = list(itertools.combinations(range(4), 2))
for trial in range(4):
    x = [Q(random.randint(1, 9) * random.choice((-1, 1)), random.randint(1, 5)) for _ in range(4)]
    x2 = sum(v * v for v in x)
    xs_ = [[sum((gamma[m][i][j] * x[m] for m in range(4)), Z(0)) for j in range(4)] for i in range(4)]
    S = mm(xs_, Cinv)                                   # massless kernel up to a number: xslash C^{-1} / x^4
    need(all((S[i][j] - S[j][i]).zero() for i in range(4) for j in range(4)) or
         all((S[i][j] + S[j][i]).zero() for i in range(4) for j in range(4)), "the kernel has a definite symmetry")
    pairs = list(itertools.combinations(range(4), 2))
    B = [[S[a][d] * S[b][c] - S[a][c] * S[b][d] for (c, d) in pairs] for (a, b) in pairs]
    need(rank(B) == 6, "bilinears are independent")
    # <F_{mn} F_{rs}> from the kernel delta_{ms} / x^2, up to a number
    def D(m, r):                                        # second derivative of 1/x^2
        return (8 * x[m] * x[r] / x2 - (2 if m == r else 0)) / x2 ** 2
    def FF(m, nn, r, s):
        d = lambda i, j: 1 if i == j else 0
        return -(D(m, r) * d(nn, s) - D(m, s) * d(nn, r) - D(nn, r) * d(m, s) + D(nn, s) * d(m, r))
    FM = [[Z(FF(a, b, c, d)) for (c, d) in planes] for (a, b) in planes]
    need(rank(FM) == 6, "curvatures are independent")
    star = [[Q(0)] * 6 for _ in range(6)]               # duality on planes
    for a_, (a, b) in enumerate(planes):
        for c_, (c, d) in enumerate(planes):
            word = (a, b, c, d)
            if len(set(word)) == 4:
                star[a_][c_] = Q(-1 if sum(u > v for u, v in itertools.combinations(word, 2)) % 2 else 1)
    R_ = [[v.a for v in row_] for row_ in FM]
    dual = matmul(matmul(star, R_), transpose(star))
    need(all(dual[i][j] == -R_[i][j] for i in range(6) for j in range(6)), "equal dualities do not correlate")
    big = [[FM[p][r] * S[a][b] for r in range(6) for b in range(4)] for p in range(6) for a in range(4)]
    need(rank(big) == 24, "fields of dimension 7/2 are independent")

# ---- S is conserved in the free theory and T is not, on plane waves with exact null momenta
def null():
    t = [(3, 4, 0, 5), (5, 12, 0, 13), (1, 2, 2, 3), (2, 3, 6, 7), (4, 4, 7, 9)]
    a = list(random.choice(t)); sp = a[:3]; random.shuffle(sp)
    sp = [v * random.choice((-1, 1)) for v in sp]
    return [Z(v) for v in sp] + [Z(0, a[3])]            # k.k = 0 with imaginary last component
for trial in range(30):
    k, l = null(), null()
    # polarization orthogonal to k
    while True:
        e = [Z(random.randint(-3, 3)) for _ in range(3)] + [O]
        kk = sum((a * b for a, b in zip(k, e)), Z(0))
        i = next(i for i in range(3) if not k[i].zero())
        e[i] = e[i] - kk * k[i].inv()
        if any(not v.zero() for v in e): break
    slash = lambda v: [[sum((gamma[m][i][j] * v[m] for m in range(4)), Z(0)) for j in range(4)] for i in range(4)]
    spin = mm(slash(l), [[Z(random.randint(-3, 3))] for _ in range(4)])    # solves lslash s = 0
    need(all(v[0].zero() for v in mm(slash(l), spin)), "massless spinor")
    Fk = [[k[m] * e[nn] - k[nn] * e[m] for nn in range(4)] for m in range(4)]
    gF = [[O] * 4 for _ in range(4)]
    for m in range(4):
        for nn in range(4):
            g2 = mm(gamma[m], gamma[nn])
            gF = [[gF[i][j] + g2[i][j] * Fk[m][nn] for j in range(4)] for i in range(4)]
    tot = [k[m] + l[m] for m in range(4)]
    divS = [Z(0)] * 4
    divT = [Z(0)] * 4
    for m in range(4):
        a = mm(mm(gF, gamma[m]), spin)
        divS = [u + v[0] * tot[m] for u, v in zip(divS, a)]
        for nn in range(4):
            b = mm(gamma[nn], spin)
            divT = [u + v[0] * Fk[m][nn] * tot[m] for u, v in zip(divT, b)]
    need(all(v.zero() for v in divS), "S is conserved")
    kl, ke, el = (sum((a * b for a, b in zip(u, v)), Z(0)) for u, v in ((k, l), (k, e), (e, l)))
    vec = [kl * e[m] - el * k[m] for m in range(4)]
    sq = sum((v * v for v in vec), Z(0))
    ee = sum((v * v for v in e), Z(0))
    need((sq - kl * kl * ee).zero(), "square in (22) of Short distance")
    if not (kl * kl * ee).zero() and any(not v[0].zero() for v in spin):
        need(any(not v.zero() for v in divT), "T is not conserved")

# ---- Lemma 3 (d): differences of a lattice kernel against the continuum, in four dimensions
n4 = 40
p = 2 * np.pi * (np.arange(n4) + 0.5) / n4               # half integer momenta: no zero mode, antiperiodic
p = np.where(p > np.pi, p - 2 * np.pi, p)
grid = np.meshgrid(p, p, p, p, indexing="ij", sparse=True)
lap = sum(4 * np.sin(g / 2) ** 2 for g in grid)
metric = 1 + 0.2 * sum(np.sin(g / 2) ** 2 for g in grid)  # an analytic positive factor that is one at zero
z = np.arange(n4)
phase = np.exp(1j * p[None, :] * z[:, None]) / n4
sample = [(3, 1, 0, 0), (4, 2, 1, 0), (6, 2, 1, 1), (8, 3, 1, 0)]
worst, BOUND = {0: [], 1: [], 2: []}, {0: 0.01, 1: 0.1, 2: 0.5}
for order in worst:
    sym = (1j * np.sin(grid[0])) ** order / (lap * metric)
    sym = np.broadcast_to(sym, (n4,) * 4)
    red = np.einsum("abcd,ka->kbcd", sym, phase[[s[0] for s in sample]])
    red = np.einsum("kbcd,kb->kcd", red, phase[[s[1] for s in sample]])
    red = np.einsum("kcd,kc->kd", red, phase[[s[2] for s in sample]])
    red = np.einsum("kd,kd->k", red, phase[[s[3] for s in sample]])
    for s, v in zip(sample, red):
        # the continuum kernel with antiperiodic images
        exact = 0.0
        for im in itertools.product((-1, 0, 1), repeat=4):
            y = [a + n4 * b for a, b in zip(s, im)]
            r2, y0 = sum(a * a for a in y), y[0]
            f = {0: 1 / r2, 1: -2 * y0 / r2 ** 2, 2: 8 * y0 ** 2 / r2 ** 3 - 2 / r2 ** 2}[order]
            exact += (-1) ** sum(im) * f / (4 * np.pi ** 2)
        r = math.sqrt(sum(a * a for a in s))
        worst[order].append(abs(v - exact) * r ** (3 + order))
for order, vals in worst.items():
    need(max(vals) < BOUND[order], "kernel remainder gains a power, order %d" % order)
    need(vals[-1] < 0.8 * max(vals), "the scaled remainder does not grow, order %d" % order)

print("PASS", COUNT, "comparisons; no packet estimate and no interacting limit is tested")
