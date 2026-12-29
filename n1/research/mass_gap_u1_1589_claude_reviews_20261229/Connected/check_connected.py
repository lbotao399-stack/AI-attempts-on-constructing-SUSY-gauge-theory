#!/usr/bin/env python3
"""Independent checks for the charged comparison and connected expansion packet of PR #1589.

A: intersection gas and its logarithm (23, Regular/REGULAR). B: period sums, cuts
and the delayed heat comparison (22, Regular/HEAT). C: the integrated divisor
(Regular/DENOMINATOR). D: two trees in a Wick determinant (05). E: the relative
bound and the charged transition (29, Comparison). F: free band, Cartan grids, BPST.
Gases, matchings, reflections and symbols are built from their definitions.
No file of the packet is imported. Needs NumPy. Deterministic.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
import math, os, sys
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"): os.environ.setdefault(_v, "2")
import numpy as np

COUNT = {}
def ok(group, cond, info=""):
    COUNT.setdefault(group, 0)
    if not cond:
        print("FAIL", group, info); sys.exit(1)
    COUNT[group] += 1
rng = np.random.default_rng(15896)
near = lambda a, b, tol=1e-9: np.abs(np.asarray(a) - np.asarray(b)).max() < tol * (1 + np.abs(np.asarray(b)).max())
cvec = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
nrm = lambda A: np.linalg.norm(A, 2)
hs = lambda A: np.linalg.norm(A)
tr1 = lambda A: np.linalg.svd(A, compute_uv=False).sum()
E1 = math.e

# ================================================================ A: the intersection gas
class Mark:                                                   # numbers c0 + c1 alpha + c2 beta + c12 alpha beta
    def __init__(s, *c): s.c = c
    def __add__(s, o): return Mark(*[x + y for x, y in zip(s.c, o.c)])
    def __mul__(s, o): a, b = s.c, o.c; return Mark(a[0]*b[0], a[0]*b[1]+a[1]*b[0], a[0]*b[2]+a[2]*b[0], a[0]*b[3]+a[3]*b[0]+a[1]*b[2]+a[2]*b[1])
def packings(X, A):                                           # all families of pairwise disjoint supports, from the definition
    for r in range(len(A) + 1):
        for B in combinations(A, r):
            if sum(len(X[i]) for i in B) == len(set().union(*[X[i] for i in B])): yield B
def gas(X, a, A, one=Q(1), zero=Q(0)):
    t = zero
    for B in packings(X, A):
        w = one
        for i in B: w = w * a[i]
        t = t + w
    return t
free = lambda X, A, D: [i for i in A if not X[i] & D]
def roster(n, sites, big=3): return [frozenset(int(x) for x in rng.choice(sites, int(rng.integers(1, big + 1)), replace=False)) for _ in range(n)]
def log_series(X, act, deg):
    """log of the packing polynomial. act maps an occurrence type (kind, i) to its coefficient.
    Monomials are sorted tuples of types; at most one p, one q, or one b."""
    def good(m):
        k = Counter(t[0] for t in m); return len(m) <= deg and k["p"] <= 1 and k["q"] <= 1 and k["b"] <= 1 and not (k["b"] and (k["p"] or k["q"]))
    def mul(F, G):
        R = {}
        for m, c in F.items():
            for l, d in G.items():
                k = tuple(sorted(m + l))
                if good(k): R[k] = R.get(k, 0) + c * d
        return R
    kinds = {}
    for t in act: kinds.setdefault(t[1], []).append(t)
    Z1 = {}
    for B in packings(X, sorted(kinds)):
        if B:
            for ch in product(*[kinds[i] for i in B]):
                m = tuple(sorted(ch))
                if good(m): Z1[m] = Z1.get(m, 0) + math.prod(act[t] for t in ch)
    L, P = {}, {(): 1}
    for k in range(1, deg + 1):
        P = mul(P, Z1)
        for m, c in P.items(): L[m] = L.get(m, 0) + c * Q((-1) ** (k + 1), k)
    return L
def connected(X, m):
    left = list(m[1:]); reach = set(X[m[0][1]])
    while True:
        hit = [t for t in left if X[t[1]] & reach]
        if not hit: return not left
        for t in hit: reach |= X[t[1]]; left.remove(t)

def group_A():
    P4 = lambda k: 2 * k ** 4 + 16 * k ** 3 + 72 * k ** 2 + 208 * k + 300
    for k in range(200): ok("A1 telescoping polynomial P(k) - P(k+1)/2 = (1+k)^4", Q(P4(k)) - Q(P4(k + 1), 2) == (1 + k) ** 4 and P4(0) == 300)
    ok("A2 shell sum below 300, two shells need two maxima", sum((1 + k) ** 4 * E1 ** -k for k in range(200)) < 300 and 16 / E1 + 81 / E1 ** 2 > 81 / E1 ** 2 * 1.5)
    for sg in (.05, .3, 1., 2., 5.):
        C = sum((1 + k) ** 4 * math.exp(-sg * k / 2) for k in range(int(900 / sg))); ok("A3 C_sigma <= 24 (1 - e^(-sigma/2))^-5", C <= 24 * (1 - math.exp(-sg / 2)) ** -5)
    for w in range(1, 400): k = w // 4; ok("A4 bins of width four", 2 * k <= w / 2 and 1 + w <= 4 * (1 + k))
    for b, k in product(range(0, 6), range(0, 30)): ok("A5 anchors that hit a site", (2 * (2 * b + 1) * k + 1) <= (4 * b + 3) * (1 + k))
    for trial in range(60):                                   # exact identities, with repeated supports allowed
        n = int(rng.integers(2, 8)); X = roster(n, 6); A = list(range(n)); r = lambda: Q(int(rng.integers(-6, 7)), 7)
        a, p, q, b = ([r() for _ in A] for _ in range(4)); Z = gas(X, a, A)
        if Z == 0: continue
        full = gas(X, [Mark(a[i], p[i], q[i], b[i]) for i in A], A, Mark(Q(1), Q(0), Q(0), Q(0)), Mark(Q(0), Q(0), Q(0), Q(0))).c
        R = lambda D: gas(X, a, free(X, A, D)) / Z; ins = lambda c, S: sum((c[i] * gas(X, a, free(X, S, X[i])) for i in S), Q(0))
        ok("A6 marked coefficient is the insertion sum", full[0] == Z and full[1] == ins(p, A) and full[2] == ins(q, A) and ins(p, A) / Z == sum((p[j] * R(X[j]) for j in A), Q(0)))
        K = lambda D, E: (R(D | E) if not D & E else 0) - R(D) * R(E)
        ok("A7 mixed logarithm (4), transport plus birth", full[3] / Z - full[1] * full[2] / Z ** 2 == sum(b[j] * R(X[j]) for j in A) + sum(p[j] * q[i] * K(X[j], X[i]) for i in A for j in A))
        D = frozenset(int(x) for x in rng.choice(6, int(rng.integers(1, 4)), replace=False)); AD = free(X, A, D)
        ok("A8 change at a selected support", ins(q, AD) / Z - gas(X, a, AD) * ins(q, A) / Z ** 2 == sum((q[i] * K(D, X[i]) for i in A), Q(0)) and K(D, D) == -R(D) ** 2)
        for x in range(6): ok("A9 recursion at a site", Z == gas(X, a, free(X, A, frozenset([x]))) + sum((a[i] * gas(X, a, free(X, A, X[i])) for i in A if x in X[i]), Q(0)))
    for t in (Q(1, 3), Q(-2, 5), Q(4)):
        X = [frozenset([0, 1])]; Z = gas(X, [t], [0]); ok("A10 one bridge gives t/(1+t)^2", Q(1) / Z - (Q(1) / Z) ** 2 == t / (1 + t) ** 2)
    for L in range(2, 10):                                    # the interface test of REGULAR section 6
        g, pv, qv = Q(1, 9), Q(1, 50), Q(1, 7); X = [frozenset([x]) for x in range(L)] + [frozenset(range(L)), frozenset([1])]; A = list(range(L + 2)); z, o = Q(0), Q(1)
        c = gas(X, [Mark(-g, z, z, z)] * L + [Mark(z, pv, z, z), Mark(z, z, qv, z)], A, Mark(o, z, z, z), Mark(z, z, z, z)).c
        ok("A11 long mark against a short one", c[0] == (1 - g) ** L and c[3] / c[0] - c[1] * c[2] / c[0] ** 2 == -pv * qv * (1 - g) ** (-L - 1))
    lam = .5
    for trial in range(16):                                   # individual monomials with weights
        n = int(rng.integers(2, 5)); X = roster(n, 4, 2); cov = [int(rng.integers(1, 3)) for _ in X]; anchor = [min(x) for x in X]; u = float(rng.uniform(.3, 1)); H = 1 + 2 * u
        r = lambda: Q(int(rng.integers(-9, 10)) or 1, 10); c = {k: [r() for _ in X] for k in "apqb"}
        hit = lambda v: max(sum(abs(float(v[i])) * math.exp(lam * cov[i]) * H ** len(X[i]) for i in range(n) if x in X[i]) for x in range(4)); s = Q(u / 16 / hit(c["a"]) * .999999).limit_denominator(10 ** 9); c["a"] = [s * x for x in c["a"]]
        G = lambda v: max(sum(abs(float(v[i])) * math.exp((lam + 1.5) * cov[i]) for i in range(n) if anchor[i] == o) for o in set(anchor)); h = {k: hit(c[k]) for k in c}; g = {k: G(c[k]) for k in c}; deg = 5 if n < 4 else 4
        if any(H ** len(X[i]) > math.exp(1.5 * cov[i]) for i in range(n)): continue
        L = log_series(X, {(k, i): c[k][i] for k in c for i in range(n)}, deg); kind = lambda m: "".join(sorted(t[0] for t in m if t[0] != "a")); wt = lambda m: math.exp(lam * sum(cov[t[1]] for t in m)); size = lambda m: wt(m) * abs(float(L[m]))
        ok("A12 only connected monomials", all(L[m] == 0 or connected(X, m) for m in L) and any(L[m] != 0 and len(m) == deg for m in L))
        base = {m: [t for t in m if t[0] in "bp"] for m in L}
        for o in set(anchor):
            tot = sum(size(m) for m in L if kind(m) in ("b", "pq") and anchor[base[m][0][1]] == o); ok("A13 anchor bound (1)", tot <= g["b"] + 16 * h["q"] / u * g["p"], (tot, g, h)); ok("A14 one source", sum(size(m) for m in L if kind(m) == "p" and anchor[base[m][0][1]] == o) <= g["p"] * (1 + 1e-9))
        for x in range(4):
            touch = lambda m: any(x in X[t[1]] for t in m); ok("A15 exclusion cost (2) per site", sum(size(m) for m in L if kind(m) in ("b", "pq") and touch(m)) <= 2 * h["b"] + 128 / u * h["p"] * h["q"] and sum(size(m) for m in L if kind(m) == "" and touch(m)) <= h["a"] * (1 + 1e-9))
        D = frozenset([0, int(rng.integers(1, 4))]); L2 = log_series(X, {(k, i): c[k][i] for k in c for i in free(X, list(range(n)), D)}, deg); ok("A16 deletion removes the monomials that hit D, once", all(L[m] == L2.get(m, 0) for m in L if not any(X[t[1]] & D for t in m)) and all(m in L for m in L2))
        c2 = {k: [x * (1 + Q(int(rng.integers(-3, 3)), 10)) for x in c[k]] for k in c}; dl = {k: [x - y for x, y in zip(c2[k], c[k])] for k in c}
        if hit(c2["a"]) > u / 16: continue
        M2 = log_series(X, {(k, i): c2[k][i] for k in c2 for i in range(n)}, deg); gd = {k: G(dl[k]) for k in dl}; hd = {k: hit(dl[k]) for k in dl}; g2 = {k: G(c2[k]) for k in c2}; h2 = {k: hit(c2[k]) for k in c2}
        for o in set(anchor): ok("A17 changed coefficients (5)", sum(wt(m) * abs(float(M2.get(m, 0) - L[m])) for m in L if kind(m) in ("b", "pq") and anchor[base[m][0][1]] == o) <= gd["b"] + 16 / u * (gd["p"] * h["q"] + g2["p"] * hd["q"]) + hd["a"] * (16 / u * g2["b"] + 1024 / u ** 2 * g2["p"] * h2["q"]))
    # the bounds with their real constants, on intervals of a line
    for trial in range(40):
        S = 12; v = 2; u = 1 / (4 * v); X, cov, anc = [], [], []
        for x in range(S):
            for k in (1, 2):
                if x + 2 * k <= S and rng.random() < .55: X.append(frozenset(range(x, x + int(rng.integers(1, 2 * k + 1))))); cov.append(k); anc.append(x)
        n = len(X); A = list(range(n)); C = max(len({anc[i] for i in A if x in X[i] and cov[i] == k}) / (k + 1) ** 4 for x in range(S) for k in (1, 2)); H, K0 = 1 + 2 * u, 1 + u
        roots = lambda c, o: sum(abs(c[i]) * math.exp(2 * cov[i]) for i in A if anc[i] == o); gg = lambda c: max(roots(c, o) for o in set(anc)); hits = lambda c, w=0.: max(sum(abs(c[i]) * math.exp(w * cov[i]) * H ** len(X[i]) for i in A if x in X[i]) for x in range(S))
        a = rng.normal(size=n); a *= u / 16 / (300 * C * gg(a)); q = np.where([min(x) < 2 for x in X], rng.normal(size=n), 0.); p = np.where([max(x) > 9 for x in X], rng.normal(size=n), 0.)
        if not q.any() or not p.any(): continue
        a2 = a * min(1., .999 * u / 16 / hits(a, .5)) if trial % 2 else a * (.999 * u / 16 / hits(a, .5))        # also the largest budget the site form allows
        ok("A18 rooted budget controls hits", hits(a, .5) <= 300 * C * gg(a) * (1 + 1e-12))
        @lru_cache(None)
        def Z(D, w=0): return gas_float(X, a2, free(X, A, D))
        R = lambda D: Z(frozenset(D)) / Z(frozenset()); ker = lambda D, E: (R(D | E) if not D & E else 0.) - R(D) * R(E); Pp = sum(abs(p[j]) * math.exp(cov[j]) for j in A)
        for D in X[:4] + X[-3:]: ok("A19 exclusion ratio at most (1+u)^|D|", abs(R(D)) <= K0 ** len(D))
        r = np.arange(S) / 8.; sep = min(min(r[x] for x in X[j]) + cov[j] / 2 for j in A if p[j]); okq = all(max(r[x] for x in X[i]) <= cov[i] / 2 for i in A if q[i])
        ok("A20 profile hypotheses of the separated bound", okq and all(max(r[x] for x in X[i]) - min(r[x] for x in X[i]) <= cov[i] / 2 for i in A))
        double = sum(abs(p[j] * q[i] * ker(X[j], X[i])) for i in A for j in A); ok("A21 separated birth, absolute in both rosters", double <= 4800 * C / u * math.exp(-sep) * gg(q) * Pp)
        for j in A:
            if p[j]: s = min(r[x] for x in X[j]); ok("A22 separated insertion before the root counts", abs(sum(q[i] * ker(X[j], X[i]) for i in A)) <= math.exp(-s) * H ** len(X[j]) * hits(q, .5) * 16 / u)
        d = q * (u / 16 / hits(q)); Zq = lambda D: gas_float(X, a2 + d, free(X, A, frozenset(D)))
        for D in X[-5:]: rq = Zq(D) / Zq(()); ok("A23 change of the ratio, two radii", abs(rq - R(D)) <= .5 * (H ** len(D) - K0 ** len(D)) + 1e-15)
    for m in range(1, 40): ok("A24 polarization m^m/m! <= e^m", math.log(32 * m) * m - math.lgamma(m + 1) <= m * (math.log(32) + 1) + 1e-9)
    for trial in range(25):                                   # two square-zero directions
        n = 6; X = roster(n, 6, 2); A = list(range(n)); u = .9; H = 1 + 2 * u; hits = lambda c: max(sum(abs(c[i]) * H ** len(X[i]) for i in A if x in X[i]) for x in range(6)); a = rng.normal(size=n); a *= u / 16 / hits(a); p, q = rng.normal(size=(2, n))
        D = frozenset([0, 1]); m = lambda B: gas(X, [Mark(a[i], p[i], q[i], 0.) for i in A], B, Mark(1., 0., 0., 0.), Mark(0., 0., 0., 0.)).c; N, Z = m(free(X, A, D)), m(A); iz = [1 / Z[0], -Z[1] / Z[0] ** 2, -Z[2] / Z[0] ** 2, 2 * Z[1] * Z[2] / Z[0] ** 3 - Z[3] / Z[0] ** 2]; mix = (Mark(*N) * Mark(*iz)).c
        ok("A25 one and two marked directions", abs(mix[1]) <= 32 / u * hits(p) * (1 + u) ** 2 and abs(mix[3]) / 2 <= (32 * E1 / u) ** 2 * hits(p) * hits(q) * (1 + u) ** 2)
    for _ in range(50): f, c, x = rng.normal(size=3); ok("A26 masked extraction", near(x * f, c + x * (f - c) - (1 - x) * c))
def gas_float(X, a, A):
    if not A: return 1.
    i, rest = A[0], A[1:]; return gas_float(X, a, rest) + (a[i] * gas_float(X, a, [j for j in rest if not X[j] & X[i]]) if a[i] else 0.)

# ================================================================ B: periods, cuts, delay
def reflect(x, axis, r, m):                                   # keep slabs r..r+m-1 and mirror them; and the other half
    x = np.roll(x, -r, axis); a = np.take(x, range(m), axis); c = np.take(x, range(m, 2 * m), axis); f = lambda h: np.flip(h, axis)
    return np.roll(np.concatenate([a, f(a)], axis), r, axis), np.roll(np.concatenate([f(c), c], axis), r, axis)
def reading(shape, f, J):                                     # ferromagnet on the torus of tiles, one insertion f per marked tile
    N = math.prod(shape); idx = np.arange(N).reshape(shape); st = np.arange(2 ** N); s = [1 - 2 * ((st >> t) & 1).astype(np.int8) for t in range(N)]; e = np.zeros(2 ** N)
    for ax in range(len(shape)):
        for t, w in zip(idx.ravel(), np.roll(idx, -1, ax).ravel()): e += J * s[t] * s[w]
    w = np.exp(e - e.max()); w /= w.sum(); A = w.reshape((2,) * N)       # axis k is bit N-1-k
    M = np.array([[1, 1], [f[0], f[1]]])
    for k in range(N): A = np.moveaxis(np.tensordot(M, A, (1, k)), 0, k)
    return np.abs(A.reshape(-1)), idx
def group_B():
    for B, C, m, d, n in product((1, 2), (1, 2), (1, 2, 5), (1, 3, 9), range(4)):
        p = d * m; r = C * (1 + n); hit = [x for x in range(p) if any(abs((x + k * p) / m) <= B + r + 1e-12 for k in range(-40, 41))]; ok("B1 periodic root count", len(hit) <= min(p, 2 * (B + C) * m * (1 + n) + 1) and len(hit) ** 4 <= (2 * (B + C) + 1) ** 4 * m ** 4 * (1 + n) ** 4)
    for n in range(400): ok("B2 (1+n)^8 e^(-2n) <= 8^8 e^(-n)", 8 * math.log1p(n) - n <= 8 * math.log(8) and 1 + n <= 8 * math.exp(n / 8))
    ok("B3 scalar exponent and degree factor", 4 - Q(36, 10) - Q(4, 5) - Q(1, 25) == Q(-11, 25) and Q(3 ** 4, 4) == Q(81, 4) and max((1 + k) ** 4 * .5 ** k for k in range(99)) < 45)
    for L, t in product((3, 9, 27), range(5)): x = L ** (-11 / 25); ok("B4 scalar tail", near(sum(x ** s for s in range(t, 4000)), x ** t / (1 - x)))
    for _ in range(2000):                                     # two lifts of one root
        p, m, C = int(rng.integers(3, 60)), int(rng.integers(1, 9)), int(rng.integers(1, 4)); R = rng.uniform(1, 30); n = int(rng.integers(0, 30)); x = int(rng.integers(0, p)); i, j = rng.integers(-3, 4, 2); y, z = ((x + k * p) / m + rng.uniform(-1, 1) * C * (1 + n) / R for k in (i, j)); gap = min(abs(y - z - k * p / m) for k in range(-9, 10)); ok("B5 separated pair needs a large cover", n >= gap * R / (2 * C) - 1 - 1e-9)
    for L, G, a, mu in ((3, 5., .2, 3 ** .95), (9, 0., .1, 9 ** .95), (3, 1e4, .01, 3 ** .95)):
        T = [math.exp(min(700, s * math.log(L ** 4 * G) - a * mu ** s)) if G else float(s == 0) * math.exp(-a) for s in range(60)]; ok("B6 scale sum converges", all(T[s + 1] <= T[s] / 2 or T[s] == 0 for s in range(20, 59)) and all(not G or T[s] == 0 or T[s] > 1e300 or T[s + 1] == 0 or near(T[s + 1] / T[s], L ** 4 * G * math.exp(-a * (mu - 1) * mu ** s), 1e-6) for s in range(20)))
    for m in (1, 2, 3, 4):                                    # runs of marked words on an even circle
        for w in product(range(2 if m > 3 else 3), repeat=2 * m):
            if len(set(w)) == 1: continue
            for r in range(2 * m):
                if w[r] == w[r - 1]: continue
                k = next(k for k in range(1, 2 * m) if w[(r + k) % (2 * m)] != w[r]); y, z = reflect(np.array(w), 0, r, m); best = max(len(g) for g in runs(y) if g[0] == w[r]); ok("B7 a run grows to 2 min(k, m)", best >= 2 * min(k, m) > k and near(2 * sum(x == 0 for x in w), (y == 0).sum() + (z == 0).sum()))
    for shape, f, J in (((2,) * 4, (1.3, -.4), .11), ((2,) * 4, (.2, 1.), .4), ((2,) * 4, (1., -1.), .2), ((4, 4), (1.1, -.7), .3), ((4, 4), (.9, .05), .6), ((4, 4), (1.7, -1.5), .15)):
        h, idx = reading(shape, f, J); N = idx.size; m = shape[0] // 2; st = np.arange(2 ** N); bits = ((st[:, None] >> np.arange(N)) & 1).astype(np.int64); cnt = bits.sum(1); ok("B8 empty reading is one", near(h[0], 1.))
        for ax in range(len(shape)):
            for r in range(m):
                y, z = (bits[:, q.ravel()] @ (1 << np.arange(N)) for q in reflect(idx, ax, r, m)); ok("B9 elementary cut inequality and count", np.all(h ** 2 <= h[y] * h[z] * (1 + 1e-9) + 1e-24) and np.all(2 * cnt == cnt[y] + cnt[z]))
        for size in (1., 4.):                                 # insertions scaled so that the full mask reads 1 or 4
            g = h * (size / h[-1]) ** (cnt / N); ok("B10 four-axis bound h <= F^(n/M), every mask", np.all(g <= size ** (cnt / N) * (1 + 1e-9)) and (g / size ** (cnt / N))[1:-1].max() > .5)
        h = g
        for eta in (1e-3, .5, 3.):                            # physical reading at distance at most eta
            phys = np.maximum(0, h - eta * rng.uniform(0, 1, h.shape)); C = math.log(max(1., phys.max())) / N; ok("B11 return to the physical reading", np.all(phys <= eta + np.exp((C + eta / N) * cnt) * (1 + 1e-12)) and phys[1] <= eta + (math.exp(C * N) + eta) ** (1 / N) * (1 + 1e-12))
    for L, ly in product((2., 3., 9., 27.), (1., 2., 10., 1e3, 1e8, 1e30, 1e200)):
        t = max(0, math.floor(math.log(ly) / (8 * math.log(L)))); ok("B12 birth level", t + 1 <= L ** (4 * t) and L ** (8 * t) <= ly * (1 + 1e-9))
        for _ in range(10): J, a, l, w = rng.exponential(3, 4); ok("B13 delay budget", J * (a + t * l) * L ** (4 * t) + w + t * math.log(2) <= (J * (a + l) + w + math.log(2)) * ly * (1 + 1e-9))
    for A_, w, N, t in ((3., 2., 40, 3), (0., 0., 5, 5), (7., 1., 20, 4)):
        if A_ + w <= (N - t) * math.log(2): ok("B14 comparison delay", .5 ** (N - t) * math.exp(A_) <= math.exp(-w))
    for n0, d, b, L, s in product((1, 4), (3, 27), (1, 3), (3, 9), range(4)): ok("B15 tile exponent is free of the period", Q(d * n0 * L ** s) ** 4 / Q(n0 * d, b) ** 4 == (b * L ** s) ** 4)
    for _ in range(200):                                      # separately normalized densities
        n = 30; rho = rng.dirichlet(np.ones(n)); om = cvec(4); om /= np.linalg.norm(om); f = cvec(n, 4); f += om * rng.uniform(0, 4); s = lambda F: ((F @ om.conj()) * rho).sum(); f = f * np.conj(s(f)) / abs(s(f)); df = s(f).real; g = cvec(n, 4); g *= rng.uniform(0, .5) * df / np.linalg.norm(g, axis=1).max(); g -= 1j * (s(f + g).imag) * om; De = np.linalg.norm(g, axis=1).max(); dg = s(f + g)
        if De > df / 2: continue
        U = np.linalg.norm(f, axis=1).max(); ok("B16 division of the two heat densities", abs(dg.imag) < 1e-9 and abs(dg - df) <= De + 1e-12 and np.linalg.norm((f + g) / dg.real - f / df, axis=1).max() <= 2 * De / df * (1 + U / df) + 1e-12)
    for U in (2., 5., 40.):                                   # a case of equality: d = 1, change -1/2 everywhere
        f = np.array([-U, (1 + .01 * U) / .99]); g = -.5; ok("B20 the factor 2 (1 + U/d) of the division is attained", near([.01, .99] @ f, 1) and near(abs((f + g) / ([.01, .99] @ (f + g)) - f).max(), 2 * .5 * (1 + U)))
    for _ in range(200):                                      # change density, kernel and rows one after the other
        n, k = 5, 3; con = lambda: (lambda M: M / max(1., nrm(M)))(cvec(n, n)); A1 = [con() for _ in range(k)]; A2 = [a + (con() - a) * .1 for a in A1]; xi = max(nrm(a - b) for a, b in zip(A1, A2)); K1 = rng.dirichlet(np.ones(n), n); K2 = .9 * K1 + .1 * rng.dirichlet(np.ones(n), n); v = np.abs(K1 - K2).sum(1).max(); D1 = cvec(n, n); D2 = D1 + .1 * cvec(n, n); fro = lambda M: np.linalg.norm(M, axis=1).max(); U = max(fro(D1), fro(D2)); De = fro(D1 - D2)
        P_ = con(); val = lambda D, K, A: max(np.linalg.norm(sum(K[i, x] * (D[x] @ P_ @ A[0] @ A[1] @ A[2]) for x in range(n))) for i in range(n)); dif = max(np.linalg.norm(sum(K1[i, x] * (D1[x] @ P_ @ A1[0] @ A1[1] @ A1[2]) - K2[i, x] * (D2[x] @ P_ @ A2[0] @ A2[1] @ A2[2]) for x in range(n))) for i in range(n)); ok("B17 joint insertion bound", dif <= De + U * (v + k * xi) + 1e-12)
    for k in range(1, 60): ok("B18 selected coefficient and degree sum", k * math.log(k) - math.lgamma(k + 1) <= k and k * math.log(8 * k / (16 * E1)) - math.lgamma(k + 1) <= -k * math.log(2) + 1e-12 and (8 * 2) ** 2 == 256)
    for C, L, s in product((1., 7., 1e5), (3, 9), range(3)): t = 1 + s + math.ceil(40 * math.log(max(1, C), L)); ok("B19 microscopic return", C * L ** (-(t - 1 - s) / 20) <= L ** (-(t - 1 - s) / 40) * (1 + 1e-9))
def runs(y):
    y = list(y); n = len(y)
    if len(set(y)) == 1: return [y]
    r = next(i for i in range(n) if y[i] != y[i - 1]); y = y[r:] + y[:r]; out = [[y[0]]]
    for a, b in zip(y, y[1:]): out[-1].append(b) if a == b else out.append([b])
    return out

# ================================================================ C: the integrated divisor
def group_C():
    gx, gw = np.polynomial.legendre.leggauss(4000); z = (gx + 1) / 16; w = gw / 16; ring = np.exp(2j * np.pi * np.arange(720) / 720)
    for trial in range(120):                                  # D = P(z) conj P(conj z), nonnegative on the axis
        n = int(rng.integers(0, 7)); a = rng.uniform(-1.3, 1.3, n) + 1j * rng.normal(size=n) * rng.choice([1e-3, .05, .5]); V = float(rng.choice([1, 3, 20])); amp = math.exp(rng.normal()); D = lambda x: amp * np.prod([(x - c) * (x - np.conj(c)) for c in a] or [np.ones_like(x)], axis=0)
        ys = np.linspace(-1 / 8, 1 / 8, 401); y = ys[np.argmax(D(ys).real)]; M = max(0., math.log(abs(D(ring)).max() * 1.001) / V); A_ = max(0., -math.log(D(np.array(y)).real) / V)
        if M + A_ == 0: continue
        tau = math.log(1.5) / (2 * (M + A_)); zs = np.array([c for c in np.r_[a, a.conj()] if abs(c - y) <= .5]); q = len(zs); val = np.exp(tau * (M - np.log(np.maximum(D(z).real, 1e-300)) / V)); lead = math.exp(3 * tau * (M + A_))
        ok("C1 exponential moment of the deficit (1)", (val * w).sum() <= lead * (1 / 8 + 4 * math.sqrt(2)))
        major = lead * (np.sqrt(2 / np.abs(z[:, None] - zs.real[None])).mean(1) if q else 1); ok("C2 pointwise majorant and number of zeros", np.all(val <= major * (1 + 1e-9)) and q * math.log(1.5) <= (M + A_) * V + 1e-9)
        for c in zs:
            r = .75; B = lambda x: r * (x - c) / (r * r - np.conj(c - y) * (x - y)); ok("C3 factor: 2/3 at the center, modulus one on the circle, 2/|z - Re a| on the interval", abs(B(y)) <= 2 / 3 + 1e-12 and near(abs(B(y + r * ring)), 1.) and np.all(1 / abs(B(z)) <= 2 / abs(z - c.real) * (1 + 1e-9)) and np.all(abs(z - c.real) <= 2))
    ok("C4 integral of sqrt(2/|x|) on [-1, 1]", near(2 * math.sqrt(2) * 2, 4 * math.sqrt(2)))
    for _ in range(50):
        B = rng.exponential(3, (12, 15)); tau = rng.uniform(.1, 2); i, N = np.meshgrid(range(12), range(1, 16), indexing="ij"); S = (np.exp(tau * B) / ((i + 1) ** 2 * (N + 1) ** 2)).sum(); ok("C5 one constant for every depth (2)", np.all(B <= math.log(1 + S) / tau + 2 / tau * (np.log(i + 1) + np.log(N + 1)))); pi = rng.dirichlet(np.ones(15)); H = (pi * np.exp(tau * B[0])).sum(); sg = rng.uniform(.05, .9); ok("C6 sampled depths by Markov", pi[B[0] > math.log(H / sg) / tau].sum() <= sg + 1e-12)
    for L, s in product((2, 3, 9), range(1, 7)): ok("C7 lower steps cost 1/(L^4 - 1)", sum(Q(L ** (4 * l), L ** (4 * s)) for l in range(s)) < Q(1, L ** 4 - 1))
    maj = lambda W: math.exp(W[0]) * (W[3] + W[1] * W[2])
    for trial in range(300):                                  # mixed coefficient of exponential times packing, constrained and packing-dependent
        n = int(rng.integers(0, 6)); K = rng.exponential(.5, (n, 4)); sub = [F for r in range(n + 1) for F in combinations(range(n), r)]; sup = rng.exponential(.7, 4); tot = 0.
        for F in sub:
            if rng.random() < .3: continue
            R = sup * rng.uniform(0, 1, 4); e = Mark(math.exp(R[0]), math.exp(R[0]) * R[1], math.exp(R[0]) * R[2], math.exp(R[0]) * (R[3] + R[1] * R[2]))
            for i in F: e = e * Mark(*K[i])
            tot += e.c[3] * rng.uniform(-1, 1) if trial % 2 else e.c[3]
        W = sup + K.sum(0); ok("C8 degree-two majorant (3), also when the exponent depends on the packing", abs(tot) <= maj(W) * (1 + 1e-12))
    for _ in range(20):                                       # the exponential series alone
        W = rng.exponential(.7, 4); e, t = Mark(0., 0., 0., 0.), Mark(1., 0., 0., 0.)
        for k in range(1, 60): e = e + t; t = t * Mark(*(W / k))
        ok("C9 the bound (3) is attained by the regular exponential", near(e.c[3], maj(W)))
    for _ in range(200):
        n = 5; h0, h12 = cvec(n), cvec(n); R = np.linalg.norm(h0) * rng.uniform(1, 2) * (rng.random() > .1) or 1.; h0 = h0 * min(1., R / np.linalg.norm(h0)) * (rng.random() > .1); k = np.r_[h0, math.sqrt(max(0., R * R - np.vdot(h0, h0).real))]; A = np.outer(np.r_[h12, 0], k.conj()) / R ** 2; ok("C10 vector bound as an operator bound", near(A @ k, np.r_[h12, 0]) and nrm(A) <= np.linalg.norm(h12) / R * (1 + 1e-9))
    for _ in range(200):                                      # quotient estimate
        n, V, M, b = 20, 2., rng.uniform(0, 1), rng.uniform(0, 1); nu = rng.dirichlet(np.ones(n)); om = np.eye(4)[0]; ket = cvec(n, 4); ket[:, 0] += 2; ket *= math.exp(M * V) / np.linalg.norm(ket, axis=1).max(); D = (nu * ket[:, 0]).sum(); eps, Ps, Ks = rng.uniform(0, 1, 3); op = cvec(n, 4); op *= Ps * eps * math.exp(M * V) / np.linalg.norm(op, axis=1).max(); S = Ks * eps * np.exp(1j * rng.uniform(0, 6)); J = S * D + (nu * op[:, 0]).sum()
        b = max(b, M - math.log(2 * abs(D)) / V); ok("C11 selected quotient (4)", abs(J / D) <= (Ks + 2 * Ps * math.exp(b * V)) * eps * (1 + 1e-9))
    x = (np.polynomial.legendre.leggauss(200)[0] + 1) * np.pi / 2; wx = np.polynomial.legendre.leggauss(200)[1] * np.pi / 2 * 2 / np.pi * np.sin(x) ** 2
    for th in (0., .1, 1., 5., 20.):
        Zt = (wx * np.exp(-th * (1 - np.cos(x)))).sum(); ok("C12 sampler density between e^(-2 theta) and e^(2 theta)", math.exp(-2 * th) <= Zt <= 1 + 1e-12 and 1 / Zt <= math.exp(2 * th) and math.exp(-2 * th) / Zt >= math.exp(-2 * th) * (1 - 1e-12))
    for _ in range(100):                                      # mixture over predictors, conditional density of a subset of bonds
        n, m, th = 3, 6, rng.uniform(0, 1); k = np.exp(rng.uniform(-2 * th, 2 * th, (m, n, 4))); mu = rng.dirichlet(np.ones(m)); lik = mu * k[:, 2, int(rng.integers(4))]; mu2 = lik / lik.sum(); dens = np.einsum("a,ai,aj->ij", mu2, k[:, 0], k[:, 1]); ok("C13 conditional density of two bonds", dens.min() >= math.exp(-4 * th) - 1e-12 and dens.max() <= math.exp(4 * th) + 1e-12)
    for xi, j in product((0., 1., 1.9), range(3)):
        T = [sum((1 + n) ** (8 + 2 * j) * math.exp((xi - 2) * n) for n in range(N)) for N in (1500, 3000)]; ok("C14 tails with local growth below two", near(T[0], T[1], 1e-6)); n, k = rng.integers(0, 30, 2); ok("C15 larger of two shells", (1 + max(n, k)) ** j <= (1 + n) ** j * (1 + k) ** j and max(n, k) <= n + k)
    for _ in range(100):                                      # finitely many onsets on one diagonal
        a = rng.integers(0, 30, 12); j = [k + int(a[:k + 1].sum()) for k in range(12)]; ok("C16 diagonal choice of depths", all(y > x for x, y in zip(j, j[1:])) and all(j[k] >= a[i] for k in range(12) for i in range(k + 1)))

# ================================================================ D: two trees in a Wick determinant
@lru_cache(None)
def subsets(V): return [A for r in range(1, V + 1) for A in combinations(range(V), r)]
@lru_cache(None)
def inside(V, F): return {A: sum(u in A and v in A for u, v in F) for A in subsets(V)}
def sparse(V, F): return all(c <= 2 * len(A) - 2 for A, c in inside(V, tuple(sorted(F))).items())
@lru_cache(None)
def blocks(V, F):                                             # block number of each vertex in the tight partition of a sorted edge tuple
    lab = [frozenset([x]) for x in range(V)]
    for A, c in inside(V, F).items():
        if c == 2 * len(A) - 2:
            for x in A: lab[x] = lab[x] | frozenset(A)
    return tuple(min(s) for s in lab), lab
cross = lambda V, G, A: sum((u in A) != (v in A) for u, v in G)
def primitive(V, G, a, b): return all(cross(V, G, A) + (a in A) + (b in A) >= 4 for A in subsets(V) if len(A) < V)
def tree(V, T):
    s = {0}
    for _ in range(V): s |= {x for e in T for x in e if s & set(e)}
    return len(s) == V and len(T) == V - 1
def sign(p): p = list(p); return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))
def critical(V, B, a, b): return [set(A) for A in subsets(V) if len(A) < V and a not in A and b not in A and cross(V, B, A) == 2]
def slots(rows, cols, a, b):                                  # occurrence of each remaining row and column
    r = [i for i, k in enumerate(rows) for _ in range(k)]; c = [i for i, k in enumerate(cols) for _ in range(k)]; r.remove(a); c.remove(b); return r, c
CASES = [((2, 2), (2, 2), 0, 0), ((2, 2), (2, 2), 0, 1), ((3, 2), (3, 2), 0, 1), ((3, 1), (1, 3), 0, 1), ((3, 3), (3, 3), 0, 0), ((3, 3), (3, 3), 1, 0), ((2, 4), (4, 2), 1, 0), ((2, 2, 2), (2, 2, 2), 0, 0), ((2, 2, 2), (2, 2, 2), 0, 2), ((3, 1, 2), (1, 3, 2), 0, 1), ((3, 2, 2), (3, 2, 2), 0, 1), ((3, 2, 2), (3, 2, 2), 0, 0)]
def extraction_sum(V, r, c, a, b, C):                         # formula (4), all ordered sparse partial matchings
    m, k = len(r), 2 * V - 2; x, w = np.polynomial.legendre.leggauss((m + 1) // 2 + 1); x, w = (x + 1) / 2, w / 2; T = np.array(list(product(x, repeat=k)), float).reshape(len(x) ** k, k); W = np.array([math.prod(p) for p in product(w, repeat=k)]) * np.prod([T[:, i] ** (k - i - 1) for i in range(k)] or [np.ones(len(T))], axis=0); L = max(np.linalg.norm(C, axis=0).max(), np.linalg.norm(C, axis=1).max()); total = 0j; count = 0
    def go(ch, F, parts):
        nonlocal total, count
        if len(ch) == k:
            R = [i for i in range(m) if i not in {e[0] for e in ch}]; K = [j for j in range(m) if j not in {e[1] for e in ch}]; full = dict((j, i) for i, j in ch); full.update(zip(K, R)); eps = sign([full[j] for j in range(m)]); cuts = critical(V, F, a, b)
            M = np.array([[C[i, j] * np.prod([T[:, s] if p[r[i]] != p[c[j]] else np.ones(len(T)) for s, p in enumerate(parts)] or [np.ones(len(T))], axis=0) for j in K] for i in R]).reshape(len(R), len(K), -1).transpose(2, 0, 1); S = 0.
            for n in range(len(cuts) + 1):
                for D in combinations(cuts, n):
                    keep = np.array([[all((r[i] in A) == (c[j] in A) for A in D) for j in K] for i in R]).reshape(len(R), len(K)); d = np.linalg.det(M * keep) if K else np.ones(len(T))
                    if count % 97 == 0: ok("D5 masked and damped minors obey the Gram bound", np.all(np.abs(d) <= L ** len(K) * (1 + 1e-9)))
                    S = S + (-1) ** n * d
            if count % 41 == 0:
                e = list(F); ok("D3 a full sparse set is two disjoint trees with at most V-1 critical cuts", len(cuts) <= V - 1 and any(tree(V, [e[i] for i in s]) and tree(V, [e[i] for i in range(k) if i not in s]) and all(cross(V, [e[i] for i in s], A) == 1 for A in cuts) for s in combinations(range(k), V - 1)))
            count += 1; total += eps * math.prod(C[i, j] for i, j in ch) * (W * S).sum(); return
        p = blocks(V, F)[0]
        for i in range(m):
            for j in range(m):
                if all(i != e[0] and j != e[1] for e in ch) and p[r[i]] != p[c[j]]: go(ch + [(i, j)], tuple(sorted(F + ((r[i], c[j]),))), parts + [p])
    go([], (), []); return total, count

def group_D():
    for V in (2, 3, 4):                                       # tight sets and the insertion rule
        E = [(u, v) for u in range(V) for v in range(u + 1, V)]
        for _ in range(60):
            F = ()
            while len(F) < 2 * V - 2:
                p, lab = blocks(V, F); ok("D1 tight sets partition the vertices", all(p[x] == p[y] for x in range(V) for y in lab[x]) and all(inside(V, F)[tuple(sorted(s))] == 2 * len(s) - 2 for s in lab))
                for e in E: ok("D2 an edge may be added iff it joins two blocks", sparse(V, F + (e,)) == (p[e[0]] != p[e[1]]))
                e = E[int(rng.integers(len(E)))]; F = tuple(sorted(F + (e,))) if p[e[0]] != p[e[1]] else F
    for rows, cols, a, b in CASES + [((2,) * 4, (2,) * 4, 0, 1), ((2,) * 4, (2,) * 4, 0, 0)]:
        V = len(rows); r, c = slots(rows, cols, a, b); m, k = len(r), 2 * V - 2; perms = list(permutations(range(m))); perms = [perms[int(i)] for i in rng.integers(0, len(perms), 250)] if m > 6 else perms; seen = 0
        for s in perms:                                       # s[j] is the row paired with column j
            G = [(r[s[j]], c[j]) for j in range(m)]; aug = [cross(V, G, A) + ((a in A) != (b in A)) for A in subsets(V) if len(A) < V]; ok("D4 even cuts, and the two forms of the cut test", all(x % 2 == 0 for x in aug) and primitive(V, G, a, b) == all(x >= 4 for x in aug))
            if not primitive(V, G, a, b): continue
            seen += 1
            if seen > 60: continue
            @lru_cache(None)
            def mass(F, k=k):                                 # total probability of the random extraction from the set F of used edges
                if len(F) == k: return Q(1)
                p = blocks(V, tuple(sorted(G[i] for i in F)))[0]; el = [i for i in range(m) if i not in F and p[G[i][0]] != p[G[i][1]]]; return sum(mass(F | {i}) for i in el) / Q(len(el)) if el else Q(0)
            ok("D6 the extraction never stops early, total weight one", mass(frozenset()) == 1)
            if V > 2 and seen <= 25:                          # one differentiated pair is set aside
                for z in range(m):
                    for _ in range(4):
                        F = frozenset()
                        while len(F) < k:
                            p = blocks(V, tuple(sorted(G[i] for i in F)))[0]; el = [i for i in range(m) if i not in F and i != z and p[G[i][0]] != p[G[i][1]]]; ok("D7 extraction with one pair excluded", len(el) > 0); F = F | {el[int(rng.integers(len(el)))]}
        if m <= 6:                                            # cases without a passing matching must give zero
            C = cvec(m, m); want = sum(sign(s) * math.prod(C[s[j], j] for j in range(m)) for s in perms if primitive(V, [(r[s[j]], c[j]) for j in range(m)], a, b)); got, n = extraction_sum(V, r, c, a, b, C); ok("D8 signed extraction formula (4)", near(got, want, 1e-8) and (abs(want) > 1e-6) == (seen > 0) and n > 0, (rows, cols, got, want))
    C = cvec(3, 3); ok("D9 one occurrence gives the full determinant", near(extraction_sum(1, [0] * 3, [0] * 3, 0, 0, C)[0], np.linalg.det(C)))
    for n in range(1, 4):                                     # two directed cycles
        V = n + 1; tours = []
        for p in permutations(range(1, V)): o = (0,) + p; tours.append({o[i]: o[(i + 1) % V] for i in range(V)})
        got = set()
        for R in tours:
            for S in tours: G = [(x, R[x]) for x in range(1, V)] + [(x, S[x]) for x in range(V)]; ok("D10 two cycles pass the cut test", primitive(V, G, 0, R[0]) and len(G) == 2 * V - 1); got.add((tuple(sorted(R.items())), tuple(sorted(S.items()))))
        ok("D11 (n!)^2 different matchings", len(got) == factorial(n) ** 2)
    for n in range(0, 80):
        V = n + 1; ok("D12 factorial envelopes", 2 ** n * factorial(2 * n) * V ** 2 <= 8 ** n * factorial(V) ** 2 and factorial(n) * (n + 1) ** n <= factorial(2 * n) <= 4 ** n * factorial(n) ** 2 and 4 ** V * factorial(V) >= V ** V)
        ok("D13 exponents of the two lower tests", Q(V - 1) - Q(3 * (2 * V - 1), 4) == -Q(V, 2) - Q(1, 4) and n - n - Q(1, 2) == Q(-1, 2) and (V % 2 or factorial(V // 2) * factorial(V // 2 - 1) * 2 ** V >= 2 * factorial(V - 1)))
    for V in range(2, 9):
        for m in range(2 * V - 1, 40): k, D = 2 * V - 2, 2 * m + 2; ok("D14 degree reserve", D * D <= 2 ** D and D * D * comb(m, k) ** 2 * 2 ** D <= 8 ** D)
    ok("D15 sum of (d+1) 2^-d from four on", sum(Q(d + 1, 2 ** d) for d in range(4, 200)) < Q(3, 4) < sum(Q(d + 1, 2 ** d) for d in range(4, 200)) + Q(1, 10 ** 9) and near(6 / 16 * 2, .75))
    for _ in range(30):                                       # the two-site example
        xA, xB, yA, yB, u, v = [Q(int(t), 3) for t in rng.integers(1, 9, 6)]; ZAB = lambda x: x * xB * (yA * yB - u * v); lin = lambda x: (x * yA, xB * yB); mixed = lambda x: ZAB(x) - lin(x)[0] * lin(x)[1]; ok("D16 logarithm at two sites", mixed(xA + 1) - mixed(xA) == -xB * u * v)
    spec = [("r", 0), ("s", 0), ("r", 1), ("s", 1)]; r = c = [1, 2, 3]; site = [q[1] for q in spec]
    ok("D17 the primitive coefficient of that entry is empty", not any(primitive(2, [(site[r[s[j]]], site[c[j]]) for j in range(3)], 0, 0) and all(spec[r[s[j]]][0] == spec[c[j]][0] for j in range(3)) for s in permutations(range(3))))
    for trial in range(6):                                    # placements with distinct slots, DISTINCT section 2
        S, V, d = 7, 3, 4; n = V - 1; D = V * d; A = rng.uniform(0, 1, (S, S)) ** 3; A = np.maximum(A, A.T); A[A < 2 ** -9] = 0; sh = np.where(A > 0, np.floor(-np.log2(np.maximum(A, 1e-9)) / 3), -1).astype(int); B = max(1., max((sh[x] == s).sum() / 16 ** s for x in range(S) for s in range(3))); K = max((A[x] >= A[x, y]).sum() * A[x, y] ** (4 / 3) for x in range(S) for y in range(S) if A[x, y] > 0)
        lab = [tuple(int(z) for z in rng.choice(S, d, replace=False)) for _ in range(9)]; w = rng.exponential(1, 9); eta = max(sum(w[l] for l in range(9) if z in lab[l]) for z in range(S)); cap = 2; root = lab[0][0]; tot, mass = 0., Counter()
        for z in product(range(9), repeat=V):
            if lab[z[0]][0] != root or max(Counter(s for l in z for s in lab[l]).values()) > cap: continue
            W = math.prod(w[l] for l in z); N = Counter(); Z = 0.
            for par in ((0, 0), (0, 1), (2, 0)):              # parents of occurrences 1 and 2 in the trees towards 0
                e = [[(sh[x, y], A[x, y]) for x in lab[z[i + 1]] for y in lab[z[par[i]]] if A[x, y] > 0] for i in range(2)]; Z += sum(p[1] for p in e[0]) * sum(p[1] for p in e[1])
                for p in e[0]:
                    for q in e[1]: N[(p[0], q[0])] += 1
            for s, v in N.items(): ok("D18 trees at one placement", v <= math.prod(d * min(D, cap * B * 16 ** t) for t in s)); mass[s] += W * v
            tot += W * Z * Z
        for s, v in mass.items(): ok("D19 trees after summing placements", v <= eta ** V * D ** n * math.prod(B * 16 ** t for t in s) * (1 + 1e-9))
        ok("D20 squared tree sum (7) and its second constant", tot <= eta ** V * D ** (1.5 * n) * d ** n * min((36 * B * cap * B) ** n, (7 * K * (1 + 3 * cap * K)) ** n))
    for D, Bp in product((8, 12, 50, 1000, 10 ** 6), (1, 2, 7)):
        h = next(h for h in range(99) if D <= 16 ** h); ok("D21 dyadic sum without a logarithm", sum(2. ** -j * math.sqrt(min(D, Bp * 16. ** j)) for j in range(80)) <= 3 * math.sqrt(Bp) * 2 ** h <= 6 * math.sqrt(Bp) * D ** .25 * (1 + 1e-12)); t = D ** -.75
        ok("D22 constants 1+3bK and 7K", near(D * t, D ** .25) and 3 * (t ** (-1 / 3) - 1) <= 3 * D ** .25 and near(t * t ** (-4 / 3) + 3 * t ** (-1 / 3) + 2 * 1.5 * t ** (2 / 3) / t, 7 * D ** .25))
    for V in range(1, 40): p = 1.5 * (V - 1) + 2; ok("D23 power of D", p == 1.5 * V + .5 and all(-rho * D / 2 + p * math.log(D) <= p * math.log(2 * p / (E1 * rho)) + 1e-9 for rho in (.1, 1.) for D in (4 * V, 40 * V, 400 * V)))
    for _ in range(60):                                       # the average norm of a weak 4/3 sequence
        n = 40; f = rng.exponential(1, n) ** 3; nu = lambda f: (np.cumsum(np.sort(np.abs(f))[::-1]) / np.arange(1, len(f) + 1) ** .25).max(); wk = max((np.sort(f)[::-1][j] * (j + 1) ** .75) for j in range(n)); M = rng.normal(size=(n, n)); mm = max(abs(M).sum(0).max(), abs(M).sum(1).max()); ok("D24 the norm nu", wk <= nu(f) <= 4 * wk and nu(M @ f) <= mm * nu(f) * (1 + 1e-12))
    for _ in range(60):                                       # oblique projections with readings P and P + P_E
        n, p, e = 9, 4, 2; P = np.diag([1.] * p + [0.] * (n - p)); PE = np.diag([0.] * p + [1.] * e + [0.] * (n - p - e)); out = []
        for F, rk in ((P, p), (P + PE, p + e)): X = cvec(n, rk); Y = X @ np.linalg.inv((F @ X)[:rk]); q = np.linalg.qr(X)[0]; out.append((Y @ np.eye(n)[:rk], q @ q.conj().T))
        (Q0, W0), (Q1, W1) = out; ok("D25 column identity", near(Q0 @ Q1, Q0) and near(Q1 - Q0, (np.eye(n) - Q0) @ (W1 - W0) @ Q1, 1e-7)); w = Q1.conj().T; ok("D26 row identity", near(P @ w, Q0.conj().T @ (W1 - W1 @ PE @ w - (W1 - W0) @ P @ w), 1e-7))
    x, wx = np.polynomial.legendre.leggauss(400); th = (x + 1) * np.pi / 2; wt = wx * np.pi / 2; pp = (x + 1) * 5; wp = wx * 5; J1 = lambda s: np.array([(wt * np.cos(th - t * np.sin(th))).sum() / np.pi for t in s])
    for r in (.5, 1., 2., 4., 6.):
        ok("D27 transform of the flat pole", near((wp * np.exp(-pp ** 2) * J1(pp * r)).sum() / (4 * np.pi ** 2 * r), (1 - math.exp(-r * r / 4)) / (4 * np.pi ** 2 * r * r), 1e-8)); g = lambda r: 1 / (4 * np.pi ** 2 * r * r); ok("D28 leading block M theta r/(pi^2 r^4)", near(-2 * (g(r * 1.0001) - g(r * .9999)) / (.0002 * r), 1 / (np.pi ** 2 * r ** 3), 1e-6))

# ================================================================ E: relative bound and charged transition
H = lambda M: M.conj().T
def psd(A, f): w, U = np.linalg.eigh((A + H(A)) / 2); return (U * f(w)) @ H(U)
def quat(m, k):                                               # m x k quaternionic matrix as 2m x 2k complex, blocks [[a, b], [-b*, a*]]
    a, b = cvec(m, k), cvec(m, k); M = np.zeros((2 * m, 2 * k), complex); M[::2, ::2], M[::2, 1::2], M[1::2, ::2], M[1::2, 1::2] = a, b, -b.conj(), a.conj(); return M
def pair(p, mi, ex, jw, scale=1., graph=.6):
    """Neutral graph over the plus space and a charged plane that differs by a doubly localized amount."""
    n = p + mi; X = graph * cvec(mi, p); W = np.r_[np.eye(p), X]; q = np.linalg.qr(W)[0]; P0 = q @ H(q); G = scale * cvec(n, n); K = np.diag(jw) @ (G + H(G)) @ np.diag(jw); u = np.zeros((n, ex), complex); u[p:] = cvec(mi, ex) * jw[p:, None]; cols = np.c_[q + K @ q, u]; q1 = np.linalg.qr(cols)[0]; return X, P0, q1 @ H(q1), q1
def group_E():
    for trial in range(160):
        p, mi = 5, 7; n = p + mi; ex = 0 if trial % 4 == 0 else 2; jw = np.exp(-rng.uniform(0, 1.5, n)); jw[[0, p]] = 1; J = np.diag(jw); Ji = np.diag(1 / jw); X, P0, P1, q1 = pair(p, mi, ex, jw, .15); ip = np.eye(n)[:, :p]; im = np.eye(n)[:, p:]; B, T = P0 @ ip, P1 @ ip; A0, A1 = H(ip) @ P0 @ ip, H(ip) @ P1 @ ip; L0 = np.linalg.inv(A0) @ H(B); Jp, Jm = J[:p, :p], J[p:, p:]
        ok("E1 inverse on the graph", near(L0, np.c_[np.eye(p), H(X)]) and near(L0 @ B, np.eye(p)) and near(B @ L0, P0) and near(L0 @ H(L0), np.linalg.inv(A0)))
        ok("E2 reference-only test is the Hilbert-Schmidt norm", near(np.trace(Jp ** 2 @ np.linalg.inv(A0)).real, hs(Jp @ L0) ** 2)); C = H(L0) @ H(ip); comp = np.linalg.inv(H(im) @ (np.eye(n) - P0) @ im); ok("E3 complementary test", near(comp, np.eye(mi) + X @ H(X)) and near(hs(J @ C) ** 2, hs(Jp) ** 2 + hs(Jm @ X) ** 2) and near(np.trace(Jm @ comp @ Jm).real, hs(Jm) ** 2 + hs(Jm @ X) ** 2))
        Bs = nrm(Ji @ (P1 - P0) @ Ji); D0 = nrm(Jp @ L0); Y = Ji @ (B - T) @ L0; Cc = Bs * D0; ok("E4 split B - T = J Y B, |Y| <= B* D", near(B - T, J @ Y @ B) and nrm(Y) <= Cc * (1 + 1e-9)); x = cvec(p); v = L0 @ (B - T) @ x; l2 = np.linalg.norm
        ok("E5 corrected mode", near(B @ (x - v), B @ L0 @ T @ x) and l2(B @ x) <= l2(v) + l2(T @ x) + 1e-12 and l2(T @ v) <= (2 + Cc) * l2(T @ x) + 1e-12 and l2(T @ x) <= (1 + Cc) * l2(B @ x) + 1e-12)
        E_ = .05 * cvec(n, p); q = np.linalg.qr(np.r_[np.eye(p), X] + E_)[0]; Bf = (q @ H(q)) @ ip; pin = np.linalg.pinv(Bf); Pf = Bf @ pin; ok("E6 change of the inverse column", near(L0 - pin, L0 @ (Bf - B) @ pin + L0 @ (np.eye(n) - Pf), 1e-7) and nrm(L0 @ (np.eye(n) - Pf)) <= nrm(L0) * nrm(P0 - Pf) * (1 + 1e-9))
        iA = psd(A0, lambda w: w ** -.5); rel = iA @ A1 @ iA; gam = np.linalg.eigvalsh(rel).min()
        if gam < 1e-6: continue
        J2 = np.sqrt(jw); CE = Bs * nrm(np.diag(J2[:p]) @ iA) ** 2 * hs(np.diag(J2[:p])) ** 2; ld = np.linalg.slogdet(rel)[1]; ok("E7 trace norm and log determinant", tr1(rel - np.eye(p)) <= CE * (1 + 1e-9) and abs(ld) <= tr1(rel - np.eye(p)) * max(1, 1 / gam) + 1e-12)
        if not ex: continue
        U = q1 @ np.linalg.svd(H(ip) @ q1)[2][p:].conj().T; Um = U[p:]; ok("E8 excess is pure minus", nrm(U[:p]) < 1e-9 and U.shape[1] == ex); perp = np.linalg.qr(P1 @ ip)[0]; F = np.r_[np.arange(p), p + rng.choice(mi, ex, replace=False)]; frame = np.c_[perp, U]; ok("E9 triangular determinant", near(abs(np.linalg.det(frame[F])), math.sqrt(np.linalg.det(A1).real) * abs(np.linalg.det(U[F[p:]])), 1e-8))
        for _ in range(4): u = Um @ cvec(ex); ok("E10 local mass of the excess", l2(u) <= (1 + nrm(X @ Jp)) * Bs * l2(Jm @ u) * (1 + 1e-9) and near(nrm(X @ Jp), nrm(Jp @ H(X))))
        # charged transition with a mask of ex minus slots
        E0 = np.diag([1. if i in F[p:] else 0. for i in range(n)]); Pp = np.diag([1.] * p + [0.] * mi); G = Pp + E0; AS = U[F[p:]]; Bd = 1 / np.linalg.svd(AS, compute_uv=False).min(); D = q1 @ np.linalg.inv(q1[F]) @ np.eye(n)[F]; W, V = P0, P1; t = gam ** -.5; I = np.eye(n)
        ok("E11 both transitions fix their planes and reproduce their reads", near(C @ W, W) and near(G @ D, G, 1e-7) and near(D @ V, V, 1e-7) and near(Pp @ C, Pp) and near(D @ C, D @ Pp + D @ E0 @ C, 1e-7)); f = cvec(n); ok("E12 pointwise bound for the charged transition", l2(D @ f) <= ((1 + Bd) * t * l2(C @ f) + Bd * l2(E0 @ f)) * (1 + 1e-7))
        ok("E13 difference of the transitions", near(D - C, (I - D) @ (V - W) @ C + D @ E0 @ (I - C), 1e-6)); HJ, cJ, rJ, e0, ka = hs(J), hs(C @ J), hs(J @ C), hs(E0), nrm(E0 @ Ji); aJ = (1 + Bd) * t * cJ + Bd * hs(E0 @ J); r0 = (HJ + aJ) * Bs * rJ + Bd * e0 * (e0 + ka * rJ)
        ok("E14 local trace comparison and rows", hs(D @ J) <= aJ * (1 + 1e-7) and hs(D @ E0) <= Bd * e0 * (1 + 1e-7) and tr1(D - C) <= r0 * (1 + 1e-7) and hs(J @ D) <= (rJ + r0) * (1 + 1e-7) and rJ <= (hs(J @ D) + tr1(D - C)) * (1 + 1e-9))
        K = np.zeros((n, n), complex); s2 = .1 / (1 + nrm(C) + nrm(D)); K[:p, p:] = s2 * cvec(p, mi) if trial % 2 else 0; K = K if trial % 2 else s2 * cvec(n, n); M1 = s2 * cvec(n, n); L = K + J @ M1 @ J; m1 = nrm(M1); R, S1 = np.linalg.inv(I + C @ K), np.linalg.inv(I + D @ L); C2, D2 = (I + K) @ R @ C, (I + L) @ S1 @ D
        ok("E15 dressed identity", near(D2 - C2, (I + L) @ S1 @ (I - D) @ (V - W) @ R @ C + (I - D2) @ (L - K) @ R @ C + D2 @ E0 @ (I - C2), 1e-6)); b, r, s = nrm((I + L) @ S1), hs(J @ R @ C), hs(E0 @ C2); r1 = b * (HJ + aJ) * Bs * r + (HJ + b * aJ) * m1 * r + b * Bd * e0 * (e0 + s); v0 = nrm(J @ K @ Ji)
        ok("E16 dressed trace bound", tr1(D2 - C2) <= r1 * (1 + 1e-7)); ok("E17 dressed rows from the reversed resolvent", near(R @ C, C @ np.linalg.inv(I + K @ C)) and r <= rJ * nrm(np.linalg.inv(I + K @ C)) * (1 + 1e-9) and s <= ka * (1 + v0) * r * (1 + 1e-9))
        if trial % 2: ok("E18 one dressed row when K^2 = 0", near(K @ K, 0 * K) and near(R @ C, (I - K) @ C2) and r <= (1 + v0) * hs(J @ C2) * (1 + 1e-9) and s <= ka * hs(J @ C2) * (1 + 1e-9))
        qq = max(nrm(C @ K), nrm(D @ L))
        if qq < 1: ok("E19 quadratic determinant", tr1(D @ L - C @ K) <= (aJ * m1 * HJ + r0 * nrm(K)) * (1 + 1e-7) and abs(np.linalg.slogdet(I + D @ L)[1] - np.linalg.slogdet(I + C @ K)[1]) <= tr1(D @ L - C @ K) / (1 - qq) * (1 + 1e-9))
        c0, c1 = .3 * cvec(4, 4), .3 * cvec(4, 4); gr = lambda c: np.linalg.slogdet(np.eye(4) + H(c) @ c)[1] / 2; ok("E20 Gram factors of two displacements", abs(gr(c1) - gr(c0)) <= .5 * (nrm(c0) + nrm(c1)) * tr1(c1 - c0) * (1 + 1e-9)); x = rng.uniform(1e-3, .02, 2); gr1 = np.log1p(x * x) / 2; ok("E31 the factor 1/2 of the Gram cost is sharp", near(abs(gr1[1] - gr1[0]) / (.5 * x.sum() * abs(x[1] - x[0])), 1, 1e-3))
    for _ in range(1500):                                     # sparse capture
        nm = 10; U = np.linalg.qr(cvec(nm, 3))[0]; Qm = np.eye(nm) - U @ H(U); Qm = Qm @ np.diag(rng.uniform(.8, 1, nm)); obs = rng.random(nm) < .6; chi = np.sort(rng.uniform(0, 1, nm))[::-1]; u = U @ cvec(3); u /= np.linalg.norm(u)
        if obs.all() or not obs.any(): continue
        be = min(1., np.linalg.svd(Qm[:, ~obs], compute_uv=False).min()); r, e = chi * u * obs, chi * u * ~obs; lam = min(1., 2 * np.linalg.norm(r + e)); com = np.linalg.norm(Qm @ (r + e))
        if com <= be * lam / 4: ok("E21 sparse roots detect the excess", np.linalg.norm(r) >= be * lam / 8 and np.linalg.norm(u * obs) >= np.linalg.norm(r))
    for m in (4, 5, 6, 8):
        for _ in range(25):                                   # four quaternionic lines out of m
            A = quat(m, 4); A = A / nrm(A) * rng.uniform(.5, 1); h = np.linalg.svd(A, compute_uv=False).min(); sel = {S: abs(np.linalg.det(A[[2 * i + j for i in S for j in (0, 1)]])) for S in combinations(range(m), 4)}; S = max(sel, key=sel.get); AS = A[[2 * i + j for i in S for j in (0, 1)]]; M = A @ np.linalg.inv(AS)
            ok("E22 best paired minor", sel[S] >= (h * h / m) ** 4 and np.linalg.svd(AS, compute_uv=False).min() >= (h * h / m) ** 2 * (1 - 1e-9)); ent = {(i, j): M[2 * i:2 * i + 2, 2 * j:2 * j + 2] for i in range(m) for j in range(4)}
            for i in range(m):
                if i in S: continue
                ok("E23 row exchange multiplies the minor by a squared quaternion norm", all(near(sel[tuple(sorted(set(S) - {S[j]} | {i}))], sel[S] * abs(np.linalg.det(ent[i, j])), 1e-8) and nrm(ent[i, j]) <= 1 + 1e-9 for j in range(4)))
            ok("E24 inverse of the full detector", nrm(M) ** 2 <= 1 + 4 * (m - 4) + 1e-9 and nrm(np.linalg.inv(AS)) <= math.sqrt(1 + 4 * (m - 4)) / h * (1 + 1e-9))
    for l in (1., 3., 6., 12.):                               # the matrix example of BRIDGE04 section 3
        sg, k = .5, math.exp(.5 * l); I6 = np.eye(6); p_, e = I6[0], I6[1:]; u, v = (e[0] + e[4]) / 2 ** .5, (e[0] - e[4]) / 2 ** .5; J = np.diag([math.exp(-sg * l)] + [1.] * 5); proj = lambda *c: (lambda q: q @ q.T)(np.linalg.qr(np.array(c).T)[0]); W, V = proj(p_ + k * u), proj(p_ + k * u, v, e[1], e[2], e[3])
        ok("E25 example: localized change, bounded weighted inverse", near(V - W, proj(v, e[1], e[2], e[3])) and near(V[:, 0], W[:, 0]) and np.linalg.norm(J @ (p_ + 0 * u)) * math.sqrt(1 + k * k) <= math.sqrt(2) + 1e-12)
        F = [0, 1, 2, 3, 4]; q = np.linalg.qr(np.array([p_ + k * u, v, e[1], e[2], e[3]]).T)[0]; D = q @ np.linalg.inv(q[F]) @ I6[F]; Cp = p_ + k * u; ok("E26 example: unbounded difference of the transitions", near(D @ p_, Cp - k * v) and np.linalg.norm(D @ p_ - Cp) >= k * (1 - 1e-9) and np.linalg.norm(J @ Cp) >= k and near(np.linalg.svd(np.array([v, e[1], e[2], e[3]])[:, 1:5], compute_uv=False).min(), 2 ** -.5))
    for _ in range(200):                                      # transfer of mass between exteriors
        ny, nz = 4, 6; mu = rng.dirichlet(np.ones(ny * nz)).reshape(ny, nz); Z0, N = rng.exponential(1, (2, ny, nz)); ref, adm = rng.random((2, ny, nz)) < .5; ka = mu / mu.sum(1)[:, None]; et = (ka * adm).sum(1); use = ref & (et > .15)[:, None]
        if not use.any(): continue
        eta = et[use.any(1)].min(); b = min(N[y, z1] / Z0[y, z0] for y in range(ny) for z0 in range(nz) if use[y, z0] for z1 in range(nz) if adm[y, z1]); second = (mu * use).sum(1)[:, None] * ka * adm / np.maximum(et, 1e-300)[:, None]; tot = (mu * Z0).sum(); pr = (mu * Z0 * use).sum() / tot; ok("E27 matched exteriors: factor p b eta", np.all(second <= mu / eta * (1 + 1e-9)) and (mu * N).sum() / tot >= pr * b * eta * (1 - 1e-9))
    for _ in range(40):                                       # local rank transfer: polynomials of the kernel
        n = 24; S = np.diag(np.where(rng.random(n) < .5, 1., -1.) * rng.uniform(.6, 1.5, n)); q = np.linalg.qr(cvec(n, n))[0]; H0 = q @ S @ H(q); d = np.zeros((n, n), complex); d[:2, :2] = .1 * cvec(2, 2); H1 = H0 + d + H(d); g = min(np.abs(np.linalg.eigvalsh(h)).min() for h in (H0, H1)); Lam = max(nrm(H0), nrm(H1)) * 1.01; qq = 1 - g * g / Lam ** 2; R = [np.eye(n) - h @ h / Lam ** 2 for h in (H0, H1)]; dn = tr1(H1 - H0); s0, s1 = H0 / Lam, H1 / Lam; a0, a1 = s0 * 0, s1 * 0; c = 1.; ok("E28 change of R", tr1(R[1] - R[0]) <= 2 * dn / Lam * (1 + 1e-9))
        for j in range(400):
            if j < 30: ok("E29 trace norm of each term of the sign series", tr1(s1 - s0) <= dn / Lam * (qq ** j + (2 * j * qq ** (j - 1) if j else 0)) * (1 + 1e-9) and 0 < c <= 1)
            a0, a1 = a0 + c * s0, a1 + c * s1; s0, s1 = s0 @ R[0], s1 @ R[1]; c *= (2 * j + 1) / (2 * j + 2)
        if qq < .95: ok("E30 the series is the sign, its difference has integral trace", near(a0, psd(H0, np.sign), 1e-6) and near(np.trace(a1 - a0), round(np.trace(a1 - a0).real), 1e-5))

# ================================================================ F: free band, flat Cartan grids, the instanton
s_ = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]; Z2, I2 = np.zeros((2, 2)), np.eye(2)
gm = [np.block([[Z2, -1j * s], [1j * s, Z2]]) for s in s_] + [np.block([[Z2, I2], [I2, Z2]]).astype(complex)]; G5 = np.diag([1., 1, -1, -1]).astype(complex)
def graph_vector(p, M, j, theta):                             # Bands (2), momenta of shape (4, N)
    r = np.array(list(product(np.arange(M) - M // 2, repeat=4))).T; out = np.zeros_like(p)
    for c in np.array_split(np.arange(r.shape[1]), max(1, r.shape[1] // 4096)):
        q = (p[:, :, None] + 2 * np.pi * r[:, None, c]) / M; s = np.sin(q / 2); hM = np.prod(np.where(np.abs(s) < 1e-12, 1., np.sin(M * q / 2) / (M * np.where(np.abs(s) < 1e-12, 1., s))), axis=0); S = 2 * (s ** 2).sum(0); sq = np.sin(q); om = np.sqrt((S - 1) ** 2 + (sq ** 2).sum(0)); out += ((hM ** (2 * j)) * sq / (om + S - 1)).sum(2)
    return theta * out
band = lambda v: .5 * np.eye(4) + .5 * G5 @ ((1 - v @ v) * np.eye(4) + 2j * sum(x * g for x, g in zip(v, gm))) / (1 + v @ v)
def group_F():
    for a, b in product(range(4), repeat=2): ok("F1 Clifford relations", near(gm[a] @ gm[b] + gm[b] @ gm[a], 2 * (a == b) * np.eye(4)) and near(gm[a] @ G5, -G5 @ gm[a]))
    Pm = np.diag([0, 0, 1, 1])
    for M, j in product((1, 3, 9, 27), ("box", "smooth")):
        jj, theta = (1, 2 / (M + 1)) if j == "box" else (4, 1 / M); p = rng.uniform(-np.pi, np.pi, (4, {1: 60, 3: 60, 9: 12, 27: 4}[M])); p[:, ::3] *= .1; v = graph_vector(p, M, jj, theta); l = (2 - 2 * np.cos(p)).sum(0); d = 1 / (1 + (v * v).sum(0)); pn = np.sqrt((p ** 2).sum(0)); ok("F2 lower bound d >= c l, also uniform in the width", (d / l).min() > .015 and (np.sqrt(d) / pn).max() < 1.5, (M, j, (d / l).min()))
        for i in range(p.shape[1]):
            P = band(v[:, i]); X = -1j * sum(x * g for x, g in zip(v[:, i], gm))[2:, :2]; ok("F3 half-rank graph projection with top block d", near(P @ P, P) and near(P, H(P)) and near(np.trace(P), 2) and near(P[:2, :2], d[i] * I2) and near(P[2:, :2], X * d[i])); ok("F4 inverse column has squared norm 1/d", near(nrm(H(P[:, :2]) / d[i]) ** 2, 1 / d[i], 1e-8))
        for mu in range(4 if M < 27 else 1):
            e = np.zeros((4, 1)); e[mu] = 1e-4; P = band(graph_vector(e, M, jj, theta)[:, 0]); Pn = band(graph_vector(-e, M, jj, theta)[:, 0]); ok("F5 slope at zero, with M theta = 1 in the smooth column", near((P - Pn) / 2e-4, 1j * G5 @ gm[mu] / (2 * M * theta), 1e-5) and near((P + Pn) / 2, Pm, 1e-6) and (j == "box" or M * theta == 1))
    grid = lambda n, sh: np.array(np.meshgrid(*[2 * np.pi * (np.arange(n) + .5) / n + s for s in sh], indexing="ij")).reshape(4, -1); lap = lambda q: (2 - 2 * np.cos(q)).sum(0); res = {}
    for n in (9, 15, 21, 27):
        for name, de in (("neutral", None), ("critical", n ** -2.), ("detuned", n ** -3.)):
            sh = [0] * 4 if de is None else [-np.pi / n + de] + [-np.pi / n] * 3; res[name, n] = (1 / lap(grid(n, sh))).mean()
        q = np.abs((grid(n, [0] * 4) + np.pi) % (2 * np.pi) - np.pi); r = np.sqrt((q ** 2).sum(0)); ok("F6 lattice points of an antiperiodic ball", r.min() >= 2 * np.pi / n - 1e-9 and all((r <= t).sum() <= .75 * (n * t) ** 4 / 16 for t in (2 * np.pi / n * 1.01, .5, 1., 2.)))
    ok("F7 inverse rows: bounded at n^-2, growing like n^2 at n^-3", all(res["neutral", n] < .3 and abs(res["critical", n] - 1 - .155) < .04 and near(res["detuned", n] / n ** 2, 1, .02) for n in (9, 15, 21, 27)), res)
    v = graph_vector(np.array([[9. ** -3], [0], [0], [0]]) * [[1., .125]], 3, 4, 1 / 3); d = 1 / (1 + (v * v).sum(0)); ok("F8 resonant column has squared norm of order delta^2", .2 < d[0] * 9 ** 6 < .3 and near(d[0] / d[1], 64, .01))
    for _ in range(20):
        z = rng.uniform(0, 1, (2,) * 4); x, w = np.polynomial.legendre.leggauss(5); x, w = (x + 1) / 2, w / 2; B = np.stack([1 - x, x], 1); val = np.einsum("ijkl,ai,bj,ck,dl->abcd", z, B, B, B, B); ok("F9 a corner is controlled by the interpolation", (np.einsum("a,b,c,d->abcd", w, w, w, w) * val ** 4).sum() >= z.max() ** 4 / 16 ** 5)
    qb = [1j * s for s in s_] + [I2.astype(complex)]; gq = lambda x: sum(a * b for a, b in zip(x, qb)) / np.linalg.norm(x); step = 1e-4; ident = lambda r: 1.
    def dg(x, mu): e = np.eye(4)[mu] * step; return (gq(x + e) - gq(x - e)) / (2 * step)
    def reg(rho): return lambda x: [x @ x / (x @ x + rho ** 2) * np.linalg.inv(gq(x)) @ dg(x, m) for m in range(4)]
    def out(rho, cut): return lambda x: [-cut(np.linalg.norm(x)) * rho ** 2 / (x @ x + rho ** 2) * dg(x, m) @ np.linalg.inv(gq(x)) for m in range(4)]
    def curv(A, x):
        a = A(x); dA = [[(u - w) / (2 * step) for u, w in zip(A(x + np.eye(4)[m] * step), A(x - np.eye(4)[m] * step))] for m in range(4)]; return np.array([[dA[m][k] - dA[k][m] + a[m] @ a[k] - a[k] @ a[m] for k in range(4)] for m in range(4)])
    eps = np.zeros((4,) * 4); [eps.__setitem__(s, sign(s)) for s in permutations(range(4))]; dual = lambda F: .5 * np.einsum("mnab,abij->mnij", eps, F); side = None
    for _ in range(12):
        x = rng.normal(size=4) * .5; rho = rng.uniform(.2, .8); F, Fo = curv(reg(rho), x), curv(out(rho, ident), x); sg = 1 if near(F, dual(F), 1e-3) else -1; side = side or sg; ok("F10 one duality in both frames of the ball", sg == side and near(F, sg * dual(F), 1e-3) and near(Fo, sg * dual(Fo), 1e-3) and near(np.linalg.inv(gq(x)) @ Fo @ gq(x), F, 1e-3)); f = lambda r: r * r / (r * r + rho ** 2); r = np.linalg.norm(x); ok("F11 r f' = 2 f (1 - f)", near(r * (f(r + 1e-5) - f(r - 1e-5)) / 2e-5, 2 * f(r) * (1 - f(r)), 1e-8))
        dens = lambda F: -np.einsum("mnij,mnji->", F, F).real; ok("F12 density 96 rho^4/(r^2+rho^2)^4, unit charge", near(dens(F) / (96 * rho ** 4 / (r * r + rho ** 2) ** 4), 1, 5e-3) and Q(96, 16) * Q(1, 6) == 1)
        plus = sum(gm[m] @ gm[k] * F[m, k][0, 0] for m in range(4) for k in range(4)); ok("F13 one Weyl half does not see a single duality", min(nrm(plus[:2, :2]), nrm(plus[2:, 2:])) < 2e-3 * (1 + nrm(plus)) and max(nrm(plus[:2, :2]), nrm(plus[2:, 2:])) > 1e-4)
    cut = lambda r: float(np.clip(2 - r, 0, 1) ** 2 * (3 - 2 * np.clip(2 - r, 0, 1))); bad = []
    for rho in (.2, .1, .05):                                 # cutoff between radius 1 and 2
        rs = np.linspace(1.01, 1.99, 25); x = np.array([.3, -.5, .7, .1]); x /= np.linalg.norm(x); B2 = [(lambda F: np.sum(np.abs(F - side * dual(F)) ** 2) / 4)(curv(out(rho, cut), r * x)) for r in rs]; bad.append(math.sqrt((np.array(B2) * 2 * np.pi ** 2 * rs ** 3).mean() * .98))
    ok("F14 wrong duality after the cutoff is of order rho^2", 3.7 < bad[0] / bad[1] < 4.3 and 3.9 < bad[1] / bad[2] < 4.1, bad); ad = [np.array([[-float(np.linalg.det(np.eye(3)[[a, b, c]])) for c in range(3)] for b in range(3)]) for a in range(3)]
    ok("F15 adjoint index: four per unit of charge, eight for two balls", near(-np.trace(ad[0] @ ad[0]), 2) and near(-np.trace((1j * s_[0] / 2) @ (1j * s_[0] / 2)).real, .5) and 2 * int(round(2 / .5)) == 8)
    for a, L4, d2 in ((.1, 3., 2.), (.01, .5, 7.)): ok("F16 scaling of the cell extension", near((a ** 4 * (a ** -2 * L4) ** 4) ** .25, L4 / a) and near((a ** 4 * (a ** -2 * d2 / a) ** 2) ** .5, d2 / a) and near((a ** 4 * (a ** -2 * d2) ** 2) ** .5, d2))

if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C", "D", "E", "F"]
    for g in which: globals()["group_" + g]()
    for k in sorted(COUNT, key=lambda s: (s[0], int(s[1:].split()[0]))): print(f"{COUNT[k]:6d}  {k}")
    print(f"PASS {sum(COUNT.values())} checks in {len(COUNT)} groups")
