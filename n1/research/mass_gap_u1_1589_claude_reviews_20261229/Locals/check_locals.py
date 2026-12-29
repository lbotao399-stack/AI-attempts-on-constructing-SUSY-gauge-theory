#!/usr/bin/env python3
"""Independent checks for the local insertion and contact packet of PR #1589.

A: private links (03). B: same-chirality pairs (13). C: two bilinears and
periodic boxes (14). D: local marks, the clover quarter and path counts (Paths).
The occupied words, the lattice curl and the box norms are built from their
definitions. No file of the packet is imported.
Needs NumPy. Deterministic. Prints one line per group.
"""
from __future__ import annotations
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
rng = np.random.default_rng(15895)
I = 1j
near = lambda a, b, tol=1e-9: np.abs(np.asarray(a) - np.asarray(b)).max() < tol * (1 + np.abs(np.asarray(b)).max())
cvec = lambda *s: rng.normal(size=s) + I * rng.normal(size=s)
skew = lambda n: (lambda M: M - M.T)(cvec(n, n))

# ================================================================ A: private links
class Poly:                                                   # polynomials in (w, u, v, b) with float coefficients
    def __init__(s, d): s.d = {k: c for k, c in d.items() if c != 0}
    def diff(s, i): return Poly({tuple(e - (j == i) for j, e in enumerate(k)): c * k[i] for k, c in s.d.items() if k[i]})
    def times(s, i): return Poly({tuple(e + (j == i) for j, e in enumerate(k)): c for k, c in s.d.items()})
    def __sub__(s, o): r = dict(s.d); [r.__setitem__(k, r.get(k, 0) - c) for k, c in o.d.items()]; return Poly(r)
    def __call__(s, x): return sum(c * np.prod([x[i] ** e for i, e in enumerate(k) if e] or [np.ones_like(x[0])], axis=0) for k, c in s.d.items()) + 0 * x[0]
def rpoly(deg): return Poly({k: rng.normal() for k in product(range(deg + 1), repeat=4) if sum(k) <= deg})
rotX = lambda p: p.diff(1).times(0) - p.diff(0).times(1)      # u' = w, w' = -u
rotY = lambda p: p.diff(2).times(0) - p.diff(0).times(2)      # v' = w, w' = -v

def disc_grid(nr=60, nt=96, nf=48):
    """Haar on S^3 as du dv dphi / (2 pi^2) with w = rho cos phi, b = rho sin phi."""
    x, g = np.polynomial.legendre.leggauss(nr); r = (x + 1) / 2; gr = g / 2 * r
    t = 2 * np.pi * np.arange(nt) / nt; f = 2 * np.pi * np.arange(nf) / nf
    R, T, F = np.meshgrid(r, t, f, indexing="ij"); W = gr[:, None, None] * np.ones_like(R) * (2 * np.pi / nt) * (2 * np.pi / nf) / (2 * np.pi ** 2); rho = np.sqrt(1 - R ** 2)
    return np.stack([rho * np.cos(F), R * np.cos(T), R * np.sin(T), rho * np.sin(F)]), W

def qmul(a, b): return np.array([a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2], a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]])

def group_A():
    for k in range(1, 10):                                    # one-sided stencils
        for j in range(k):
            M = [[Q(i) ** p for i in range(1, k + 1)] + [Q(factorial(j) if p == j else 0)] for p in range(k)]
            for c in range(k):
                p = next(r for r in range(c, k) if M[r][c]); M[c], M[p] = M[p], M[c]; M[c] = [x / M[c][c] for x in M[c]]
                for r in range(k):
                    if r != c and M[r][c]: M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[c])]
            a = [r[-1] for r in M]; K = lambda t: sum((a[i - 1] * (Q(i) - t) ** (k - 1) for i in range(1, k + 1) if i >= t), Q(0)) / factorial(k - 1)
            for t in (Q(1, 7), Q(1, 2), Q(9, 10), Q(1)): ok("A1 near-end kernel (-t)^(k-1-j)/(k-1-j)!", K(t) == (-t) ** (k - 1 - j) / factorial(k - 1 - j))
            for m in range(k + 4):                            # f = t^m, remainder integral from the Beta function
                rem = Q(0)
                if m >= k: rem = sum(a[i - 1] * Q(factorial(m), factorial(m - k)) * Q(factorial(k - 1) * factorial(m - k), factorial(m)) * Q(i) ** m for i in range(1, k + 1)) / factorial(k - 1)
                ok("A2 Taylor identity with integral remainder", (factorial(j) if m == j else 0) == sum(a[i - 1] * Q(i) ** m for i in range(1, k + 1)) - rem)
            if k > 1: ok("A3 absolute values before cancellation leave a nonzero end value", sum(abs(a[i - 1]) * i ** (k - 1) for i in range(1, k + 1)) > 0 and (k - 1 - j > 0) == (K(Q(0)) == 0))
    x, W = disc_grid(); w, u, v, b = x
    dfac = lambda n: math.prod(range(n, 0, -2)) if n > 0 else 1
    for e in product(range(0, 5, 2), repeat=4):
        want = math.prod(dfac(k - 1) for k in e) / math.prod(4 + 2 * i for i in range(sum(e) // 2)); ok("A4 area element du dv dphi is Haar", abs((W * w ** e[0] * u ** e[1] * v ** e[2] * b ** e[3]).sum() - want) < 1e-12, e)
    for ax, (gen, fix) in enumerate(((1, 2), (2, 1))):        # q -> a q a
        for _ in range(20):
            q = rng.normal(size=4); q /= np.linalg.norm(q); t = rng.uniform(-3, 3); a = np.zeros(4); a[0], a[gen] = math.cos(t / 2), math.sin(t / 2); r = qmul(qmul(a, q), a)
            ok("A5 two-sided multiplication is the plane rotation", near([r[0], r[gen], r[fix], r[3]], [q[0] * math.cos(t) - q[gen] * math.sin(t), q[gen] * math.cos(t) + q[0] * math.sin(t), q[fix], q[3]]))
    for trial in range(6):
        G = rpoly(4); D, E = rotX(G), rotY(G); K = rotY(D); g, d, e, k = (p(x) for p in (G, D, E, K))
        for h in (.35, .8):
            bh = lambda s: 1 / (1 + (s / h) ** 2); F = lambda s: h * np.arctan(s / h)
            L = (W * g * w ** 4 * bh(u) * bh(v)).sum(); P = w ** 2 * d - 3 * u * w * g
            mid = -(W * F(u) * P * bh(v) * w).sum(); R = (W * F(u) * F(v) * (w ** 2 * k - 2 * v * w * d + 3 * u * v * g - 3 * u * w * e)).sum()
            ok("A6 double divergence identity (10)", abs(L - R) < 1e-7 * (1 + abs(L)) and abs(L - mid) < 1e-7 * (1 + abs(L)), (L, mid, R))
        for eta in (.2, .02):                                 # Kato step for a signed function
            s = np.sqrt(g * g + eta * eta); lhs = (W * eta ** 2 / s ** 3 * d * d).sum(); d2 = rotX(D)(x); ok("A7 integrated Kato defect", lhs <= (W * abs(d2)).sum() + 1e-6 and abs(lhs + (W * g / s * d2).sum()) < 2e-2 * (1 + lhs))
    class Cap:                                                # signed functions supported on w >= 1/2: cut(w) p
        def __init__(s, p): s.p = p
        def jets(s):
            c = np.clip(w - .5, 0, None); c0, c1, c2 = c ** 4, 4 * c ** 3, 12 * c ** 2; p, X, Y = s.p, rotX(s.p), rotY(s.p); XX, YY, YX = rotX(X), rotY(Y), rotY(X); p0, X0, Y0 = p(x), X(x), Y(x)
            return c0 * p0, c0 * X0 - u * c1 * p0, c0 * Y0 - v * c1 * p0, c0 * XX(x) - 2 * u * c1 * X0 + (u * u * c2 - w * c1) * p0, c0 * YY(x) - 2 * v * c1 * Y0 + (v * v * c2 - w * c1) * p0, c0 * YX(x) - u * c1 * Y0 - v * c1 * X0 + u * v * c2 * p0
    for trial in range(25):
        g, d, e, xx, yy, yx = Cap(rpoly(3)).jets(); price = (W * (abs(xx) + abs(yy) + abs(yx) + 2 * abs(d) + 3 * abs(g) + 3 * abs(e))).sum()
        for h in (.05, .15, .4):
            for r in (np.hypot(u, v), np.sqrt(u * u + v * v + b * b)): ok("A8 signed tube bound (11)", (W * abs(g))[r <= h].sum() <= 64 * (math.pi / 2) ** 2 * h * h * price)
    s = np.linspace(-1, 1, 201); ok("A9 left factor at least 1/64, cutoffs at most pi h/2", (.5 ** 4 / (1 + s[:, None] ** 2) / (1 + s[None] ** 2)).min() >= 1 / 64 - 1e-15 and abs(np.arctan(1e6 * s)).max() <= math.pi / 2)
    # one SU(2) link, density exp(kappa w) times fixed staples: two Haar integrations (7)
    def left(p, i):                                           # derivative along exp(t e_i / 2) q
        e = np.zeros(4); e[i + 1] = .5
        dirs = [qmul(e, np.eye(4)[c]) for c in range(4)]; total = Poly({})
        for a in range(4):
            for c in range(4):
                if dirs[c][a]: t = p.diff(a).times(c); total = total - Poly({k: -z * dirs[c][a] for k, z in t.d.items()})
        return total
    for trial in range(6):
        S = Poly({tuple(int(j == i) for j in range(4)): 2.5 * rng.normal() for i in range(4)}); p = rpoly(2); H = {}
        for k1, c1 in p.d.items():
            for k2, c2 in p.d.items(): kk = tuple(np.add(k1, k2)); H[kk] = H.get(kk, 0) + c1 * c2
        H = Poly(H); rho = np.exp(S(x)); av = lambda f: (W * f).sum()
        for i in range(3):
            L = left(S, i); M = left(L, i); XH = left(H, i); XXH = left(XH, i); s2 = L(x) ** 2; a1 = av(H(x) * rho * s2); ok("A10 two Haar integrations (7)", near(a1, av(H(x) * rho * (s2 + M(x))) - av(H(x) * rho * M(x))) and near(av(H(x) * rho * (s2 + M(x))), av(rho * XXH(x)), 1e-8))
            j = (i + 1) % 3; f = rpoly(3); fx = left(f, i); fy = left(f, j); yx = left(fx, j)(x); xy = left(fy, i)(x); br = xy - yx; third = left(f, 3 - i - j)(x)
            ok("A11 bracket of two left fields is a unit first derivative", near(abs(br), abs(third)))
    for _ in range(400):                                      # frame geometry
        X, Z = rng.normal(size=3) * 10 ** rng.uniform(-3, 0), rng.normal(size=3) * 10 ** rng.uniform(-3, 0)
        if rng.random() < .3: Z = X * rng.normal() + 1e-3 * np.linalg.norm(X) * rng.normal(size=3)
        n = np.linalg.norm; cr = n(np.cross(X, Z)); r1, r2, sg = cr / n(Z), cr / n(X), cr / math.hypot(n(X), n(Z))
        proj = lambda a, c: n(a - c * (a @ c) / (c @ c)); ok("A12 sigma <= min(r1, r2) <= sqrt2 sigma, |x| r2 = |z| r1", near(r1, proj(X, Z), 1e-6) and near(r2, proj(Z, X), 1e-6) and sg <= min(r1, r2) * (1 + 1e-12) and min(r1, r2) <= math.sqrt(2) * sg * (1 + 1e-12) and near(n(X) * r2, n(Z) * r1))
        dX, dZ = rng.normal(size=3), rng.normal(size=3); dX /= n(dX); dZ /= n(dZ)
        def fr(t):
            a, c = X + t * dX, Z + t * dZ; e = a / n(a); bb = c - e * (e @ c); f = bb / n(bb); return np.stack([e, f, np.cross(e, f)]), n(np.cross(a, c)) / math.hypot(n(a), n(c))
        h = 1e-5 * sg; (Rp, sp), (Rm, sm) = fr(h), fr(-h); dR = (Rp - Rm) / (2 * h)
        ok("A13 frame derivative at most C/sigma, sigma is Lipschitz", n(dR[0]) <= 1.001 / n(X) and n(dR[1]) <= 2.002 * (1 / r1 + 1 / r2) and n(dR) <= 12 / sg and abs(sp - sm) / (2 * h) <= 2.2, (n(dR) * sg, abs(sp - sm) / (2 * h)))
    for n0 in (40,):
        ok("A14 dyadic shells give 4CAs", sum(Q(2 ** (n + 1)) * Q(1, 4 ** n) for n in range(n0)) < 4 and sum(Q(2 ** (n + 1)) * Q(1, 4 ** n) for n in range(n0)) > Q(399, 100))
        for p in (Q(1, 2), Q(3, 2), Q(19, 10), Q(2), Q(5, 2)): ok("A15 inverse moment p: shell ratio 2^(p-2)", (2.0 ** float(p - 2) < 1) == (p < 2))
        for _ in range(20): A, nu, C = rng.uniform(.1, 9, 3); s = math.sqrt(nu / A); ok("A16 event split at the square root", near(4 * C * A * s + nu / s, (4 * C + 1) * math.sqrt(A * nu)))
    # the score estimate keeps the actual mass: T = u vanishes at the centre
    chi, gw = np.polynomial.legendre.leggauss(400)
    for B in (6., 20., 80., 320.):
        c = (chi + 1) / 2 * min(math.pi, 14 / B); wt = gw * np.sin(c) ** 2 * np.exp(B * B * (np.cos(c) - 1)); ct, gt = np.polynomial.legendre.leggauss(60)
        C_, T_ = np.meshgrid(c, ct, indexing="ij"); WW = wt[:, None] * gt[None]; uu, ww = np.sin(C_) * T_, np.cos(C_); LL = B * B * uu      # X = rotation u' = w
        Z = WW.sum(); m = (WW * abs(uu)).sum() / Z; jets = [abs(uu), abs(ww), abs(uu)]
        for j in range(3):
            for l in range(3 - j): ok("A17 (8) with the mass of the word itself", (WW * jets[j] * abs(LL) ** l).sum() / Z <= 6 * B ** (j + l) * m and m < 1.2 / B)
    for _ in range(300):                                      # six near-identity faces on one link: one-sided growth (9)
        B = 10 ** rng.uniform(1, 3); V = [rng.normal(size=4) * [0, 1, 1, 1] * .02 + [1, 0, 0, 0] for _ in range(6)]; V = [a / np.linalg.norm(a) for a in V]; e = rng.normal(size=3); e = e / np.linalg.norm(e); U = V[0] * [1, -1, -1, -1]
        lr = lambda t: B * B * sum(qmul(qmul(np.r_[math.cos(t / 2), math.sin(t / 2) * e], U), a)[0] for a in V); L0 = (lr(1e-5) - lr(-1e-5)) / 2e-5; th = 1. if L0 >= 0 else -1.
        for t in (.3, 1., 2., 4.): ok("A18 one-sided growth of the density (9)", lr(th * t / B) >= lr(0) + t * abs(L0) / B - .76 * t * t - 1e-6)
    ad = np.zeros((3, 3, 3)); [ad.__setitem__((a, c, d), -float(np.linalg.det(np.eye(3)[[a, c, d]]))) for a, c, d in permutations(range(3))]
    for _ in range(10):                                       # repeated color: row a of ad T_a
        n = 6; S1, S2 = cvec(n, n), cvec(n, n); hop = np.zeros((n, n), complex); hop[0, 1] = cvec(1)[0]; kap = cvec(3 * n); C0 = 0; prev = None
        for tau in (0., 1e-3, 1e-2):
            pert = cvec(3 * n, 3 * n) if tau == 0. else pert; tot = 0
            for a in range(3): R1 = np.kron(S1, np.eye(3)) + tau * pert; tot += R1[a] @ np.kron(hop, ad[a]) @ np.kron(S2, np.eye(3)) @ kap
            if tau == 0.: ok("A19 repeated-color row vanishes for every bounded column", abs(tot) < 1e-10 and not ad[range(3), range(3)].any())
            else: C0, prev = abs(tot) / tau, C0; ok("A20 the remainder is linear in the row error", prev == 0 or near(C0, prev, 1e-6))
    X, Y = cvec(5, 5), cvec(5, 5); ok("A21 polarization 2YX", near(2 * Y @ X, (X + Y) @ (X + Y) - X @ X - Y @ Y + Y @ X - X @ Y))

# ================================================================ B: same-chirality pairs
EPS = np.array([[0., 1.], [-1., 0.]])
class Fock:
    """n = 4 m slots, spin order ++-- in each block. J pairs the spins, C = -J Gamma."""
    def __init__(s, m):
        s.m, s.n = m, 4 * m; n = s.n; s.J = np.kron(np.eye(2 * m), EPS); s.eps = np.tile([1, 1, -1, -1], m); s.C = -s.J @ np.diag(s.eps); s.N = np.linalg.inv(s.C); s.P = np.diag((1. + s.eps) / 2)
        s.idx = np.arange(2 ** n); s.occ = [s.idx[(s.idx >> j) & 1 == 1] for j in range(n)]; par = lambda x: np.array([bin(i).count("1") for i in x]) % 2; s.sg = [1. - 2 * par(s.occ[j] & ((1 << j) - 1)) for j in range(n)]
        s.vac = np.zeros(2 ** n, complex); s.vac[0] = 1; s.bra = s.fill(s.P)
    def down(s, j, v): o = np.zeros_like(v); o[..., s.occ[j] ^ (1 << j)] = s.sg[j] * v[..., s.occ[j]]; return o
    def up(s, j, v): o = np.zeros_like(v); o[..., s.occ[j]] = s.sg[j] * v[..., s.occ[j] ^ (1 << j)]; return o
    def make(s, f, v): return sum(f[j] * s.up(j, v) for j in range(s.n) if f[j] != 0)
    def fill(s, Pi):
        w, V = np.linalg.eigh(Pi); R = V[:, w > .5]; v = s.vac
        while R.shape[1]:
            u = R[:, 0]; b = -s.J @ u.conj(); v = s.make(u, s.make(b, v)); K = R - np.outer(u, u.conj() @ R) - np.outer(b, b.conj() @ R); U, sv, _ = np.linalg.svd(K, full_matrices=False); R = U[:, sv > .5]
        return v
    def X(s, i, v): return sum(s.J[i, j] * s.up(j, v) for j in range(s.n) if s.J[i, j]) if s.eps[i] > 0 else s.down(i, v)
    def row(s, f, v): return sum((f[i] * s.X(i, v) for i in range(s.n) if f[i] != 0), np.zeros_like(v))
    def L(s, v): return v @ s.bra.conj()
    def part(s, f): return f.conj() @ s.J                     # the partner row
    def rand(s, rank, chiral=None):
        n = s.n; H = cvec(n, n); H = H + H.conj().T; H = H + s.J @ H.conj() @ s.J.T
        if chiral is None: w, V = np.linalg.eigh(H); return V[:, n - rank:] @ V[:, n - rank:].conj().T
        G = np.where(np.equal.outer(s.eps, s.eps), H, 0); out = np.zeros((n, n), complex); Vp = np.linalg.eigh(G + 1e3 * np.diag(s.eps))[1]; minus, plus = Vp[:, :n // 2], Vp[:, n // 2:]; a, b, mix = chiral; k = 0
        for t in mix:
            f = math.cos(t) * plus[:, 2 * k] + math.sin(t) * minus[:, 2 * k]
            for g in (f, -s.J @ f.conj()): out += np.outer(g, g.conj())
            k += 1
        for c, M in ((a, plus), (b, minus)):
            for j in range(c):
                for g in (M[:, 2 * (k + j)], -s.J @ M[:, 2 * (k + j)].conj()): out += np.outer(g, g.conj())
        return out

class History:
    """One gauge field: a filled ket, fixed rows with their spin choices, and paired output lines."""
    def __init__(s, S, Pi, fixed, lines):
        s.S, s.v, s.fixed, s.lines = S, S.fill(Pi), fixed, lines; s.sig = lambda f: 1. if np.abs(f @ S.P).max() > 0 else -1.
        s.ket, s.pos = {}, {}
        outs = [(s.v, )]; W = [s.v]
        for l in reversed(lines): W = [y for x in W for y in (x, S.row(l, x), S.row(S.part(l), x), S.row(l, S.row(S.part(l), x)))]
        PW = s.v
        for l in reversed(lines): PW = PW + s.sig(l) * S.row(l, S.row(S.part(l), PW))
        for j in product((0, 1), repeat=len(fixed)):
            w = W; p = PW
            for f, c in reversed(list(zip(fixed, j))): w = [S.row(S.part(f) if c else f, x) for x in w]
            for f, c in reversed(list(zip(fixed, j))): p = s.sig(f) * S.row(f, S.row(S.part(f), p)) if c else p
            s.ket[j] = np.stack(w); s.pos[j] = p
        s.bar = lambda j: tuple(1 - c for c in j)
    def T(s, rows, j):                                        # full output vector of the ordered word
        w = s.ket[j]
        for f in reversed(rows): w = s.S.row(f, w)
        return s.S.L(w)
    def norm(s, rows, j): return np.linalg.norm(s.T(rows, j))
    def read(s, rows, j):                                     # signed complete pairs of rows
        w = s.pos[j]
        for f in reversed(rows): w = s.sig(f) * s.S.row(f, s.S.row(s.S.part(f), w))
        z = s.S.L(w); assert abs(z.imag) < 1e-8 * (1 + abs(z)); return z.real
    def P(s, *rows): return sum(s.read(rows, j) for j in s.pos)

F8, F12 = Fock(2), Fock(3)
def chirow(S, a, real=False):                                 # a row on one chirality
    f = (rng.normal(size=S.n) + 0j) if real else cvec(S.n); return f * (S.eps == a)
def spinrow(S, a, s0):                                        # real color/site vector times a spin unit vector
    f = np.zeros(S.n, complex); r = rng.normal(size=S.m); base = 0 if a > 0 else 2
    for i in range(S.m): f[4 * i + base + s0] = r[i]
    return f, r
def histories():
    for name, S, Pi in (("generic", F8, F8.rand(4)), ("generic", F12, F12.rand(6)), ("zero vacuum, index 0", F12, F12.rand(6, (1, 1, (.7,)))), ("index 2", F8, F8.rand(2)), ("index -4", F12, F12.rand(10)), ("small Pfaffian", F8, F8.rand(4, (0, 0, (.7, 1.5607))))):
        fixed = [chirow(S, 1), chirow(S, -1)][:2 if S.n == 8 else 1]
        yield name, S, History(S, Pi, fixed, [spinrow(S, 1, 0)[0], spinrow(S, -1, 0)[0]]), Pi

def group_B():
    for name, S, H, Pi in histories():
        n = S.n; J = list(H.pos); tot = lambda f: sum(f(j) for j in J); p0 = H.P()
        for a in (1, -1):
            for trial in range(4):
                x, y = chirow(S, a), chirow(S, a); K = lambda f: S.part(f); vv = cvec(2 ** n); Xop = lambda f, u: S.row(f, u); q = lambda f, u: Xop(f, Xop(K(f), u))
                ok("B1 partner: K^2 = -1, K(ix) = -iKx", near(K(K(x)), -x) and near(K(I * x), -I * K(x)))
                ok("B2 q(Ku) = q(u), q(u)q(Ku) = 0, X(u)^2 = 0", near(q(K(x), vv), q(x, vv)) and near(q(x, q(K(x), vv)) + 1, 1) and near(Xop(x, Xop(x, vv)) + 1, 1))
                z = -K(y); ok("B3 four-phase polarization", near(4 * Xop(x, Xop(y, vv)), q(x + z, vv) - q(x - z, vv) + I * (q(x + I * z, vv) - q(x - I * z, vv))))
                rx = {j: H.read((x,), j) for j in J}; r0 = {j: H.read((), j) for j in J}; Px, Py = H.P(x), H.P(y); tol = 1e-9 * (1 + p0 + Px + Py)
                ok("B4 complete-pair readings are nonnegative", min(list(rx.values()) + list(r0.values())) > -tol, name)
                ok("B5 partner square with full outputs", near(tot(lambda j: H.norm((x, K(x)), j) ** 2) + 1, 1 + tot(lambda j: rx[j] * rx[H.bar(j)]), 1e-8), name)
                ok("B6 readings are quadratic", near(H.P(x + z) + H.P(x - z), 2 * (Px + H.P(z))) and near(H.P(z), Py) and near(H.P(I * z), Py))
                ok("B7 pair bound (1) for each spectator choice", all(H.norm((x, y), j) <= Px + Py + tol for j in J), name)
                ok("B8 one-row square", near(tot(lambda j: H.norm((x,), j) ** 2 + H.norm((K(x),), j) ** 2) + 1, 1 + tot(lambda j: rx[j] * r0[H.bar(j)] + r0[j] * rx[H.bar(j)]), 1e-8))
                ok("B9 deleted rows", all(H.norm((), j) <= p0 + tol and H.norm((y,), j) ** 2 <= 2 * p0 * Py + tol for j in J))
                M = 10 ** rng.uniform(-1, 2); ex, ey = abs(cvec(2)) * 10 ** rng.uniform(-3, 0)
                for j in J: ok("B10 four costs (2)", H.norm((x, y), j) + M * ex * H.norm((y,), j) + M * ey * H.norm((x,), j) + M * M * ex * ey * H.norm((), j) <= 2 * (Px + Py) + 1.5 * M * M * (ex ** 2 + ey ** 2) * p0 + tol)
                for rows in ((x,), (x, chirow(S, -a)), (x, y, chirow(S, -a))):      # Complete (1) followed by square roots
                    allr = list(rows) + H.fixed; bare = History(S, Pi, [], H.lines); lhs = bare.norm(allr, ()); rhs = 0
                    for A in product((0, 1), repeat=len(allr)): up = [r for r, c in zip(allr, A) if c]; dn = [r for r, c in zip(allr, A) if not c]; rhs += math.sqrt(max(bare.P(*up), 0) * max(bare.P(*dn), 0))
                    ok("B11 mixed-chirality word at most the sum of paired roots", lhs <= rhs * (1 + 1e-8) + 1e-8)
        if "index" in name and "0" not in name or name == "generic":       # same-chirality pair has charge two
            x, y = chirow(S, 1), chirow(S, 1); val = abs(S.L(S.row(x, S.row(y, H.v)))); ok("B12 a like-chirality pair has no number at index 0", (val < 1e-9) if name in ("generic", "index -4") else (val > 1e-6), name)
        # local block sum_i b_v psi_{i0} psi_{i1} on one chirality with a real spin-blind output column
        for a in (1, -1):
            base = 0 if a > 0 else 2; sites = [4 * i + base for i in range(S.m)]; e_ = np.eye(n); T1 = [[{j: H.T((e_[s0 + t],), j) for j in J} for t in (0, 1)] for s0 in sites]; Tz = {j: H.T((), j) for j in J}
            reads = [[H.P(e_[s0 + t] + 0j) for t in (0, 1)] for s0 in sites]
            ok("B13 a coordinate and its partner read the same number", all(near(r[0] + 1, r[1] + 1) for r in reads))
            for trial in range(12):
                b = cvec(S.m) * 10 ** rng.uniform(-2, 0); Bm = rng.normal(size=(2, S.m)) * 10 ** rng.uniform(-2, 0); M = 10 ** rng.uniform(0, 2)
                r = np.zeros((S.m, 2, 2, 2), complex)          # r[i, t, k, s] = (C^-1 B^T)_{(i,t),(k,s)}
                for i, s0 in enumerate(sites):
                    for t in (0, 1):
                        for k in (0, 1):
                            for s1 in (0, 1): r[i, t, k, s1] = S.N[s0 + t, s0 + s1] * Bm[k, i]
                ok("B14 the spin entry of the column is 0 or +-B", near(np.abs(r).sum(3), np.abs(Bm.T)[:, None, :]))
                D = (M * abs(b)).max(); R = (M * (Bm ** 2).sum(1)).max(); E = (abs(b)[None] * M * M * Bm ** 2).sum(1); A = [sum(abs(b[i]) * reads[i][t] for i in range(S.m)) for t in (0, 1)]; ok("B15 row energy E_k <= D R", (E <= D * R * (1 + 1e-12)).all())
                for j in J:
                    for k in (0, 1):
                        for t in (0, 1): ok("B16 absolute one-hit bound (3)", M * sum(abs(b[i] * Bm[k, i]) * np.linalg.norm(T1[i][t][j]) for i in range(S.m)) <= A[t] + E[k] * p0 + 1e-9 * (1 + p0))
                    ok("B17 absolute two-hit bound (4)", M * M * sum(abs(b[i] * Bm[0, i] * Bm[1, i]) for i in range(S.m)) * np.linalg.norm(Tz[j]) <= (E[0] + E[1]) * p0 / 2 + 1e-9 * (1 + p0))
                    for (k, s1), (l, s2) in (((0, 0), (1, 1)), ((0, 0), (0, 1)), ((1, 0), (1, 0))):
                        Lk = sum(b[i] * (r[i, 0, k, s1] * T1[i][1][j] - r[i, 1, k, s1] * T1[i][0][j]) for i in range(S.m)); Qk = sum(b[i] * (r[i, 0, k, s1] * r[i, 1, l, s2] - r[i, 1, k, s1] * r[i, 0, l, s2]) for i in range(S.m)) * Tz[j]
                        ok("B18 signed bound (5), zero diagonal", M * np.linalg.norm(Lk) + M * M * np.linalg.norm(Qk) <= A[0] + A[1] + 4 * D * R * p0 + 1e-9 * (1 + p0) and ((k, s1) != (l, s2) or np.linalg.norm(Qk) < 1e-14))
                ee = cvec(S.m, 2); V = (abs(ee) ** 2).sum(0).max() / M
                for k in (0, 1):
                    for s1 in (0, 1): ok("B19 mixed coefficient M|H| <= D(V+R)", M * abs(sum(b[i] * (ee[i, 0] * r[i, 1, k, s1] - ee[i, 1] * r[i, 0, k, s1]) for i in range(S.m))) <= D * (V + R) * (1 + 1e-12))
    for name, S, Pi in (("generic", F8, F8.rand(4)), ("generic", F12, F12.rand(6)), ("index 2", F8, F8.rand(2)), ("zero vacuum", F12, F12.rand(6, (1, 1, (.7,))))):
        H = History(S, Pi, [], [spinrow(S, 1, 0)[0], spinrow(S, -1, 0)[0]]); p0 = H.P()
        for a in (1, -1, 1, -1):                              # sharp cases without spectators
            x, y = chirow(S, a), chirow(S, a); Kx, Ky = S.part(x), S.part(y); Px, Py = H.P(x), H.P(y); nn = lambda *r: H.norm(r, ()) ** 2
            ok("B23 without spectators the norm of q(u) is P(u), and |T_x|^2 = p P(x)", near(1 + H.norm((x, Kx), ()), 1 + Px, 1e-8) and near(1 + nn(x), 1 + p0 * Px, 1e-8) and near(1 + nn(Kx), 1 + p0 * Px, 1e-8), name)
            ok("B24 two-row square", near(1 + nn(x, y) + nn(x, Ky) + nn(Kx, y) + nn(Kx, Ky), 1 + 2 * p0 * H.P(x, y) + 2 * Px * Py, 1e-8), name)
            ok("B25 scaled form |T_xy| <= 2 sqrt(P(x)P(y))", H.norm((x, y), ()) <= 2 * math.sqrt(max(Px * Py, 0)) * (1 + 1e-8) + 1e-8)
    psi, zt = [G({(i,): 1}) for i in range(4)], [G({(i,): 1}) for i in range(4, 8)]       # signs of L_k and Q_kl
    for _ in range(10):
        b, rr = cvec(2), cvec(2, 2, 4); sh = lambda i, t: psi[2 * i + t] + gsum(rr[i, t, k] * zt[k] for k in range(4)); full = gsum(b[i] * (sh(i, 0) * sh(i, 1)) for i in range(2)); want = gsum(b[i] * (psi[2 * i] * psi[2 * i + 1]) for i in range(2))
        for k in range(4): want = want + zt[k] * gsum((b[i] * rr[i, 0, k]) * psi[2 * i + 1] + (-b[i] * rr[i, 1, k]) * psi[2 * i] for i in range(2))
        for k in range(4):
            for l in range(k + 1, 4): want = want + sum(b[i] * (rr[i, 0, k] * rr[i, 1, l] - rr[i, 1, k] * rr[i, 0, l]) for i in range(2)) * (zt[k] * zt[l])
        ok("B20 ordered expansion of the local block", (full + (-1.) * want).size() < 1e-10)
    # color content below weight 7/2 of odd operators: adjoint products, curvature weight 2, derivative 1
    def inv(k):                                               # singlets in the k-th tensor power of spin one
        mult = {0: 1}
        for _ in range(k):
            new = {}
            for j, c in mult.items():
                for q_ in range(abs(j - 1), j + 2): new[q_] = new.get(q_, 0) + c
            mult = new
        return mult.get(0, 0)
    found = [(l, f, d) for l in (1, 3) for f in range(3) for d in range(4) if Q(3, 2) * l + 2 * f + d <= Q(7, 2) and inv(l + f)]; ok("B21 only F lambda is an odd singlet up to weight 7/2", found == [(1, 1, 0)] and 6 * 4 == 24)
    ok("B22 powers of the two column bounds", 1 + 2 * Q(-1, 2) == 0 and 1 + 4 + 2 * Q(-5, 2) == 0)

# ================================================================ C: two bilinears and periodic boxes
class G:                                                      # exterior algebra, keys are increasing tuples
    def __init__(s, d=None): s.d = {k: x for k, x in (d or {}).items() if x != 0}
    def __add__(s, o): r = dict(s.d); [r.__setitem__(k, r.get(k, 0) + x) for k, x in o.d.items()]; return G(r)
    def __rmul__(s, c): return G({k: c * x for k, x in s.d.items()})
    def size(s): return max([abs(x) for x in s.d.values()] or [0.])
    def __mul__(s, o):
        r = {}
        for a, x in s.d.items():
            for b, y in o.d.items():
                if set(a) & set(b): continue
                l = a + b; sg = (-1) ** sum(l[i] > l[j] for i in range(len(l)) for j in range(i + 1, len(l))); k = tuple(sorted(l)); r[k] = r.get(k, 0) + sg * x * y
        return G(r)
def gsum(it):
    out = G()
    for x in it: out = out + x
    return out
same = lambda a, b, tol=1e-9: (a + (-1.) * b).size() < tol * (1 + b.size())

def rows_norm(F):                                             # sup over |u|,|v| <= 1 of the test, attained at signs
    n, m = F.shape[:2]; U = np.array(list(product((-1., 1.), repeat=n)))[: 2 ** (n - 1)]; T = np.einsum("sx,xyk->syk", U, F); V = np.array(list(product((-1., 1.), repeat=m)))
    return np.sqrt((np.einsum("ty,syk->stk", V, T) ** 2).sum(2)).max()

def group_C():
    xi = [G({(i,): 1}) for i in range(2)]; n = 4
    for _ in range(12):
        ps = [G({(2 + i,): 1}) for i in range(n)]; w = [skew(n), skew(n)]; f = cvec(2, n); e = [gsum(f[j, i] * xi[j] for j in range(2)) for i in range(n)]
        form = lambda a, M, c: gsum(M[i, k] * (a[i] * c[k]) for i in range(n) for k in range(n)); B = [.5 * form(ps, M, ps) for M in w]; r = [.5 * form(e, M, e) for M in w]; L = [form(e, M, ps) for M in w]
        sh = [e[i] + ps[i] for i in range(n)]; tot = [.5 * form(sh, M, sh) for M in w]; ok("C1 shifted bilinear = B + L + r", all(same(tot[i], B[i] + L[i] + r[i]) for i in (0, 1)) and same(form(ps, w[0], e), L[0]))
        ell = lambda i, j: gsum((f[j] @ w[i])[k] * ps[k] for k in range(n)); S = ell(0, 1) * ell(1, 0) + (-1.) * (ell(0, 0) * ell(1, 1)); pr = tot[0] * tot[1]
        two = G({k: x for k, x in pr.d.items() if 0 in k and 1 in k}); rr = [f[0] @ M @ f[1] for M in w]; X12 = xi[0] * xi[1]
        ok("C2 two-label coefficient r1 B2 + r2 B1 + S", same(two, X12 * (rr[0] * B[1] + rr[1] * B[0] + S)))
        ok("C3 the exchange of the two fields swaps the assignments", same(S, (-1.) * (ell(0, 0) * ell(1, 1)) + ell(0, 1) * ell(1, 0)))
        t = r[0]; y = tot[1]; ok("C4 inverse of a sublist subtraction, repeated labels vanish", same((G({(): 1}) + t) * ((G({(): 1}) + (-1.) * t) * y), y) and (r[0] * r[1]).size() < 1e-12)
        q = [gsum(cvec(1)[0] * G({(6 + k,): 1}) for k in range(3)) for _ in range(n)]; ok("C5 the mixed part loses the factor 1/2", same(form(q, w[0], e), form(e, w[0], q)) and same(.5 * form([e[i] + q[i] for i in range(n)], w[0], [e[i] + q[i] for i in range(n)]), r[0] + form(e, w[0], q) + .5 * form(q, w[0], q)))
        ra, sa = gsum(c * z for c, z in zip(cvec(3), [G({(6 + k,): 1}) for k in range(3)])), gsum(c * z for c, z in zip(cvec(3), [G({(6 + k,): 1}) for k in range(3)])); xa, ya = ps[0], ps[1]
        ok("C6 open slots (x+r)(y+s)-xy = ry-sx+rs", same((xa + ra) * (ya + sa) + (-1.) * (xa * ya), ra * ya + (-1.) * (sa * xa) + ra * sa))
    for _ in range(8):                                        # same site, equal physical directions, three frame choices
        U = cvec(4, 4); W = np.linalg.inv(U); O = np.linalg.qr(rng.normal(size=(3, 3)))[0]; al, be = rng.choice(4, 2, replace=False); ps = [[G({(3 * i + c,): 1}) for c in range(3)] for i in range(4)]
        ell = lambda s_, k: gsum((U[s_, i] * O[k, c]) * ps[i][c] for i in range(4) for c in range(3)); S = gsum(ell(be, k) * ell(al, k) + (-1.) * (ell(al, k) * ell(be, k)) for k in range(3)); M = np.outer(U[al], U[be]) - np.outer(U[be], U[al])
        want = gsum((M[j, i] - M[i, j]) * (ps[i][c] * ps[j][c]) for i in range(4) for j in range(i + 1, 4) for c in range(3))
        ok("C7 completeness and the surviving minor M_ji - M_ij", same(S, want) and near((M * np.outer(W[:, al], W[:, be])).sum(), 1) and np.abs(M.T - M).max() > 1e-6)
    lt = lambda a, b: int(a < b)
    for n in range(1, 15):
        for R in range(0, n + 3):
            for i in range(n):
                for j in range(n):
                    clo = min((i - j) % n, (j - i) % n) <= R
                    ok("C8 packet's periodic test is the circular distance", clo == ((i <= j + R and j <= i + R) or n + i <= j + R or n + j <= i + R))
                    if 2 * R < n: ok("C9 box formula from five order terms", int(clo) == lt(i, j + R + 1) - lt(i + R, j) + lt(i + n, j + R + 1) + 1 - lt(i + R, j + n) and max(i + n, j + R + 1, i + R, j + n) <= 2 * n)
                    else: ok("C10 every pair is close when 2R >= n", clo)
            if n > 1: ok("C11 at most 2R+1 neighbours per axis", max(sum(min((i - j) % n, (j - i) % n) <= R for j in range(n)) for i in range(n)) == min(2 * R + 1, n))
    for trial in range(40):                                   # exact test norms of small vector-valued arrays
        n = 5 if trial % 2 else 4; F = rng.normal(size=(n, n, 3)) * 10 ** rng.uniform(-1, 1, size=(n, n, 1)); L = rows_norm(F); keep = lambda m: rows_norm(F * np.asarray(m, float)[:, :, None]); p, q = rng.integers(0, 2, n), rng.integers(0, 2, n)
        ok("C12 agreeing predicates cost one", keep(np.equal.outer(p, q)) <= L * (1 + 1e-12) and keep(np.multiply.outer(p, q)) <= L * (1 + 1e-12)); a, b = rng.integers(0, 8, n), rng.integers(0, 8, n)
        ok("C13 equal tags cost one", keep(np.equal.outer(a, b)) <= L * (1 + 1e-12)); ok("C14 a k-bit order costs k", keep(np.less.outer(a, b)) <= 3 * L * (1 + 1e-12))
        rec = np.less.outer(a // 2, b // 2) + np.equal.outer(a // 2, b // 2) * np.multiply.outer(a % 2 == 0, b % 2 == 1); ok("C15 binary recursion of the order", (rec == np.less.outer(a, b)).all())
        k = 1 + int(math.log2(2 * n)); ok("C16 all values are k-bit integers", 2 ** k > 2 * n)
        for R in range(n):
            m = np.array([[min((i - j) % n, (j - i) % n) <= R for j in range(n)] for i in range(n)]); ok("C17 one periodic axis costs at most 1+4k", keep(m) <= (1 + 4 * k) * L and keep(~m) <= (2 + 4 * k) * L)
    H = np.array([[1., 1], [1, -1]]); [H := np.kron(H, [[1, 1], [1, -1]]) for _ in range(2)]; F = H[:, :, None]; ok("C18 masks are not free: a sign array gains by a mask", rows_norm(F * (H > 0)[:, :, None]) > rows_norm(F) * 1.3)
    for n in (1, 2, 7, 50, 10 ** 3, 10 ** 6):
        for rho in (.05, .3, 1.): k = 1 + int(math.log2(2 * n)); ok("C19 logarithm absorbed in any loss", (1 + 4 * k) ** 4 <= (5 + 16 / (rho * math.log(2))) ** 4 * (2 * n) ** rho)
    for _ in range(200):
        a = 10 ** rng.uniform(-9, 0); d = rng.uniform(0, .25); R = math.floor(a ** (.75 + d) / a); ok("C20 near count (2R+1)^4 <= 81 a^(4d-1)", (2 * R + 1) ** 4 <= 81 * a ** (4 * d - 1) * (1 + 1e-12))
    v, r5, eq, col = Q(-4), Q(5, 2), Q(3, 2), Q(5, 2); loc = {0: Q(4, 5), 1: Q(9, 5), 2: Q(4, 5)}; lin = Q(-6, 5); mul = 1 + v + eq + col      # exponents: volume, ordinary row, equation, column
    ok("C21 near sum and its balance", 2 * r5 + v == 1 and 1 + (4 * Q(1, 5) - 1) == loc[2]); ok("C22 split Eq/raw", v + 1 + col + loc[1] == Q(13, 10) and Q(13, 10) + lin == Q(1, 10)); ok("C23 near box of the split", r5 + 1 + col == 6 and v + 6 + 4 * Q(1, 5) - 1 == Q(9, 5))
    ok("C24 one-field double hit", mul == 1 and 1 + loc[0] == Q(9, 5) and Q(9, 5) + lin == Q(3, 5) and mul - 1 == 0 and mul + lin == Q(-1, 5)); ok("C25 open letters", mul + loc[1] == Q(14, 5) and 2 * mul == 2 and 2 + loc[0] == Q(14, 5))
    rr2 = 1 + v + 2 * col; ok("C26 two raw hits with an untouched field", rr2 == 2 and rr2 + (1 + v) + loc[1] == Q(4, 5) and rr2 + (1 + v) + mul == 0)
    for g in (Q(0), Q(1, 5), Q(3, 10), Q(4, 5)): ok("C27 thresholds of an independent gain", ((g - Q(1, 5)) > 0) == (g > Q(1, 5)) and ((1 + g >= Q(9, 5) and g - Q(1, 5) >= Q(3, 5) and 2 + g >= Q(14, 5) and g >= Q(4, 5)) == (g >= Q(4, 5))))
    ok("C28 (E) is the gain 4/5", Q(8, 5) / 2 == Q(4, 5)); ok("C29 external half forms", 1 + v + 2 * col == 2 and Q(-1, 2) + Q(1, 2) == 0)
    r_ = [G({(i,): 1}) for i in range(4)]; c_ = [G({(4 + i,): 1}) for i in range(4)]; T = lambda z, tau: tau * G({(): 1}) + z[0] * z[1] * z[2] * z[3]; s_ = [r_[i] + c_[i] for i in range(4)]
    for tau in (0., 1e-3, 1.):
        one = r_[0] * T(s_, tau); two = r_[0] * r_[1] * T(s_, tau); ok("C30 four-generator counterexample", (s_[0] * T(s_, 0.)).size() == 0 and abs((s_[0] * T(s_, tau)).size() - tau) < 1e-15 and one.d[(0, 4, 5, 6, 7)] == 1 and two.d[(0, 1, 4, 5, 6, 7)] == 1 )
        zero_c = lambda g: G({k: x for k, x in g.d.items() if all(i < 4 for i in k)}); ok("C31 setting the other species to zero recovers the wedge", same(zero_c(one), r_[0] * T(r_, tau)))
    for n in (2, 4, 6):
        a = .37 / n; B = np.full((1, n ** 4), a ** 2.5); d = n * a; ok("C32 one-output column example", near(abs(B).sum(0).max(), a ** 2.5) and near(abs(B).sum(), d ** 4 * a ** -1.5) and near(np.linalg.norm(B), d * d * a ** .5))

# ================================================================ D: marks, the quarter and the counts
up2 = lambda j: (j + 1) // 2
grade = lambda h, j: h + up2(j)
D_ = lambda h, j: grade(h, j) + j % 2
def partitions(mask):                                         # set partitions of a bitmask
    if not mask: yield (); return
    low = mask & -mask; rest = mask ^ low; s = rest
    while True:
        for p in partitions(rest ^ s): yield (low | s,) + p
        if not s: break
        s = (s - 1) & rest

def group_D1():                                               # LOCAL: exponents
    for h, j, h2, j2 in product(range(7), repeat=4):
        gain = D_(h, j) + D_(h2, j2) - D_(h + h2, j + j2); ok("D1 subadditivity, three powers on joining odd and odd", gain == (3 if j % 2 and j2 % 2 else 0))
    for h, j in product(range(14), repeat=2):
        ok("D2 thresholds 2h+j >= 9 and >= 7", (grade(h, j) > 4) == (2 * h + j >= 9) and (grade(h, j) > 3) == (2 * h + j >= 7))
        n = h + j
        for ha, ja in product(range(h + 1), range(j + 1)):
            for k in (0, 1): ok("D3 terminal exponent (L3)", min(k, n) - h - 2 * j <= k - D_(ha, ja))
            if n >= 4 and n % 2 == 0 and ja % 2 == 0: ok("D4 first line of (L4), an even number of marked ordinary labels", -n - j + max(Q(0), 4 - Q(n, 2)) <= -j <= -D_(0, ja))
            if n >= 3 and n % 2: ok("D5 second line of (L4)", 1 - n - j + max(Q(0), 4 - Q(n + 1, 2)) <= 3 - D_(ha, ja))
        if n == 2 and h == 0: ok("D6 ordinary pair costs one power", -n - j + max(Q(0), 4 - Q(n, 2)) == -1 == -D_(0, 2))
        if n in (3, 5, 7) or (n > 7 and n % 2): ok("D7 odd blocks", 1 - n - j + max(Q(0), 4 - Q(n + 1, 2)) == {3: -j, 5: -3 - j}.get(n, 1 - n - j))
    ok("D8 four equations and one ordinary label", 2 * 4 + 1 == 9 and D_(3, 1) == 5 and 4 - 5 == -1)
    NO = -10 ** 6                                             # max-plus reconstruction of the numerical factor on explicit lists
    for size in range(1, 7):
        for types in sorted({tuple(sorted(t)) for t in product((0, 1, 2, 3), repeat=size)}):     # 0 eq, 1 eq marked, 2 ord, 3 ord marked
            full = (1 << size) - 1; cnt = lambda m: [sum((m >> i) & 1 for i in range(size) if types[i] == t) for t in range(4)]
            H = {}; J = {}; mk = {}; mo = {}
            for m in range(full + 1): c = cnt(m); H[m], J[m], mk[m], mo[m] = c[0] + c[1], c[2] + c[3], c[1], c[3]
            term = {m: -H[m] - 2 * J[m] for m in H}
            def logv(m):
                n = H[m] + J[m]
                if n % 2 or mk[m] or mo[m] % 2: return NO
                if n == 2: return -1 if J[m] == 2 else (0 if H[m] == 1 else NO)
                return max(-J[m], term[m])
            expo = lambda f, m: max(sum(f(b) for b in p) for p in partitions(m)); V = {m: (expo(logv, m) if m else 0) for m in range(full + 1)}; Vi = {m: (expo(lambda b: term[b] if (H[b] + J[b]) % 2 == 0 else NO, m) if m else 0) for m in range(full + 1)}
            subs = lambda m: [s for s in range(m + 1) if s & m == s]; conv = lambda f, g: {m: max(f[s] + g[m ^ s] for s in subs(m)) for m in range(full + 1)}
            Dm = {m: D_(mk[m], mo[m]) for m in range(full + 1)}; ok("D9 vacuum reading pays D(A)", all(V[m] <= -Dm[m] for m in V)); S0 = conv(V, Vi); Y0 = conv(S0, term); ok("D10 first line of (L1)", all(S0[m] <= -Dm[m] and Y0[m] <= -Dm[m] for m in S0))
            def s1(m):
                n = H[m] + J[m]; return NO if n % 2 == 0 else (-J[m] if n == 1 else 1 - n - J[m] + max(0, 4 - (n + 1) // 2))
            tu = {m: min(1, H[m] + J[m]) - H[m] - 2 * J[m] for m in H}; ins = conv({m: s1(m) if m else NO for m in H}, term); core = {m: max(tu[m], ins[m]) for m in H}; YU = conv(S0, core); ok("D11 second line of (L1)", all(YU[m] <= 3 - Dm[m] for m in YU))
            marked = [1 << i for i in range(size) if types[i] in (1, 3)]; raw = {m: max([YU[m]] + [(3 if types[b.bit_length() - 1] == 1 else 2) + Y0[m ^ b] for b in marked if m & b]) for m in H}; ok("D12 third line of (L1)", all(raw[m] <= 4 - Dm[m] for m in raw))
            for b in marked:
                val = (3 if types[b.bit_length() - 1] == 1 else 2) - 3 + Y0[full ^ b]; lead = types[b.bit_length() - 1] == 1 and mk[full] == 1 and mo[full] == 0
                if not lead: ok("D13 after a^3 only a single marked equation survives", val <= -1)

def group_D2():                                               # CLOVER: the quarter
    def torus(L):                                             # position space curl on the periodic lattice
        sh = (L,) * 4; N = L ** 4; ix = np.arange(N).reshape(sh); step = lambda a, mu, s=1: np.roll(a, -s, axis=mu); planes = list(combinations(range(4), 2)); C = np.zeros((6 * N, 4 * N))
        for p, (m, n) in enumerate(planes):
            for x, xm, xn in zip(ix.ravel(), step(ix, m).ravel(), step(ix, n).ravel()): r = p * N + x; C[r, m * N + x] += 1; C[r, n * N + xm] += 1; C[r, m * N + xn] -= 1; C[r, n * N + x] -= 1
        return ix, planes, C
    gm = lambda L: np.exp(2j * np.pi * np.arange(L) / L)
    def fourier(L):
        z = np.stack(np.meshgrid(*[gm(L)] * 4, indexing="ij")); c = z - 1; b = 1 - 1 / z; x = abs(c) ** 2; Dt = x.sum(0); inv = np.where(Dt > 1e-12, 1 / np.where(Dt > 1e-12, Dt, 1), 0); face = lambda m, n: [(-c[n] if a == m else c[m] if a == n else 0 * Dt) for a in range(4)]
        def Hw(nu, w): r = [0 * Dt + 0j for _ in range(4)]; [r.__setitem__(a, r[a] + .5 * (1 + 1 / z[nu]) * w(x[mu]) * b[mu] * f) for mu in range(4) if mu != nu for a, f in enumerate(face(mu, nu))]; return r
        neg = lambda m, n: [f / (z[m] * z[n]) for f in face(m, n)]; clo = lambda m, n: [(1 + 1 / z[m]) * (1 + 1 / z[n]) / 4 * f for f in face(m, n)]; cov = lambda A, B: sum((A[a] * B[a].conj() * inv).mean() for a in range(4)); return Hw, neg, clo, cov, x, z
    q = lambda x: 1 - x / 4; one = lambda x: 1 + 0 * x
    for L in (3, 4, 5, 6, 8):
        Hw, neg, clo, cov, x, z = fourier(L); x1 = abs(gm(L) - 1) ** 2; ok("D14 one-dimensional moments 2 and 6", near([x1.mean(), (x1 ** 2).mean()], [2, 6])); X, Y = neg(0, 1), neg(0, 2); e12 = lambda n, a: float(n == 0) - float(n == a)
        for nu in range(4):
            for f, nm in ((X, 1), (Y, 2)):
                ok("D15 Wilson 1/2 and clover 1/8 on every torus, both faces", near(cov(Hw(nu, one), f), .5 * e12(nu, nm)) and near(cov(Hw(nu, q), f), .125 * e12(nu, nm)), (L, nu))
            diff = [a - b / 4 for a, b in zip(Hw(nu, q), Hw(nu, one))]; ok("D16 the difference sees neither face nor any centered clover", near([cov(diff, g) for g in [X, Y] + [clo(*p) for p in combinations(range(4), 2)]], np.zeros(8)) and near([cov(Hw(nu, one), clo(*p)) for p in combinations(range(4), 2)], np.zeros(6)))
        ok("D17 orientation: exchanging the axes reverses the face", near(cov(neg(1, 0), X), -cov(X, X)) and near(cov(X, X).real, .5 * (1 - L ** -4.)))
        for w in (lambda t: np.cos(t), lambda t: t ** 2 - 1, q): ok("D18 general weight: <q><x w>/2", near(cov(Hw(0, w), X), .5 * q(x1).mean() * (x1 * w(x1)).mean()))
        ok("D19 central factor", near((z[0] - 1 / z[0]) * (1 + 1 / z[0]) / 4, q(x[0]) * (1 - 1 / z[0])))
    for L in (3, 4):                                          # the same from the action in position space
        ix, planes, C = torus(L); N = L ** 4; U, s, Vt = np.linalg.svd(C, full_matrices=False); P = U[:, s > 1e-9]; cov = lambda f, g: (f @ P) @ (P.T @ g); at = lambda *k: ix[tuple(np.mod(k, L))]
        ok("D20 rank of the curl", (s > 1e-9).sum() == 3 * (N - 1)); sg = lambda m, n: (planes.index((m, n)), 1.) if m < n else (planes.index((n, m)), -1.)
        def unit(p, x): v = np.zeros(6 * N); v[p * N + x] = 1; return v
        X, Y = unit(0, at(-1, -1, 0, 0)), unit(1, at(-1, 0, -1, 0))
        def clover(m, n, x): p, s_ = sg(m, n); return s_ / 4 * sum(unit(p, at(*(np.array(x) - np.array([(i if a == m else 0) + (j if a == n else 0) for a in range(4)])))) for i in (0, 1) for j in (0, 1))
        for nu in range(4):
            e = np.eye(4, dtype=int); wil = -.5 * sum(C[:, nu * N + at(*(-k * e[nu]))] for k in (0, 1)); clo = sum(.5 * (clover(mu, nu, e[mu]) - clover(mu, nu, -e[mu])) for mu in range(4) if mu != nu); sgn = lambda a: float(nu == 0) - float(nu == a)
            ok("D21 position space: gradient of the action and central clover divergence", near([cov(wil, X), cov(wil, Y), cov(clo, X), cov(clo, Y)], [.5 * sgn(1), .5 * sgn(2), .125 * sgn(1), .125 * sgn(2)]), (L, nu))
    pauli = [np.array([[0, 1], [1, 0]]), np.array([[0, -I], [I, 0]]), np.array([[1, 0], [0, -1]])]; L = 3; ix = np.arange(81).reshape((3,) * 4); A = rng.normal(size=(4, 81, 3))
    def links(t): v = t * A; r = np.linalg.norm(v, axis=2)[..., None, None]; return np.cos(r) * np.eye(2) + I * np.sin(r) / r * np.einsum("mxa,aij->mxij", v, np.array(pauli))
    def leafsum(t, m, n, x0):                                 # four oriented leaves around x0
        U = links(t); at = lambda k: ix[tuple(np.mod(k, 3))]; e = np.eye(4, dtype=int); x0 = np.array(x0)
        def hop(x, a, s): return (U[a, at(x)], x + e[a]) if s > 0 else (U[a, at(x - e[a])].conj().T, x - e[a])
        tot = 0
        for seq in (((m, 1), (n, 1), (m, -1), (n, -1)), ((n, 1), (m, -1), (n, -1), (m, 1)), ((m, -1), (n, -1), (m, 1), (n, 1)), ((n, -1), (m, 1), (n, 1), (m, -1))):
            x = x0; M = np.eye(2)
            for a, s in seq: h, x = hop(x, a, s); M = M @ h
            tot = tot + M - M.conj().T
        return tot / 8
    lin = lambda m, n, x0: sum(sum(c * A[a, ix[tuple(np.mod(np.array(x0) - np.array([(i if b == m else 0) + (j if b == n else 0) for b in range(4)]) + np.array(o), 3))]] for c, a, o in ((1, m, np.zeros(4, int)), (1, n, np.eye(4, dtype=int)[m]), (-1, m, np.eye(4, dtype=int)[n]), (-1, n, np.zeros(4, int)))) for i in (0, 1) for j in (0, 1)) / 4
    for m, n in combinations(range(4), 2):
        F1, F2 = leafsum(1e-3, m, n, (1, 0, 2, 1)), leafsum(5e-4, m, n, (1, 0, 2, 1)); want = I * np.einsum("a,aij->ij", lin(m, n, (1, 0, 2, 1)), np.array(pauli)); e1, e2 = np.abs(F1 / 1e-3 - want).max(), np.abs(F2 / 5e-4 - want).max(); ok("D22 the 1/8 clover linearizes to the mean of four faces", e1 < 5e-2 and near(e1 / e2, 2, .1), (e1, e2))
    cols = 400000; g1, g2 = rng.normal(size=(2, cols, 3)); g1, g2 = np.concatenate([g1, -g1]), np.concatenate([g2, g2])
    for rho in (.25, .5):                                     # Maxwell and Rayleigh readings, one-color variance 1/2
        X = g1 / math.sqrt(2); Y = rho * X + math.sqrt((1 - rho ** 2) / 2) * g2; nx = np.linalg.norm(X, axis=1); e = X / nx[:, None]; b = Y - e * (e * Y).sum(1)[:, None]; nb = np.linalg.norm(b, axis=1); f = b / nb[:, None]
        ok("D23 E|X| = 2/sqrt(pi) and the perpendicular mean", abs(nx.mean() - 2 / math.sqrt(math.pi)) < 2e-3 and abs(nb.mean() - math.sqrt(math.pi * (1 - rho ** 2)) / 2) < 2e-3)
        for rX, rY in ((.5, .5), (-.5, 0.), (0., -.5)):       # H regressed on the two faces
            det = 1 - rho ** 2; cx, cy = 2 * (rX - rho * rY) / det, 2 * (rY - rho * rX) / det; Hh = cx * X + cy * Y; mean = lambda h: (Hh * h).sum(1).mean()
            ok("D24 table of Gamma: X, e, f, n", abs(mean(X) - 3 * rX) < 6e-3 and abs(mean(e) - 4 * rX / math.sqrt(math.pi)) < 6e-3 and abs(mean(f) - math.sqrt(math.pi / det) * (rY - rho * rX)) < 6e-3 and abs(mean(np.cross(e, f))) < 6e-3)
    b6, b4, E2, O3 = 0, 0, 1, Q(1, 4); ok("D25 leading row (1, 0, -3/4, 1/4) from the three identities", O3 - (E2 + b6 + b4) == Q(-3, 4) and 3 + Q(3, 2) == Q(1, 2) + 4)

def group_D3():                                               # PROOF: contraction, designations, counts, widths
    p = lambda k: 4 * (k + 1) + 8 * max(4 - 2 * k, 0); ok("D26 root prices (36, 24, 12, 16)", [p(k) for k in range(4)] == [36, 24, 12, 16])
    for k, root in ((0, -4), (1, -2), (2, 0), (3, 0)):
        for j in range(k + 1): ok("D27 price of a hit pattern", Q(-1, 2) + Q(j, 2) - Q(k - j, 2) + root == j - Q(p(k), 8))
    path, eqa, orda = Q(3, 8), Q(-1) + Q(5, 2), Q(5, 2); ok("D28 path credits", (path, path + eqa, path + orda) == (Q(3, 8), Q(15, 8), Q(23, 8)) and (Q(1, 2) + eqa, Q(1, 2) + orda) == (2, 3) and Q(1, 2) + 2 - Q(1, 4) == Q(9, 4) and 2 - Q(1, 4) == Q(7, 4))
    ok("D29 examples 3/8 and 1/4, open grid case", 15 - p(2) == 3 and 15 + 3 - p(3) == 2 and 16 - p(3) == 0 and 15 - p(3) == -1)
    tab, grid = ((0, 13), (1, 9), (2, 6), (4, 1), (5, 0)), ((0, 10), (1, 7), (2, 5), (4, 1), (5, 0))
    for e, u in product(range(9), range(18)):
        for (ce, cu), t in (((15, 3), tab), ((16, 4), grid)):
            worst = min(ce * max(e - (k - j), 0) + cu * max(u - j, 0) + 8 * j - p(k) for k in range(4) for j in range(k + 1)); ok("D30 count tables", (worst > 0) == any(e >= a and u >= b for a, b in t), (e, u, worst))
        for k in range(4): ok("D31 worst assignment at fixed k", min(15 * max(e - (k - j), 0) + 3 * max(u - j, 0) + 8 * j for j in range(k + 1)) >= 15 * max(e - k, 0) + 3 * u)
        ok("D32 three inequalities", (5 * e + u >= 13 and 5 * max(e - 1, 0) + u >= 9 and 5 * max(e - 3, 0) + u >= 6) == any(e >= a and u >= b for a, b in tab))
    th = [Q(i, 16) for i in range(17)]; ok("D33 leaf with a given target", min(Q(1, 2) + 2 * t - min(4 * t, Q(1, 4)) for t in th) == path)
    kinds = [("g", t) for t in (Q(0), Q(1, 8), Q(1, 2), Q(7, 8), Q(1))] + [("r", Q(1)), ("c", Q(1))]
    for s in (2, 3, 4, 5):
        for cyc in product(kinds, repeat=s):
            if cyc[0] != min(cyc): continue
            n = sum(k != "c" for k, _ in cyc); mt = min(t for _, t in cyc); best = None
            for i in range(s):                                # the box whose outgoing arrow is dropped
                if cyc[i][1] != mt: continue
                val = Q(n, 2) + 2 * sum(t for _, t in cyc) - 4 * mt - Q(1, 4) * sum(cyc[(l + 1) % s][0] == "r" for l in range(s) if l != i); best = val if best is None else max(best, val)
            ok("D34 cycles pay 3/8 per path, 1/2 without rays", best >= path * n and (any(k == "r" for k, _ in cyc) or best >= Q(n, 2)), cyc)
    for A in range(1, 6):                                     # designations: forward, inverse, plateau
        eta = [Q(int(x), 7) for x in rng.integers(0, 8, A)]; pr = lambda S, f: math.prod([f(eta[i]) for i in S] or [Q(1)]); all_ = range(A); subs = lambda S: [c for r in range(len(S) + 1) for c in combinations(S, r)]
        ok("D35 forward and inverse sums", sum(pr(d, lambda x: -x) for d in subs(all_)) == pr(all_, lambda x: 1 - x) and sum(pr(d, lambda x: x) * pr([i for i in all_ if i not in d], lambda x: 1 - x) for d in subs(all_)) == 1)
        K = {c: Q(int(rng.integers(-9, 10)), 3) for c in subs(all_)}; sg = lambda B, L: tuple(sorted(B + L)); rest = lambda B: [i for i in all_ if i not in B]; Kp = {B: sum(pr(L, lambda x: -x) * K[sg(B, L)] for L in subs(rest(B))) for B in K}
        ok("D36 Near (5) inverts Near (4) on the insertion array", all(K[B] == sum(pr(L, lambda x: x) * Kp[sg(B, L)] for L in subs(rest(B))) for B in K))
        for D in subs(all_): ok("D37 inverse term expands into designations containing D", pr(D, lambda x: x) * pr(rest(D), lambda x: 1 - x) == sum(pr(D, lambda x: x) * pr(L, lambda x: -x) for L in subs(rest(D))))
        eta[0] = Q(1); ok("D38 an inverse term missing a consumed label vanishes on the plateau, a forward term need not", all(pr(D, lambda x: x) * pr(rest(D), lambda x: 1 - x) == 0 for D in subs(all_) if 0 not in D) and pr((), lambda x: -x) == 1)
    gain = Q(3, 8); ok("D39 broad-leg thresholds", -2 + gain + 2 * Q(13, 16) == 0 and -1 + gain + 2 * Q(5, 16) == 0 and -2 + Q(15, 8) + 2 * Q(1, 16) == 0 and -1 + 2 * Q(1, 2) == 0)
    for _ in range(60):                                       # Triple (1) at p = infinity and the leader sum (10)
        n = int(rng.integers(3, 14)); hs = 3. ** np.arange(n); a = hs[-1] ** -1.; f0 = abs(rng.normal(size=(3, n))) * rng.uniform(0, 1, (3, n)) ** 3; f0 /= np.linalg.norm(f0, axis=1)[:, None]
        h0 = int(rng.integers(0, n)); ok("D40 supremum of a broad leg", (f0[0, h0:] / hs[h0:] ** 2).sum() <= 9 / math.sqrt(80) * hs[h0] ** -2. * (1 + 1e-12))
        for sv in ((1, 0, 0), (Q(1, 2), Q(1, 2), 0), (1, 1, 0), (Q(2, 3),) * 3, (2, 0, 0)):
            s = np.array([float(t) for t in sv]); ds = s.sum(); f = (a * hs)[None] ** -s[:, None] * f0; Fn = np.linalg.norm(f, axis=1); bl = np.array([[math.sqrt(sum((hs[k] / hs[i]) ** (2 * s[l]) * f[l, k] ** 2 for k in range(i + 1))) for i in range(n)] for l in range(3)])
            budget = np.sqrt(np.cumsum(f0 ** 2, axis=1)); ok("D41 partial counting budgets", near(budget, (a * hs)[None] ** s[:, None] * bl, 1e-9))
            val = sum((hs ** (ds - 2) * f[i] * bl[(i + 1) % 3] * bl[(i + 2) % 3]).sum() for i in range(3)); geo = max(1 / math.sqrt(1 - 9. ** -t) for t in s if t > 0)
            if ds == 1: cst = 3 * 1.5
            elif (s > 0).sum() >= 2: cst = 3 * geo
            else: cst = 3 * geo * math.sqrt(n)
            ok("D42 leader sum (10) within the stated bound", val <= cst * Fn.prod() * (1 + 1e-9), (sv, val / Fn.prod(), cst))
    for i, j, k in product(range(5), repeat=3): ok("D43 one leader for every width triple", [(j <= i and k <= i), (i < j and k <= j), (i < k and j < k)].count(True) == 1)
    for s in (.05, .5, 2.): ok("D44 weight 1/j at side 3^-j/32 leaves every positive weighted norm", all(2 * s * (math.log(32) + j * math.log(3)) - 2 * math.log(j) > j * s for j in (10 ** 3, 10 ** 4, 10 ** 5)) and sum(1 / j ** 2 for j in range(1, 999)) < math.pi ** 2 / 6)
    v = 1 / np.arange(1, 10 ** 6 + 1); cs = np.cumsum(v); ok("D45 critical average of a fixed square-summable row", cs[10 ** 6 - 1] / 10 ** 3 < .02 < cs[99] / 10)
    for _ in range(100):
        V1, V2, V3 = abs(rng.normal(size=(3, 50))); l, m = rng.integers(0, 50, 2); val = (V1 * np.roll(V2, -l) * np.roll(V3, -m)).sum(); ok("D46 Hoelder with one supremum and at exponent three", val <= V1.max() * np.linalg.norm(V2) * np.linalg.norm(V3) and val <= math.prod((x ** 3).sum() ** (1 / 3) for x in (V1, V2, V3)))

if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C", "D1", "D2", "D3"]
    for g in which: globals()["group_" + g]()
    for k in sorted(COUNT, key=lambda s: (s[0], int(s[1:].split()[0]))): print(f"{COUNT[k]:6d}  {k}")
    print(f"PASS {sum(COUNT.values())} checks in {len(COUNT)} groups")
