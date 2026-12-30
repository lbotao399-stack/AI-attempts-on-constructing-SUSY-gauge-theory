#!/usr/bin/env python3
"""Independent checks for the pair slot and boundary spectrum packet of PR #1589.

The lattice operator is built from the U01 definition (gamma matrices, spin
seams on all four axes, real adjoint links). No file of the packet is imported.
Needs NumPy. Deterministic. Prints one line per group, as each part ends.
With arguments, runs only those parts, for example `check_slots.py A C D E F`.
Part B holds the lattice eigensolves and takes nearly all of the time.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import math, os, sys, time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"): os.environ.setdefault(_v, "2")   # small matrices, many threads are slower
import numpy as np

COUNT = {}
def ok(group, cond, info=""):
    COUNT.setdefault(group, 0)
    if not cond:
        print("FAIL", group, info); sys.exit(1)
    COUNT[group] += 1
rng = np.random.default_rng(15892)
I = 1j
nrm = lambda A: np.linalg.norm(A, 2)
herm = lambda A: A.conj().T

# ------------------------------------------------ the finite half overlap
GAM = np.array([[[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]], [[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]],
                [[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]], [[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]], complex)
CHI = np.diag([1, 1, -1, -1]).astype(complex)
SJ = np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,1],[0,0,-1,0]], complex)
SIG = np.array([[[0,1],[1,0]], [[0,-I],[I,0]], [[1,0],[0,-1]]], complex)

def polar_block(X):
    U, s, Vh = np.linalg.svd(X); return (np.eye(X.shape[-1]) + U @ Vh) / 2, s

def helix_heights(N, p, u, charge, alpha=(0, 0, 0, 0)):
    """All heights of one charge for angles (u cos, u sin, p, 0) + alpha + pi/N,
    by exact Fourier reduction in directions 1, 2, 4. The seam stays in the links."""
    x3 = np.arange(N); th = np.array([u * np.cos(np.pi * x3 / 2), u * np.sin(np.pi * x3 / 2), p + 0 * x3, 0. * x3])
    th = th + np.pi / N + np.array(alpha)[:, None]
    out = []
    q = 2 * np.pi * np.arange(N) / N + np.pi / N            # antiperiodic momenta
    sh = np.zeros((N, N), complex)
    for i in range(N): sh[i, (i + 1) % N] = (-1 if i == N - 1 else 1) * np.exp(I * charge * th[2, i])
    e = np.eye(4); X0 = np.kron(np.eye(N), 3 * e)
    X0 = X0 - np.kron((sh + herm(sh)) / 2, e) + np.kron((sh - herm(sh)) / 2, GAM[2])
    def hop(mu, k):
        z = np.exp(I * (q[k] + charge * th[mu])); return np.kron(np.diag(-z.real), e) + np.kron(np.diag(I * z.imag), GAM[mu])
    h = {mu: [hop(mu, k) for k in range(N)] for mu in (0, 1, 3)}
    Xs = np.array([X0 + h[0][a] + h[1][b] + h[3][c] for a in range(N) for b in range(N) for c in range(N)])
    D, s = polar_block(Xs)
    return np.sort(np.linalg.svd(D, compute_uv=False).ravel()), s.min()

def pair(p, u):
    d = 1 - math.cos(u); return np.array([[d - np.exp(-I * p), I * math.sin(u)], [I * math.sin(u), d - I * np.exp(I * p)]])
def phase(p, u):
    U, _, Vh = np.linalg.svd(pair(p, u)); w = np.linalg.eigvals(U @ Vh); z = w[np.argmin(abs(w + 1))]
    return float(-np.angle(-z))                              # eigenvalue is -exp(-i f)
def root(u):
    d = 1 - math.cos(u); a, b = -3 * d, 0.0
    for _ in range(80):
        m = (a + b) / 2
        if phase(m, u) > 0: b = m
        else: a = m
    return (a + b) / 2

def group_A():
    for mu in range(4):
        for nu in range(4): ok("A1 Clifford and chirality", np.allclose(GAM[mu] @ GAM[nu] + GAM[nu] @ GAM[mu], 2 * (mu == nu) * np.eye(4)) and np.allclose(CHI @ GAM[mu], -GAM[mu] @ CHI))
    ok("A1 Clifford and chirality", all(np.allclose(GAM[j][:2, 2:], -I * SIG[j]) for j in range(3)) and np.allclose(GAM[3][2:, :2], np.eye(2)))
    for N in (4, 8, 12):
        for _ in range(3 if N == 4 else 1):
            r = .25 / N; p, u = rng.uniform(-r, r), rng.uniform(.3, 1) * r * 1.5
            for c in (1, -1):
                h, gap = helix_heights(N, p, u, c)
                want = np.sort(np.repeat([abs(math.sin(phase(p, u) / 2)), abs(math.sin(phase(-p, u) / 2))], 2))
                ok("A2 low heights of the lattice equal the pair formula, two per charge", np.abs(h[:4] - want).max() < 1e-12, (N, h[:4], want))
                ok("A3 all other heights stay above c/N", h[4] * N > 1.5 and gap > .7, (N, h[4] * N, gap))
    for _ in range(40):
        p, u = rng.uniform(-.2, .2), rng.uniform(1e-3, .3); d = 1 - math.cos(u)
        ok("A4 phase at zero amplitude", abs(phase(p, 0.) - p) < 1e-13)
        ok("A5 first order phase p + 3d/2", abs(phase(p, u) - p - 1.5 * d) < 3 * (abs(p) + d) ** 2)
        M = pair(p, u); w = np.linalg.det(M); a = abs(w); w /= a; L = math.sqrt(np.trace(herm(M) @ M).real + 2 * a)
        adj = lambda m: np.array([[m[1, 1], -m[0, 1]], [-m[1, 0], m[0, 0]]])
        U, _, Vh = np.linalg.svd(M); ok("A6 two by two polar formula", np.allclose((M + w * adj(herm(M))) / L, U @ Vh, atol=1e-13))
        M0 = pair(0, u); ok("A7 determinant and norm at p = 0", abs(np.linalg.det(M0) - (I + (1 - I) * d)) < 1e-14 and abs(np.trace(herm(M0) @ M0).real - 2 - 2 * d) < 1e-14)
    for u in (.02, .05, .1, .2):
        d = 1 - math.cos(u); r = root(u)
        ok("A8 root and the other branch", abs(r + 1.5 * d) < 4 * d * d and abs(phase(-r, u) - 3 * d) < 8 * d * d)
        dd = 1e-6; g = np.linalg.det(np.eye(2) + (lambda U, s, V: U @ V)(*np.linalg.svd(pair(0, math.acos(1 - dd))))) / dd
        ok("A9 defect derivative 3(1+i)/2", abs(g - 1.5 * (1 + I)) < 1e-4)
    for N in (4, 8):
        u = .6 / N; h = np.sort(np.concatenate([helix_heights(N, root(u), u, c)[0] for c in (1, -1)])); d = 1 - math.cos(u)
        ok("A10 exactly one zero quartet at the static root", h[3] < 1e-12 and abs(h[4] - 1.5 * d) < 5 * d * d and np.ptp(h[4:8]) < 1e-12 and h[8] * N > 1.5, h[:9])
    val = []
    for N in (4, 8, 16, 32):                                  # one Fourier column of the flat inverse
        tot = []
        for off in (0., np.pi / N):
            q = 2 * np.pi * np.arange(N) / N + off; S = np.zeros((N,) * 4); W = -np.ones((N,) * 4)
            for ax in range(4):
                sh = [1] * 4; sh[ax] = N; S = S + np.sin(q).reshape(sh) ** 2; W = W + (1 - np.cos(q)).reshape(sh)
            h2 = (1 + W / np.sqrt(W * W + S)) / 2; m = h2 > 1e-14
            ok("A11 one zero of the flat symbol", m.sum() == N ** 4 - (off == 0)); tot.append((1 / h2[m]).sum() / N ** 4)
        val.append(max(tot))
    ok("A12 column norm of the flat inverse is bounded in N", max(val) < 4 and abs(val[-1] - val[-2]) < .2, val)

# ------------------------------------------------ the lattice N = 4 without Fourier reduction
N = 4; V = N ** 4
SITES = np.array(list(product(range(N), repeat=4)))
IDX = {tuple(s): i for i, s in enumerate(SITES)}
FWD = np.array([[IDX[tuple((s + np.eye(4, dtype=int)[m]) % N)] for m in range(4)] for s in SITES]).T
SEAM = np.where(SITES == N - 1, -1., 1.).T
def su2(v):
    v = np.asarray(v, float); t = np.linalg.norm(v, axis=-1)[..., None, None]
    return np.cos(t) * np.eye(2) + I * np.sinc(t / np.pi) * np.einsum("...a,aij->...ij", v, SIG)
def adj(U): return .5 * np.einsum("aij,...jk,bkl,...il->...ab", SIG, U, SIG, U.conj()).real
def signed_wilson(S, fwd):
    """chi X for transports S[mu, site, color, color] to the forward neighbour fwd[mu]."""
    n, c = S.shape[1], S.shape[2]; H = np.zeros((n, 4, c, n, 4, c), complex); x = np.arange(n); e = np.eye(4)
    for s in range(4): H[x, s, :, x, s, :] += 3 * CHI[s, s] * np.eye(c)
    for m in range(4):
        for s, t in product(range(4), repeat=2):
            f, b = -(CHI @ (e - GAM[m]))[s, t] / 2, -(CHI @ (e + GAM[m]))[s, t] / 2
            if f: np.add.at(H, (x, s, slice(None), fwd[m], t), f * S[m])
            if b: np.add.at(H, (fwd[m], s, slice(None), x, t), b * S[m].conj().transpose(0, 2, 1))
    return H.reshape(4 * n * c, 4 * n * c)
class Half:
    """D = (1 + chi sign(chi X)) / 2 with its low right singular space."""
    def __init__(s, S, fwd=FWD):
        s.n = S.shape[1]; s.c = S.shape[2]; s.H = signed_wilson(S, fwd); s.w, s.Z = np.linalg.eigh(s.H)
        s.g = np.kron(np.kron(np.ones(s.n), np.diag(CHI).real), np.ones(s.c)); T = s.g[:, None] * ((s.Z * np.sign(s.w)) @ herm(s.Z)); s.Dm = (np.eye(len(T)) + T) / 2
    def low(s, k):
        # D + D* commutes with the chirality, so each half is diagonalized alone.
        A = (s.Dm + herm(s.Dm)) / 2; v, W = [], []
        for sign in (1, -1):
            j = np.flatnonzero(s.g == sign); a, B = np.linalg.eigh(A[np.ix_(j, j)]); m = min(k + 1, len(j)); C = np.zeros((len(A), m), complex); C[j] = B[:, :m]; v.append(a[:m]); W.append(C)
        v, W = np.concatenate(v), np.hstack(W); i = np.argsort(v, kind="stable"); v, W = v[i], W[:, i]
        _, h, vh = np.linalg.svd(s.Dm @ W[:, :k], full_matrices=False)
        return h[::-1], W[:, :k] @ herm(vh)[:, ::-1], np.sqrt(max(v[k], 0))
def angles(u, alpha):
    x3 = SITES[:, 2]; th = np.array([u * np.cos(np.pi * x3 / 2), u * np.sin(np.pi * x3 / 2), 0. * x3, 0. * x3]); return th + np.pi / N + np.array(alpha)[:, None]
def charged(th, c): return Half((SEAM * np.exp(I * c * th))[..., None, None])

def group_B():
    for x in np.concatenate([np.linspace(.5, 8, 12), -np.linspace(.7, 7.5, 6)]):
        y, c, tot, z = x / 16, 1., 0., 1.                     # the defining polarity series on scalars
        for k in range(20000): tot += c * z; c *= (k + .5) / (k + 1); z *= 1 - y * y
        ok("B1 defining series is the sign", abs(y * tot - np.sign(x)) < 1e-8)
    u = .3; r = root(u); th0 = angles(u, (0, 0, r, 0)); want = abs(math.sin(phase(-r, u) / 2)); ker = {}
    v = np.zeros((4, V, 3)); v[..., 2] = th0 / 2; full = Half(SEAM[..., None, None] * adj(su2(v))); h, _, nxt = full.low(8)
    ok("B2 full lattice at the static root, one zero quartet", h[3] < 1e-10 and np.abs(h[4:8] - want).max() < 1e-10 and nxt > .6, h)
    for c in (1, -1):
        O = charged(th0, c); h, W, nxt = O.low(4); ker[c] = W[:, :2]
        ok("B3 two zero slots per charge, normal operator", h[1] < 1e-10 and np.abs(h[2:] - want).max() < 1e-10 and nrm(herm(O.Dm) @ ker[c]) < 1e-10)
    eps = 1e-3
    def speed(th, K, links):
        out = []
        for c in (1, -1):
            d = np.zeros((4, V)); d[3, links] = eps; out.append(herm(K[c]) @ (charged(th + d, c).Dm - charged(th - d, c).Dm) @ K[c] / (2 * eps))
        return out
    us = .12; ths = angles(us, (0, 0, root(us), 0)); a1 = max(map(nrm, speed(th0, ker, slice(None)))); a2 = max(map(nrm, speed(ths, {c: charged(ths, c).low(4)[1][:, :2] for c in (1, -1)}, slice(None))))
    ok("B4 all temporal links together have speed above 1/3, tending to 1/2", min(a1, a2) > 1 / 3 and abs(a2 - .5) < .2 * abs(a1 - .5) + 1e-3, (a1, a2))
    cand = [(IDX[(0, 0, x3, 1)],) for x3 in range(N)]; sp = [speed(th0, ker, list(e)) for e in cand]; i = int(np.argmax([max(map(nrm, b)) for b in sp])); e, Bs = cand[i][0], sp[i]
    ok("B5 some single link has speed at least 1/(3V)", max(map(nrm, Bs)) >= 1 / (3 * V)); hs2 = sum(np.linalg.norm(b) ** 2 for b in Bs)
    def quartet(t, th):
        d = np.zeros((4, V)); d[3, e] = t; return np.sort(np.concatenate([charged(th + d, c).low(4)[0][:2] for c in (1, -1)]))
    t = .08; vp, vm = quartet(t, th0), quartet(-t, th0)
    ok("B6 the low slots move as one height", np.ptp(vp) < 1e-11 and np.ptp(vm) < 1e-11 and abs(vp[0] - vm[0]) < 1e-11)
    ok("B7 curvature of the squared height", abs(2 * vp[0] ** 2 / t ** 2 / (hs2 / 2) - 1) < .02 and hs2 / 2 >= 1 / (18 * V * V))
    for dp in (1e-4, -3e-4):
        th1 = angles(u, (0, 0, r + dp, 0)); g = [quartet(x, th1)[0] for x in (-.08, -.04, 0, .04, .08)]
        ok("B8 detuned height is even in the link angle", abs(g[0] - g[4]) < 1e-11 and abs(g[1] - g[3]) < 1e-11, g)
        ok("B9 detuned height has a positive interior minimum", 0 < g[2] < g[1] < g[0], g)
    for R in (.3,):                                       # the same link in a general SU(2) direction
        w = rng.normal(size=3); w *= R / np.linalg.norm(w); L = su2(v); L[3, e] = su2(w) @ L[3, e]; h, _, _ = Half(SEAM[..., None, None] * adj(L)).low(8)
        ok("B10 one link keeps both quartets degenerate", np.ptp(h[:4]) < 1e-11 and np.ptp(h[4:]) < 1e-11); ok("B11 one-link displacement of the heights is at most C R/V", max(h[0], abs(h[4] - want)) < 2 * R / V, h)

    # exact symmetry blocks: links that depend on x3 and y = x1 + x2 + x4 mod 4 only.
    # A uniform phase pi/4 per link replaces the seams; the low charged slots of both signs share block (0, 0).
    x3, y = np.divmod(np.arange(16), 4); f1 = 4 * x3 + (y + 1) % 4; fwd = np.array([f1, f1, 4 * ((x3 + 1) % 4) + y, f1]); tw = np.exp(-I * np.pi * (y + x3) / 2)
    def block(Y, al, k1=0, k2=0, only=False):
        hel = np.array([u * np.cos(np.pi * x3 / 2), u * np.sin(np.pi * x3 / 2), 0. * x3, 0. * x3]); v = np.zeros((4, 16, 3)); v[..., 2] = (hel + np.pi / N + np.array(al)[:, None]) / 2
        ph = np.exp(I * (np.pi / N + np.pi / 2 * np.array([k1, k2, 0, 0]))); S = ph[:, None, None, None] * adj(Y @ su2(v)); return signed_wilson(S, fwd) if only else Half(S, fwd)
    Jv = lambda f: (tw[:, None, None] * np.einsum("st,xta->xsa", CHI @ SJ, f.reshape(16, 4, 3).conj())).ravel()
    one = np.broadcast_to(np.eye(2), (4, 16, 2, 2))
    allh = np.sort(np.concatenate([block(one, (0, 0, r, 0), a, b).low(12)[0] for a in range(4) for b in range(4)]))
    ok("B12 blocks reproduce the full lattice", allh[3] < 1e-10 and np.abs(allh[4:8] - want).max() < 1e-10 and allh[8] > .6)
    def newton(Y, al, steps):
        al = np.array(al, float)
        for _ in range(steps):
            O = block(Y, al); h, W, _ = O.low(8); P = W[:, :4]; w, U = np.linalg.eigh(herm(P) @ (O.g[:, None] * P)); f = P @ U
            p = np.stack([f[:, 2], Jv(f[:, 2])], 1); m = np.stack([f[:, 0], Jv(f[:, 0])], 1); q = lambda M: np.array([M[0, 0].real, M[0, 0].imag, M[1, 0].real, M[1, 0].imag])
            A, B = herm(O.Z) @ (O.g[:, None] * m), herm(O.Z) @ p; sg = np.sign(O.w); K = np.where(sg[:, None] != sg[None], 2 * sg[:, None] / (abs(O.w)[:, None] + abs(O.w)[None]), 0); Jm = np.zeros((4, 4))
            for i in range(4):                                # exact first derivative of the sign function
                d = np.zeros(4); d[i] = 1e-4; dH = (block(Y, al + d, only=True) - block(Y, al - d, only=True)) / 2e-4; Jm[:, i] = q(herm(A) @ (K * (herm(O.Z) @ dH @ O.Z)) @ B / 2)
            if h[0] < 1e-11: break
            st = -np.linalg.solve(herm(Jm) @ Jm + 1e-3 * h[0] * np.eye(4), Jm.T @ q(herm(m) @ O.Dm @ p)); al = al + st * min(1, .03 / np.linalg.norm(st))
        return al, h, Jm, w
    d = 1 - math.cos(u); dirs = [np.array(x, float) for x in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, -1))] + [rng.normal(size=3) for _ in range(6)]
    for x in dirs:                                            # the Abelian family vanishes on a surface, not at points
        x = x / np.linalg.norm(x); sgn = lambda R: block(one, (*(R * x), 0)).low(8)[0][0]
        lo, hi = .5 * d, 3 * d
        for _ in range(48):                                   # golden section on the lowest height, whose zero is V shaped
            m1, m2 = hi - .618034 * (hi - lo), lo + .618034 * (hi - lo)
            if sgn(m1) < sgn(m2): hi = m2
            else: lo = m1
        h = block(one, (*(lo * x), 0)).low(8)[0]; ok("B13 diagonal links: a zero in every direction b, |b| near 3d/2, fifth height positive", h[3] < 1e-9 and h[4] > .02 and abs(lo / (1.5 * d) - 1) < .15, (x, lo, h[:5]))
    for seed, amp in ((3, .03), (10, .06), (16, .06), (17, .1)):   # genuinely non-Abelian slices, both charges mixed
        g = np.random.default_rng(seed); A = amp * g.normal(size=(4, 16, 3)); Y = su2(A); found = []; ball = .35
        def point(shell):
            x = g.normal(size=4); return x * ball * (1 if shell else g.uniform() ** .25) / np.linalg.norm(x)
        ok("B14 sampled boundary of the ball stays invertible along the homotopy", min(block(su2(t * A), point(True)).low(8)[0][0] for t in (0, .25, .5, .75, 1) for _ in range(12)) > .04)
        scan = sorted((point(False) for _ in range(160)), key=lambda x: block(Y, x).low(8)[0][0])
        for start, x in enumerate(scan):                      # from the lowest points of a scan of the whole ball
            if start >= 8 and abs(sum(z[1] for z in found)) == 2: break
            al, h, Jm, w = newton(Y, x, 40)
            if h[0] < 1e-9 and np.linalg.norm(al) < ball:
                ok("B15 zero on a non-Abelian slice: one quartet, two of each chirality, fifth height positive", h[3] < 1e-9 and h[4] > 1e-3 and np.allclose(np.sort(w), [-1, -1, 1, 1]), h[:5])
                if all(np.linalg.norm(al - z[0]) > 1e-5 for z in found): found.append((al, np.sign(np.linalg.det(Jm)), np.linalg.svd(Jm, compute_uv=False)[-1]))
        ok("B16 zeros found in the ball, signed count two", len(found) >= 2 and abs(sum(z[1] for z in found)) == 2, (seed, [(z[0].round(3), z[1], z[2]) for z in found]))
        ok("B17 isolated and nondegenerate", min(z[2] for z in found) > 1e-3)

# ------------------------------------------------ strip estimates on one closed orbit
def group_C():
    M = 40000; x = np.arange(M) * 2 * np.pi / M; mean = lambda f: float(f.mean())
    def trig(k):
        a, b = rng.normal(size=k), rng.normal(size=k); j = np.arange(1, k + 1)[:, None]
        f = (a[:, None] * np.cos(j * x) + b[:, None] * np.sin(j * x)).sum(0); d1 = (j * (b[:, None] * np.cos(j * x) - a[:, None] * np.sin(j * x))).sum(0)
        return f, d1, -(j ** 2 * (a[:, None] * np.cos(j * x) + b[:, None] * np.sin(j * x))).sum(0)
    for _ in range(300):
        f, f1, f2 = trig(int(rng.integers(1, 5))); K = (np.abs(f).max() * 1.05) ** 2 * rng.uniform(1, 3)
        v, S, XS = f * f / K, 2 * f * f1 / K, 2 * (f1 * f1 + f * f2) / K             # squared height with zeros
        g, g1, _ = trig(3); sc = np.abs(g).max() * rng.uniform(1, 2); W, XW = 1 + g / sc, g1 / sc
        m, Xm = (1 - v) * W, (1 - v) * XW - S * W; r = 10 ** rng.uniform(-4, 0)
        A = m * S / (S * S + r); XA = Xm * S / (S * S + r) + m * XS * (r - S * S) / (S * S + r) ** 2
        num = (np.roll(A, -1) - np.roll(A, 1)) / (2 * x[1])
        if r > .03: ok("C1 derivative of the regularized flux", np.abs(num - XA).max() < 1e-3 * (1 + np.abs(XA).max()))
        cost = mean(np.maximum(-XA, 0)); a, b = np.sort(rng.uniform(0, v.max(), 2)); E = (v >= a) & (v <= b); tol = 1e-3
        ok("C2 closed strip", mean(m * E) <= mean(m * r / (S * S + r) * E) + (b - a) * cost + tol)
        ok("C3 steep part costs twice the transport", mean(m * E * (S * S >= r)) <= 2 * (b - a) * cost + tol)
        cuts = np.sort(rng.uniform(0, v.max(), 6)); Eu = sum(((v >= cuts[i]) & (v <= cuts[i + 1])) for i in (0, 2, 4)) > 0; Lw = sum(cuts[i + 1] - cuts[i] for i in (0, 2, 4))
        ok("C4 finite union charges the derivative once", mean(m * Eu) <= mean(m * r / (S * S + r) * Eu) + Lw * cost + tol)
        AW = W * S / (S * S + r); XAW = XW * S / (S * S + r) + W * XS * (r - S * S) / (S * S + r) ** 2
        k = np.maximum(0, 1 - np.abs(v - .3) / .15); j = np.maximum(0, 1 - np.abs(v - .6) / .2) * rng.uniform(0, 2)
        y = np.linspace(0, 1, 20001); pp = (1 - y) * np.maximum(0, 1 - np.abs(y - .3) / .15) - y * np.maximum(0, 1 - np.abs(y - .6) / .2) * (j.max() / max(np.maximum(0, 1 - np.abs(v - .6) / .2).max(), 1e-300) if j.max() > 0 else 0)
        P = np.concatenate([[0], np.cumsum((pp[1:] + pp[:-1]) / 2) * (y[1] - y[0])]); pv = np.interp(v, y, P)
        ok("C5 buffer version", mean(k * m) <= mean(j * v * W) + mean(k * m * r / (S * S + r)) + mean(np.maximum(-pv * XAW, 0)) + tol)
        i0, i1 = np.sort(rng.integers(0, M, 2)); seg = slice(i0, i1 + 1); dx = x[1]
        if i1 - i0 > 100: ok("C6 cut segment with endpoint charge", (m * E)[seg].sum() * dx <= (m * r / (S * S + r) * E)[seg].sum() * dx + (b - a) * (np.maximum(-XA, 0)[seg].sum() * dx + max(A[i1], 0) + max(-A[i0], 0)) + 20 * dx)
    # atom at zero is not lost: flat stretch
    v = np.maximum(0, np.abs(x - np.pi) - 1) ** 3; S = 3 * np.maximum(0, np.abs(x - np.pi) - 1) ** 2 * np.sign(x - np.pi); E = v <= 0
    ok("C7 a zero atom sits in the untransported term", abs(mean(1. * E) - mean(1. / (S * S + 1) * E)) < 1e-12 and mean(1. * E) > .3)
    for tau in (.5, 2., 10., 40.):
        z = np.linspace(-1, 1, 400001); w = np.exp(tau * z) * (1 - z * z) * .75; I1 = float(((w[1:] + w[:-1]) / 2).sum() * (z[1] - z[0]))
        ok("C8 ball average of an exponential", abs(I1 / (3 * (tau * math.cosh(tau) - math.sinh(tau)) / tau ** 3) - 1) < 1e-6)
    for q in (1.5, 2., 4.):
        lm = lambda t: math.log(1.5 / t ** 2 * (1 - 1 / t)) + t               # leading part for large t, times (1 + O(e^-2t))
        rat = [math.exp(lm(q * t) / q - lm(t)) / t ** (2 * (1 - 1 / q)) for t in (1e3, 1e4, 1e5)]
        ok("C9 norm to mean ratio grows as tau^(2(1-1/q))", abs(rat[2] / rat[1] - 1) < 1e-2 and rat[2] > 0)
    for al, qq, p in product((Q(1), Q(1, 2), Q(2)), (Q(3, 2), Q(2), Q(4)), (Q(5, 2), Q(3))):
        iq = 1 - 1 / qq; Lam = al * iq - (p - 2)                              # exponents of N and log N
        ok("C10 growth exponents", 4 * al * iq - Lam == 3 * al * iq + p - 2 and al * iq / 2 + Lam == Q(3, 2) * al * iq - (p - 2))
    A = 20.; h = 1e-7; d, p = 22 * A * h / 3, -9 * A * h
    ok("C11 base heights Ah and 10Ah", abs((p + 1.5 * d) / 2 / (A * h) - 1) < 1e-9 and abs((-p + 1.5 * d) / 2 / (A * h) - 10) < 1e-9)

# ------------------------------------------------ finite projections
def cvec(*s): return rng.normal(size=s) + I * rng.normal(size=s)
def ran(A, tol=1e-8):
    U, s, _ = np.linalg.svd(A, full_matrices=False); return U[:, s > tol]
def meet_perp(A, B):                                          # A with orthonormal columns, minus directions seen by B
    if A.shape[1] == 0: return A
    _, s, vh = np.linalg.svd(herm(B) @ A) if B.shape[1] else (0, np.zeros(0), np.eye(A.shape[1]))
    s = np.concatenate([s, np.zeros(A.shape[1] - len(s))]); return A @ herm(vh)[:, s < 1e-8]
def floor(A, B):                                              # least norm of B* x over unit x in A
    if A.shape[1] == 0: return np.inf
    return np.linalg.svd(herm(B) @ A, compute_uv=False)[-1] if A.shape[1] <= B.shape[1] else 0.
def setup(p, m):
    d = p + m; P = np.eye(d)[:, :p].astype(complex); Qm = np.eye(d)[:, p:].astype(complex); return d, P, Qm
pr = lambda A: A @ herm(A)
def comp(A): U, _, _ = np.linalg.svd(np.hstack([A, np.zeros((len(A), max(0, len(A) - A.shape[1])))])); return U[:, A.shape[1]:]

def group_D():
    for _ in range(200):                                       # counts, energy and the paired floor
        p, m, f = int(rng.integers(3, 9)), int(rng.integers(2, 7)), int(rng.integers(1, 8)); d, P, Qm = setup(p, m); f = min(f, d - 1)
        F = ran(cvec(d, f))
        if rng.random() < .6:                                 # force some pure plus, pure minus and missing directions
            a, b = int(rng.integers(0, min(3, p, f))), 0; b = int(rng.integers(0, min(3, m, f - a + 1)))
            X = [np.linalg.qr(cvec(p, p))[0], np.linalg.qr(cvec(m, m))[0]]; F = np.hstack([P @ X[0][:, :a], Qm @ X[1][:, :b]])
            rest = f - a - b; lim = min(p - a, m - b, rest)
            if lim > 0: F = np.hstack([F, ran(np.hstack([P @ X[0][:, a:], Qm @ X[1][:, b:]]) @ cvec(p - a + m - b, lim))])
        f = F.shape[1]; PP, FF, E = pr(P), pr(F), np.eye(d); QQ = E - PP; D = PP @ FF + QQ @ (E - FF)
        ok("D1 overlap as two reflections", nrm(D - (E + (2 * PP - E) @ (2 * FF - E)) / 2) < 1e-12)
        x = cvec(d); ok("D2 energy identity", abs(np.linalg.norm(D @ x) ** 2 - np.linalg.norm(FF @ PP @ x) ** 2 - np.linalg.norm((E - FF) @ QQ @ x) ** 2) < 1e-9)
        Z, Mi = meet_perp(P, F), meet_perp(Qm, comp(F)); ok("D3 kernel split and index", Z.shape[1] - Mi.shape[1] == p - f and d - np.linalg.matrix_rank(D, 1e-8) == Z.shape[1] + Mi.shape[1])
        c = floor(meet_perp(Qm, Mi), comp(F)); s = np.linalg.svd(D, compute_uv=False); s = s[s > 1e-8]
        if np.isfinite(c) and len(s): ok("D4 reduced minus floor passes to the full reduced space", s[-1] >= min(c, 1) - 1e-9, (s[-1], c))
        l1, l2 = [np.sort(w[(w > 1e-8) & (w < 1 - 1e-8)]) for w in (np.linalg.eigvalsh(herm(P) @ FF @ P), np.linalg.eigvalsh(herm(Qm) @ (E - FF) @ Qm))]
        ok("D5 interior eigenvalues pair", len(l1) == len(l2) and np.allclose(l1, l2, atol=1e-8))
    def old(p, m, c):                                          # occupied space of codimension four with floor c on minus
        d, P, Qm = setup(p, m); k = p - 4; th = np.concatenate([[math.acos(c)], rng.uniform(0, math.acos(c), k - 1)])
        a, b = np.linalg.qr(cvec(p, p))[0], np.linalg.qr(cvec(m, m))[0]
        H = P @ a[:, :k] * np.cos(th) + Qm @ b[:, :k] * np.sin(th)
        return d, P, Qm, H
    for _ in range(200):
        c = rng.uniform(.15, .95); s = math.sqrt(1 - c * c); d, P, Qm, H = old(4 + int(rng.integers(1, 4)), 5, c); cc = floor(Qm, comp(H))
        ok("D6 constructed old floor", abs(cc - c) < 1e-9)
        Hc = comp(H); C = cvec(Hc.shape[1], H.shape[1]); b = rng.uniform(.05, .98) * c / s; C *= b / nrm(C); F = ran(H + Hc @ C); t = 1 / math.sqrt(1 + b * b); de = b * t
        ok("D7 graph slope is the chord", abs(nrm(pr(F) - pr(H)) - de) < 1e-9)
        ok("D8 new opposite floor", floor(Qm, comp(F)) >= t * c - de * s - 1e-10)
        Z0, Z = meet_perp(P, H), meet_perp(P, F); g = np.linalg.svd(herm(Z) @ Z0, compute_uv=False)
        ok("D9 four and zero, Gram floor 1 - d^2/c^2", Z.shape[1] == 4 and g[-1] ** 2 >= 1 - (de / c) ** 2 - 1e-10 and abs((1 - (de / c) ** 2) - (c * c - s * s * b * b) / (c * c * (1 + b * b))) < 1e-12)
    for _ in range(60):                                        # explicit sharp graphs, eight plus and eight minus slots
        c = rng.uniform(.15, .95); s = math.sqrt(1 - c * c); d, P, Qm = setup(8, 8); v = c * P[:, :4] + s * Qm[:, :4]; w = -s * P[:, :4] + c * Qm[:, :4]
        b = rng.uniform(.05, .97) * c / s; t = 1 / math.sqrt(1 + b * b)
        F = ran(np.hstack([v[:, :2] + b * w[:, :2], v[:, 2:]])); G = ran(np.hstack([v[:, :2] - b * w[:, :2], v[:, 2:]]))
        fl = min(floor(Qm[:, :4], comp(F)), floor(Qm[:, :4], comp(G))); ok("D10 angular floor attained", abs(fl - (c - s * b) * t) < 1e-9)
        r = s * b * b / c; q = math.sqrt(b * b - r * r); F = ran(np.hstack([v[:, :2] + r * w[:, :2] + q * P[:, 4:6], v[:, 2:]])); Z = meet_perp(P, F); g = np.linalg.svd(herm(Z) @ P[:, 4:8], compute_uv=False) ** 2
        ok("D11 Gram floor attained with two unit eigenvalues", abs(g[-1] - (1 - b * b * t * t / c / c)) < 1e-9 and abs(g[-2] - g[-1]) < 1e-9 and abs(g[1] - 1) < 1e-9)
        b = c / s; F = ran(np.hstack([v[:, :2] + b * w[:, :2], v[:, 2:]])); G = ran(np.hstack([v[:, :2] - b * w[:, :2], v[:, 2:]]))
        cnt = sorted((meet_perp(P, X).shape[1], meet_perp(Qm, comp(X)).shape[1]) for X in (F, G)); ok("D12 at chord c one sign gives six and two, the other four and zero", cnt == [(4, 0), (6, 2)] and abs(nrm(pr(F) - pr(v)) - c) < 1e-9)
        for X in (F, G): ok("D13 old columns stay independent at the endpoint", np.linalg.svd(herm(meet_perp(P, X)) @ P[:, 4:8], compute_uv=False)[-1] > 1e-6)
        r = b * rng.uniform(.5, .999); q = math.sqrt(b * b - r * r); X = ran(np.hstack([v[:, :2] + r * w[:, :2] + q * P[:, 4:6], v[:, 2:]])); g = np.linalg.svd(herm(meet_perp(P, X)) @ P[:, 4:8], compute_uv=False)[-1] ** 2
        ok("D14 no uniform Gram floor at the endpoint", abs(g - s * s * (b - r) / (s * s * (b - r) + b + r)) < 1e-9 and meet_perp(Qm, comp(X)).shape[1] == 0 and abs(nrm(pr(X) - pr(v)) - c) < 1e-9)
        dd = rng.uniform(c, 1) * .999 + .001 * 1; b2 = dd / math.sqrt(1 - dd * dd); r = c / s; X = ran(np.hstack([v[:, :2] + r * w[:, :2] + math.sqrt(b2 * b2 - r * r) * P[:, 4:6], v[:, 2:]])); Z = meet_perp(P, X)
        ok("D15 beyond the chord a column is lost at four and zero", Z.shape[1] == 4 and np.linalg.svd(herm(Z) @ P[:, 4:8], compute_uv=False)[-1] < 1e-8)
    for _ in range(200):                                       # exact six/two graphs and trial six/two
        d, P, Qm = setup(9, 7); rk = int(rng.integers(0, 3)); n0 = Qm[:, :2]; th = rng.uniform(0, .9, 3); H = np.hstack([n0, P[:, :3] * np.cos(th) + Qm[:, 2:5] * np.sin(th)]); Hc = comp(H)
        cc = floor(meet_perp(Qm, n0), comp(H)); C = cvec(Hc.shape[1], 5)
        if rk < 2:
            C[:, :2] = herm(Hc) @ (Qm[:, 5:7] @ cvec(2, 2)) * 0 + 0
            if rk == 1: C[:, 0] = cvec(Hc.shape[1])
        C *= .8 * cc / math.sqrt(1 - .64 * cc * cc) / max(nrm(C), 1e-300); F = ran(H + Hc @ C); U = meet_perp(F, n0); K = meet_perp(P, ran(pr(P) @ U)); r = np.linalg.matrix_rank(herm(K) @ Hc @ C[:, :2], 1e-7)
        ok("D16 graph from six and two, effective rank gives the counts", K.shape[1] == 6 and r == rk and (meet_perp(P, F).shape[1], meet_perp(Qm, comp(F)).shape[1]) == (6 - r, 2 - r), (r, rk))
        X = np.linalg.qr(cvec(9, 9))[0]; a = P @ X; e = .3 * (np.arange(2) < rk); B = Qm[:, :2]
        F = ran(np.hstack([B * np.cos(e) + a[:, :2] * np.sin(e), a[:, 6:9] * np.cos(th) + Qm[:, 2:5] * np.sin(th)])); K = meet_perp(P, ran(pr(P) @ meet_perp(F, B))); R = ran(pr(K) @ pr(F) @ B); r = R.shape[1]
        Z = meet_perp(P, F); ok("D17 trial data, counts and the kernel as a complement", K.shape[1] == 6 and r == rk and (Z.shape[1], meet_perp(Qm, comp(F)).shape[1]) == (6 - r, 2 - r) and nrm(pr(K) - pr(R) - pr(Z)) < 1e-7)

def group_E():
    # the finite call site: hypotheses measured on random instances, conclusions tested
    used = strong = 0
    for _ in range(1500):
        n = float(rng.choice([1, 1, 2, 3, 6])); p, m = 6 + int(rng.integers(1, 4)), 4 + int(rng.integers(0, 3)); k = p - 6; d, P, Qm = setup(p, m); A, B = P[:, :6], Qm[:, :2]; k = min(k, m - 2)
        if p - 6 != k: continue
        eps = 10 ** rng.uniform(-4, -2.6); X = np.linalg.qr(cvec(6, 6))[0]; lo = 1 / (6 * n); si = np.concatenate([[lo * 1.0001], rng.uniform(lo, 1, k - 1)]); co = np.sqrt(1 - si ** 2)
        F0 = np.hstack([B + eps / n * A @ X[:, :2] @ np.diag(rng.uniform(.04, 1., 2)), P[:, 6:6 + k] * si + Qm[:, 2:2 + k] * co]); N0 = np.zeros((d, d), complex); N0[:6, 6:6 + k] = cvec(6, k) * rng.uniform(0, .5) * eps / n
        F = ran(F0 + (N0 + 0) @ F0 + .1 * eps / n * rng.random() * cvec(*F0.shape)); FF, E = pr(F), np.eye(d); D = pr(P) @ FF + pr(Qm) @ (E - FF)
        if floor(P[:, 6:], F) < lo or floor(Qm[:, 2:], comp(F)) < lo: continue
        t = n * max(nrm(FF @ A), nrm((E - FF) @ B)); res = n * np.linalg.svd(herm(A) @ D @ B, compute_uv=False)[-1]
        e = min(32 * res, .25)
        g = floor(Qm, comp(F)); Z = meet_perp(P, F); sv = np.linalg.svd(D, compute_uv=False); sv = sv[sv > 1e-9][-1]
        if 12 * (e + 32 * t) * t <= e:
            used += 1; ok("E1 compressed response gives e/(64n), opposite and reduced", g >= e / (64 * n) - 1e-12 and sv >= e / (64 * n) - 1e-12 and Z.shape[1] == 4)
            tr = np.linalg.svd(herm(Z) @ A, compute_uv=False); ok("E2 six trials lose exactly two, others keep 1/(1+36t^2)", tr[3] ** 2 >= 1 / (1 + 36 * t * t) - 1e-10 and np.linalg.matrix_rank(herm(Z) @ A, 1e-9) == 4)
        e2 = min(res / (math.sqrt(11 / 24) - math.sqrt(2) / 32), .25)
        if 12 * (e2 + 32 * t) * t <= e2 and t <= 1 / 1024:
            strong += 1; ok("E3 two readers give 3e/(5n)", g >= 3 * e2 / (5 * n) - 1e-12 and sv >= 3 * e2 / (5 * n) - 1e-12)
    ok("E4 enough instances satisfied the hypotheses", used > 300 and strong > 100, (used, strong))
    for _ in range(20000):                                     # the scalar price, minimized over the three cases of the proof
        c = rng.uniform(.01, 1); eta = rng.uniform(0, 1); sg = rng.uniform(0, eta); top = c * c + eta * eta
        g2 = (top - math.sqrt(top * top - 4 * c * c * sg * sg)) / 2; g = math.sqrt(max(g2, 0)) * .999999
        if g >= c: continue
        q = sg * rng.uniform(1, eta / max(sg, 1e-12)) if sg > 0 else 0; R = math.sqrt(max(eta * eta - q * q, 0)); z = R * g * g / max(c * c - g * g, 1e-300) * rng.uniform(.5, 1.5)
        ok("E5 scalar price (2)", q * q + z * z >= g * g * (((z + R) / c) ** 2 + 1) - 1e-12, (c, eta, sg, g))
    ok("E6 rational constants", Q(2, 3) ** 2 < Q(11, 24) and Q(3, 2) ** 2 > 2 and Q(2, 3) - Q(3, 64) - Q(1, 64) == Q(29, 48) and Q(3, 5) * (1 + Q(6, 1024)) < Q(29, 48))
    ok("E7 the clause t <= 1/1024 is needed for 3/5", Q(3, 5) * (1 + Q(6, 384)) > Q(29, 48) and 12 * (Q(1, 400) + Q(32, 400)) * Q(1, 400) <= Q(1, 400) and Q(1, 400) > Q(1, 1024))
    for _ in range(2000):
        e, t = 10 ** rng.uniform(-6, -.61), 10 ** rng.uniform(-7, -2); ok("E8 price equals the split of the response", (12 * (e + 32 * t) * t <= e) == (e / 32 - 6 * t * t >= e / 64 * (1 + 12 * t)) or abs(12 * (e + 32 * t) * t / e - 1) < 1e-9)
    e = Q(1, 4096); t = 2 * e; ok("E9 control parameters", 12 * (e + 32 * t) * t == 1560 * e * e and 1560 * e * e <= e and t <= Q(1, 1024))
    for n in (1, 3, 10):
        e = 1 / 4096; h = e / 16 / n; d, P, Qm = setup(6, 4); F = np.hstack([h * P[:, i:i + 1] + math.sqrt(1 - h * h) * Qm[:, i:i + 1] for i in (0, 1)]); E = np.eye(d); D = pr(P) @ pr(F) + pr(Qm) @ (E - pr(F))
        rr = n * np.linalg.svd(herm(P) @ D @ Qm[:, :2], compute_uv=False)[-1]; ok("E10 the compressed response alone cannot give 3/5", rr >= e / 32 and abs(floor(Qm, comp(F)) - h) < 1e-12 and h < 3 * e / 5 / n)

    # clutched samples
    for _ in range(300):
        d, P, Qm = setup(8, 6); c = rng.uniform(.1, 1); s = math.sqrt(1 - c * c); a = np.linalg.qr(cvec(8, 8))[0]; F = P @ a[:, :4] * np.array([c, 1, .9, 1]) + Qm[:, :4] * np.array([s, 0, math.sqrt(.19), 0]); c = min(c, .9)
        E = np.eye(d); D = pr(P) @ pr(F) + pr(Qm) @ (E - pr(F)); Z = meet_perp(P, F); v = Z @ np.linalg.qr(cvec(4, 4))[0] + rng.uniform(0, .12) * cvec(d, 4) / math.sqrt(2 * d); G = herm(v) @ v
        r = np.abs(np.eye(4) - G).max(); be = np.linalg.norm(D @ v, axis=0).max(); pv = pr(Z) @ v; lo = np.linalg.eigvalsh(herm(pv) @ pv)[0]
        ok("E11 projected sample Gram", lo >= 1 - 4 * r - 4 * (be / c) ** 2 - 1e-10 and np.abs(np.eye(4) - herm(pv) @ pv).max() <= r + (be / c) ** 2 + 1e-10)
    for _ in range(50):
        d, P, Qm = setup(6, 3); c = rng.uniform(.1, 1); De = rng.uniform(0, .5); w = P[:, 4]; F = (c * w + math.sqrt(1 - c * c) * Qm[:, 0])[:, None]; e = P[:, [0, 1, 2, 3]]
        v = e - e.sum(1, keepdims=True) / 4 + De * w[:, None]; Z = meet_perp(P[:, :5], F); E = np.eye(d); D = pr(P) @ pr(F) + pr(Qm) @ (E - pr(F)); r = np.abs(np.eye(4) - herm(v) @ v).max()
        ok("E12 equality of the general threshold fails", abs(4 * (r + De ** 2) - 1) < 1e-12 and np.abs(np.linalg.norm(D @ v, axis=0) - c * De).max() < 1e-12 and np.linalg.matrix_rank(herm(Z) @ v, 1e-9) == 3)
        # paired refinement, eight complex slots with J (a, b) -> (-conj b, conj a)
        J = lambda x: np.concatenate([-x[4:].conj(), x[:4].conj()]); x, y = cvec(8), cvec(8); x /= np.linalg.norm(x); y -= x * (x.conj() @ y) + J(x) * (J(x).conj() @ y); y /= np.linalg.norm(y)
        mix = rng.uniform(0, .15); y2 = y + mix * cvec(8) / 4; v = np.stack([x, J(x), y2, J(y2)], 1); r = np.abs(np.eye(4) - herm(v) @ v).max(); ok("E13 paired Gram bound 1 - (1+sqrt2) r", np.linalg.eigvalsh(herm(v) @ v)[0] >= 1 - (1 + math.sqrt(2)) * r - 1e-10)
        De = rng.uniform(0, .7); r = (1 - 2 * De ** 2) / (1 + math.sqrt(2)); kk = 1 - r - De ** 2; e1, u1 = np.eye(8)[:, 0], np.eye(8)[:, 1]; T = np.array([[1, -1], [1, 1]]) / math.sqrt(2)
        f1 = math.sqrt(kk) * np.stack([e1, J(e1)], 1) + De * np.stack([u1, J(u1)], 1); f2 = (-math.sqrt(kk) * np.stack([e1, J(e1)], 1) + De * np.stack([u1, J(u1)], 1)) @ T; v = np.hstack([f1, f2]); G = herm(v) @ v
        ok("E14 paired bound is sharp", abs(np.abs(np.eye(4) - G).max() - r) < 1e-12 and np.allclose(f2[:, 1], J(f2[:, 0])) and np.linalg.matrix_rank(v[[0, 4]], 1e-9) == 2)

# ------------------------------------------------ ordered odd sources
class G:                                                      # exterior algebra, keys are increasing tuples
    def __init__(s, d=None): s.d = {k: x for k, x in (d or {}).items() if x != 0}
    def __add__(s, o): r = dict(s.d); [r.__setitem__(k, r.get(k, 0) + x) for k, x in o.d.items()]; return G(r)
    def __rmul__(s, c): return G({k: c * x for k, x in s.d.items()})
    def __mul__(s, o):
        r = {}
        for a, x in s.d.items():
            for b, y in o.d.items():
                if set(a) & set(b): continue
                l = a + b; sg = (-1) ** sum(l[i] > l[j] for i in range(len(l)) for j in range(i + 1, len(l))); k = tuple(sorted(l)); r[k] = r.get(k, 0) + sg * x * y
        return G(r)
    def coef(s, word):                                        # successive left derivatives in the displayed order
        if len(set(word)) < len(word): return 0
        sg = (-1) ** sum(word[i] > word[j] for i in range(len(word)) for j in range(i + 1, len(word))); return sg * s.d.get(tuple(sorted(word)), 0)
def lin(row, off=0): return G({(i + off,): complex(x) for i, x in enumerate(row)})
def expq(S, off=0):                                           # exp(x^T S x / 2), S skew
    out = G({(): 1.})
    for i, j in combinations(range(len(S)), 2): out = out * G({(): 1., (i + off, j + off): S[i, j]})
    return out
def subs(p, rows):                                            # each letter i -> rows[i], a degree one element
    out = G()
    for k, x in p.d.items():
        t = G({(): x})
        for i in k: t = t * rows[i]
        out = out + t
    return out
def pf(A):
    n = len(A)
    if n == 0: return 1.
    if n % 2: return 0.
    return sum((-1) ** (j - 1) * A[0, j] * pf(np.delete(np.delete(A, [0, j], 0), [0, j], 1)) for j in range(1, n))
def field_word(A, rows):                                      # the U01 permutation formula, summed over which slots the rows use
    n, k = len(A), len(rows)
    if k > n or (n - k) % 2: return 0.
    tot = 0.
    for S in permutations(range(n), k):
        rest = [i for i in range(n) if i not in S]; l = list(S) + rest; sg = (-1) ** sum(l[i] > l[j] for i in range(n) for j in range(i + 1, n))
        tot += sg * np.prod([rows[j][S[j]] for j in range(k)]) * pf(A[np.ix_(rest, rest)])
    return tot
left = lambda A, rows: (-1) ** (len(rows) * (len(rows) - 1) // 2) * field_word(A, rows)

def group_F():
    n = 6; e = np.eye(n); sk = lambda k: (lambda M: M - M.T)(cvec(k, k))
    for trial in range(6):
        A = sk(n)
        if trial % 2: a, b = cvec(n, 4), sk(4); A = a @ b @ a.T                        # singular, zero vacuum
        ok("F1 vacuum of the word formula", abs(field_word(A, []) - pf(A)) < 1e-9 and (trial % 2 == 0 or abs(pf(A)) < 1e-9))
        Z = G({K: left(A, [e[i] for i in K]) for r in range(0, n + 1) for K in combinations(range(n), r)})
        Rw = cvec(2, n); dl = sk(n) * .3                                               # tag rows, charge inverse
        tau = [G({(0,): 1.}), G({(1,): 1.})]
        joint = subs(Z, [Rw[0, i] * tau[0] + Rw[1, i] * tau[1] + G({(i + 2,): 1.}) for i in range(n)])
        for J in ((), (0,), (1,), (0, 1)):
            for r in range(0, 4):
                for K in list(combinations(range(n), r))[:6]: ok("F2 joint table is one substitution, total-length sign", abs(joint.coef(J + tuple(i + 2 for i in K)) - left(A, [Rw[j] for j in J] + [e[i] for i in K])) < 1e-8)
        nu = complex(*rng.normal(size=2)); P = G({(): 1., (0, 1): nu}) * joint; B = cvec(3, n)   # three terminal letters
        cent = expq(-dl, 2) * P; eta = [tau[0], tau[1]] + [G({(d + 2,): complex(B[d, i]) for d in range(3)}) for i in range(n)]; R = subs(cent, eta)
        ok("F3 empty terminal word returns the measured scalar", abs(R.coef((0, 1)) - (left(A, [Rw[0], Rw[1]]) + nu * left(A, []))) < 1e-8)
        Zc = expq(-dl) * Z
        for i in range(2):
            for d in range(3):
                full = left(A, [Rw[i], B[d]]); c2 = sum(Rw[i, x] * B[d, y] * Zc.coef((x, y)) for x in range(n) for y in range(n) if x != y)
                ok("F4 the mixed coefficient keeps the fine contact", abs(R.coef((i, d + 2)) - full) < 1e-8 and abs(full - c2 - (Rw[i] @ dl @ B[d]) * left(A, [])) < 1e-8)
        # the same generating function in the centered form of the note
        S = np.zeros((5, 5), complex); S[:2, :2] = Rw @ dl @ Rw.T; S[:2, 2:] = Rw @ dl @ B.T; S[2:, :2] = -S[:2, 2:].T
        full = G({(): 1., (0, 1): nu}) * expq(S) * subs(Zc, [Rw[0, i] * tau[0] + Rw[1, i] * tau[1] + G({(d + 2,): complex(B[d, i]) for d in range(3)}) for i in range(n)])
        ks = set(full.d) | set(R.d); ok("F5 the two mixed halves add", max(abs(full.d.get(k, 0) - R.d.get(k, 0)) for k in ks) < 1e-7)
    sgn = lambda k: (-1) ** (k * (k - 1) // 2)
    for a, b in product(range(12), range(12)): ok("F6 order signs", sgn(a) * sgn(a + b) * (-1) ** (a * b) == sgn(b))
    # births along the ternary chain, exact Gaussian recursion on symplectic slots
    for _ in range(80):
        dep = 5; m = [40, 32, 24, 16, 10, 6]; Sy = np.array([[0, 1.], [-1, 0]]); a = rng.uniform(.2, 2); De = [np.kron(Sy, np.eye(k)) for k in m]
        q = [np.kron(np.eye(2), np.linalg.qr(rng.normal(size=(m[i], m[i + 1])))[0].T) for i in range(dep)]; ok("F7 blocks keep the charge inverse", all(np.allclose(q[i] @ De[i] @ q[i].T, De[i + 1]) for i in range(dep)))
        cov = {(0, 0): 0 * De[0]}
        for i in range(1, dep + 1):                           # noise part of the left pair, chi_i = 3^(-1/2) Q chi_(i-1) + zeta_i
            for j in range(i): cov[i, j] = q[i - 1] @ cov[i - 1, j] / math.sqrt(3); cov[j, i] = -cov[i, j].T
            cov[i, i] = q[i - 1] @ cov[i - 1, i - 1] @ q[i - 1].T / 3 + De[i] / 3
        comp_ = [np.eye(2 * m[0])]; [comp_.append(q[i] @ comp_[i]) for i in range(dep)]
        for r, s in product(range(dep + 1), repeat=2):
            f, g = rng.normal(size=2 * m[r]), rng.normal(size=2 * m[s]); hr, hs = 3. ** r, 3. ** s; vr, vs = (a * hr) ** 2 * comp_[r].T @ f, (a * hs) ** 2 * comp_[s].T @ g
            got = (a * hr) ** 2.5 * (a * hs) ** 2.5 * f @ cov[r, s] @ g; want = a * (3. ** min(r, s) - 1) / 2 * vr @ De[0] @ vs; ok("F8 shared births", abs(got - want) < 1e-8 * (1 + abs(want) + (a * hr) ** 2.5 * (a * hs) ** 2.5))
    # the unit mass diagnostic at fixed identity links
    cnt = {}
    for dr in product((-1, 0, 1), repeat=4): cnt[sum(dr) % 12] = cnt.get(sum(dr) % 12, 0) + 1
    ok("F9 box counts", [cnt[0], cnt[1], cnt[2]] == [19, 16, 10] and sum(cnt.values()) == 81)
    val = Q(1) * Q(cnt[0] + cnt[1] + cnt[2], 81) ** 4 * 9; ok("F10 unit mass coefficient 625/(729 sqrt 3)", val == Q(625, 729))
    x = (np.arange(200000) + .5) / 200000; ok("F11 normalized bonds can have a divergent held value", (1 / x).mean() > 12 and abs((2 * x).mean() - 1) < 1e-9)

PARTS = {"A": group_A, "B": group_B, "C": group_C, "D": group_D, "E": group_E, "F": group_F}
want = sys.argv[1:] or list(PARTS)
if any(p not in PARTS for p in want): sys.exit("parts are " + " ".join(PARTS))
for p in want:
    rng = np.random.default_rng([15892, ord(p)])             # each part has its own stream, so it can run alone
    seen, start = set(COUNT), time.time(); PARTS[p]()
    for name in sorted(set(COUNT) - seen, key=lambda s: int("".join(ch for ch in s.split()[0][1:] if ch.isdigit()))): print(f"{COUNT[name]:6d}  {name}")
    print(f"part {p} done in {time.time() - start:.0f} s", flush=True)
print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
