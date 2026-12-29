#!/usr/bin/env python3
"""Independent checks for the mass flux and magnetic reading packet of PR #1589.

Built from the definitions in the notes. No file of the packet is imported.
Needs NumPy. Deterministic. Prints one line per group.
"""
from __future__ import annotations
from fractions import Fraction as Q
import math, sys
import numpy as np

COUNT = {}
def ok(group, cond, info=""):
    COUNT.setdefault(group, 0)
    if not cond:
        print("FAIL", group, info); sys.exit(1)
    COUNT[group] += 1

rng = np.random.default_rng(1589)
def quat(a, b):                       # quaternionic block matrix, commutes with J
    return np.block([[a, b], [-b.conj(), a.conj()]])
def rq(m, n): return quat(rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n)),
                          rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n)))
def fun(A, f):
    w, V = np.linalg.eigh(A); return (V * f(w)) @ V.conj().T
def ran(A, tol=1e-9):
    U, s, _ = np.linalg.svd(A, full_matrices=False); return U[:, s > tol]
nrm = lambda A: np.linalg.norm(A, 2)

# ------------------------------------------- A. paired occupied projections
def model(x, k, rest, coupling):
    """Compression T = Q(1-F)Q on W + R with W one pair, floor k on R."""
    r = rest
    C = rq(r, r); C = C @ C.conj().T; w = np.linalg.eigvalsh(C)
    if r == 1: C = rng.uniform(k, .95) * np.eye(2)
    else: C = (C - w[0] * np.eye(2 * r)) / (w[-1] - w[0]) * (0.95 - k) + k * np.eye(2 * r)
    B = rq(r, 1)
    N = 2 * r + 2
    s = coupling
    while True:
        T = np.zeros((N, N), complex)
        T[:2, :2] = x * np.eye(2); T[2:, :2] = s * B; T[:2, 2:] = s * B.conj().T; T[2:, 2:] = C
        w = np.linalg.eigvalsh(T)
        if w[0] >= 0 and w[-1] <= 1: return T
        s *= 0.7

def readings(T, extra=4):
    """Range projector of z -> (sqrt T z, sqrt(1-T) z), four empty plus slots."""
    N = len(T); sT = fun(T, lambda w: np.sqrt(np.clip(w, 0, None))); sC = fun(np.eye(N) - T, lambda w: np.sqrt(np.clip(w, 0, None)))
    V = np.vstack([sT, np.zeros((extra, N)), sC]); F = V @ V.conj().T
    d = len(F); P = np.zeros((d, d)); P[:N + extra, :N + extra] = np.eye(N + extra); Qm = np.eye(d) - P
    W = np.zeros((d, 2)); W[N + extra, 0] = W[N + extra + 1, 1] = 1
    H = ran(F - F @ W @ np.linalg.pinv(W.T @ F @ W) @ W.T @ F)      # F minus F W
    PH = ran(P @ H); L = P - PH @ PH.conj().T
    return F, P, Qm, W, H, L

def group_A():
    for _ in range(250):
        n = float(rng.integers(1, 5)); k = 1 / (36 * n * n)
        x = k * rng.uniform(1e-4, .6); T = model(x, k, int(rng.integers(1, 4)), rng.uniform(0, .5))
        F, P, Qm, W, H, L = readings(T)
        ok("A1 projector, index four, rank of L", nrm(F @ F - F) < 1e-10 and
           round(np.trace(P - F).real) == 4 and round(np.trace(L).real) == 6)
        imgs = L @ F @ W
        q = np.linalg.norm(imgs[:, 0]); a = 1 - x; h = q * q / (a * a + q * q)
        ok("A2 pairing of the projected response", nrm(imgs.conj().T @ imgs - q * q * np.eye(2)) < 1e-10)
        g2 = np.linalg.eigvalsh(T)[0]
        ok("A3 zero Schur value equals h", abs(x - np.linalg.norm(fun(T[2:, 2:], lambda w: w ** -.5) @ T[2:, 0]) ** 2 - h) < 1e-10)
        lo = 2 * k * h / (k + x + math.sqrt(max(0, (k + x) ** 2 - 4 * k * h)))
        ok("A4 bounds (1) on the squared gap", lo - 1e-12 <= g2 <= q * q / a + 1e-12, (lo, g2, q * q / a))
        t = n * math.sqrt(x); m = n * q; g = n * math.sqrt(max(g2, 0))
        ok("A5 bracket (7)", m / (1 + 18 * t * t) - 1e-9 <= g <= m / (1 - t * t) + 1e-9)
        Dg = P @ F + Qm @ (np.eye(len(F)) - F)
        ok("A6 D*D = PFP + Q(1-F)Q and D = (2P-1)(F-Q)",
           nrm(Dg.conj().T @ Dg - P @ F @ P - Qm @ (np.eye(len(F)) - F) @ Qm) < 1e-10 and nrm(Dg - (P - Qm) @ (F - Qm)) < 1e-10)
        ev = np.sort(np.linalg.eigvalsh(Dg.conj().T @ Dg))
        ok("A7 four plus zero modes, same reduced gap", ev[3] < 1e-10 and abs(ev[4] - g2) < 1e-9)
        ok("A8 floor of P on the regular occupied part", np.linalg.svd(P @ H, compute_uv=False).min() ** 2 >= k - 1e-10)
        # attainment, both ends
        q2 = rng.uniform(0, 1) * a * x; h2 = q2 / (a * a + q2)
        for y, which in ((k, "low"), (a / (1 - h2), "high")):
            c = math.sqrt(y * max(x - h2, 0)); M = np.kron(np.array([[x, c], [c, y]]), np.eye(2)).astype(complex)
            w = np.linalg.eigvalsh(M)
            target = 2 * k * h2 / (k + x + math.sqrt((k + x) ** 2 - 4 * k * h2)) if which == "low" else q2 / a
            ok("A9 both endpoints attained", w[0] > -1e-12 and w[-1] < 1 + 1e-12 and abs(w[0] - target) < 1e-12)
        # triangular price (6)
        t0 = rng.uniform(0, .16); sg = rng.uniform(0, t0); qq = rng.uniform(sg, t0); RR = math.sqrt(t0 ** 2 - qq ** 2) * rng.uniform(0, 1)
        gg = rng.uniform(0, 1 / 6)
        if gg ** 2 * (1 + 36 * t0 ** 2 - 36 * gg ** 2) <= sg ** 2:
            zz = np.linspace(0, 3, 400)
            ok("A10 price (6)", (zz ** 2 + qq ** 2 - gg ** 2 * (36 * (zz + RR) ** 2 + 1)).min() >= -1e-12)

# ------------------------------------------------- B. eight-dimensional reading
def group_B():
    used = 0
    for _ in range(4000):
        N = 14; r = 4; b = 0.49
        S = np.diag([1.] * 9 + [0.] * 5); Nn = np.eye(N) - S
        # T0 commutes with S: 2 charged, 2 neutral directions
        T0 = np.zeros((N, N)); T0[0, 0] = T0[1, 1] = T0[9, 9] = T0[10, 10] = 1
        d0 = 10 ** rng.uniform(-3.2, -1.2)
        A = rng.normal(size=(N, N)); A = A - A.T; A /= nrm(A); A = 0.35 * d0 * A
        O = np.linalg.solve(np.eye(N) + A, np.eye(N) - A)
        G0 = np.zeros((N, N)); idx = [i for i in range(N) if T0[i, i] == 0]; lw = [0, 1, 9, 10]
        G0[idx, idx] = rng.choice([-1, 1], size=len(idx)) * rng.uniform(.5, .9, len(idx))
        G0[lw, lw] = rng.uniform(-1, 1, 4) * .1 * d0
        G = O @ G0 @ O.T; G = (G + G.T) / 2
        al = nrm(G @ Nn - Nn @ G); u = nrm(G @ T0)
        w, V = np.linalg.eigh(G); low = np.abs(w) < b; E = V[:, low] @ V[:, low].T
        if low.sum() != r: continue
        d = max(u / b, nrm(E - T0), al / b)
        if d > .1: continue
        used += 1
        Rh = V[:, ~low] @ np.diag(1 / w[~low]) @ V[:, ~low].T
        rr = np.zeros(N); rr[:2] = rng.normal(size=2); rr /= np.linalg.norm(rr)
        z = np.zeros(N); z[2:9] = rng.normal(size=7); z /= np.linalg.norm(z)
        y = Rh @ z
        ok("B1 cross term as a resolvent pairing", abs(z @ E @ rr + y @ G @ rr) < 1e-10)
        ok("B2 neutral part of y", np.linalg.norm(Nn @ y) <= 1.5 * d / b * (1 + .2) + 1e-12)
        if (1 + d) ** 2 <= 1.25: ok("B2a with the constant of the note", np.linalg.norm(Nn @ y) <= 1.5 * d / b + 1e-12)
        pn = np.linalg.norm(S @ G @ rr); Hn = 2 * d * d + pn / b
        ok("B3 cross term bound", abs(z @ E @ rr) <= pn / b + 1.5 * d * d + 1e-12)
        ok("B4 half of the squared projection", abs(np.linalg.norm(E @ (rr + z)) ** 2 / 2 - .5) <= Hn + 1e-12)
        s = math.sqrt(1 - d * d)
        ok("B5 crude two-sided bound", s - d - 1e-12 <= np.linalg.norm(E @ (rr + z)) <= s + d + 1e-12)
    ok("B0 enough samples", used > 500, used)

# ------------------------------------------------------ C. sampled reader weight
def group_C():
    def theta(m, x, y):
        j = np.arange(-12, 13)
        return (2 * m) ** .25 * np.sum(np.exp(-math.pi * m * (x - j) ** 2) * np.exp(2j * math.pi * m * j * y))
    H = lambda m, n: 1 + 2 * sum(math.exp(-math.pi * n * n * p * p / (2 * m)) for p in range(1, 9))
    for n in (4, 8, 12):
        for m in (1, 2):
            mean = np.mean([abs(theta(m, a / n, b / n)) ** 2 for a in range(n) for b in range(n)])
            ok("C1 plane mean is H_m(n)^2", abs(mean - H(m, n) ** 2) < 1e-10, (n, m, mean, H(m, n) ** 2))
    ok("C2 the correction is visible at n = 4, m = 2", H(2, 4) - 1 > 1e-6)
    ok("C3 n >= 32", 2 * 16.0 ** -256 * 1.1 < 1e-300 and math.exp(math.pi) > 16)

# --------------------------------------------------------------- D. constants
def group_D():
    t = Q(1, 1024); f = 384 * t * t / (1 - 12 * t)
    ok("D1 f = 96 t / 253", f == Q(96, 253) * t)
    ok("D2 d <= 213/129331", (t - Q(5, 12) * f) / (Q(1, 2) - t + f / 2) == Q(213, 129331))
    ok("D3 limit 157/129379", (t - f) / (Q(1, 2) - t + f) == Q(157, 129379))
    for i in range(1, 400):
        s0, s1 = Q(i - 1, 400) * t, Q(i, 400) * t; F = lambda u: 384 * u * u / (1 - 12 * u)
        ok("D4 the two numerators increase", s1 - F(s1) / 2 > s0 - F(s0) / 2 and s1 - 5 * F(s1) / 12 > s0 - 5 * F(s0) / 12)
    d = 213 / 129331; s = math.sqrt(1 - d * d); c = math.sqrt(.5)
    for err, lo, hi in ((1 / 32, .67469, .73953), (1 / 20000, .70589, .70833)):
        a, b = c * (s - d) - err, (c * (s + d) * (1 + 1e-15) + err) / s
        ok("D5 table of the Response note", lo <= a < lo + 2e-5 and hi - 2e-5 < b <= hi, (a, b))
    ok("D6 ratio of measured endpoints", (1 - d * d) ** -.5 < 1.00000136)
    d = .001214; H = 2 * d * d + 1e-8
    ok("D7 late tail", math.sqrt(.5 - H) - 1e-8 >= .7071046 and (math.sqrt(.5 + H) + 1e-8) / math.sqrt(1 - d * d) <= .7071095)
    ok("D8 floor 16/25", (Q(7071, 10000) - Q(6, 1024)) * Q(9574, 10000) - Q(1, 32) >= Q(16, 25) * (1 + 18 * t * t) and Q(9574, 10000) ** 2 <= Q(11, 12))
    a = math.sqrt(11 / 24) - 3 / 64
    ok("D9 diagonal floor", a > .63 and all(3 * u / 16 >= 18 * a * u * u for u in np.linspace(0, 1 / 1024, 50)))
    e = 6 * t + Q(2, 20000) + 18 * t * t
    ok("D10 window [0.701, 0.714]", float(Q(7071, 10000) - e) >= .701 and float(Q(7072, 10000) + e) <= .714)
    # selection inequality 12(eps+32t)t <= eps gives eps/64 - 6t^2 >= 3 t eps/16
    for _ in range(500):
        tt = rng.uniform(0, 1 / 1024); eps = rng.uniform(384 * tt * tt / (1 - 12 * tt), .25)
        ok("D11 small shift consequence", eps / 64 - 6 * tt * tt >= 3 * tt * eps / 16 - 1e-15)

# ---------------------------------------------------- E. two intervals, recursion
def group_E():
    x = np.linspace(0, 5, 40001); h = x[1] - x[0]; T = 5.0
    I = lambda f: (f[1:] + f[:-1]).sum() * h / 2
    p, b = 398 / 399 * math.pi ** 2 / 3, 400 / 399 * math.pi ** 2 / 3
    for _ in range(300):
        c = rng.uniform(1, 2.5); J = x >= c
        kap = p + (b - p) * (1 + np.sin(rng.uniform(1, 9) * x + rng.uniform(0, 6))) / 2
        e = sum(rng.normal() * np.sin(rng.uniform(.3, 8) * x + rng.uniform(0, 6)) for _ in range(3))
        g = 4 * kap * e; v = np.concatenate([[0], np.cumsum((g[1:] + g[:-1]) * h / 2)]); v -= v.min() - rng.uniform(0, .2)
        em, ep = np.maximum(-e, 0), np.maximum(e, 0); E = I(em); u = v[J].max()
        jm = lambda f: I(np.where(J, f, 0))
        slack = 40 * h * np.abs(e).max() * b
        ok("E1 inner trace (B)", abs(jm(g)) <= u + slack)
        ok("E2 inner cost (C)", jm(np.abs(e)) <= u / (4 * p) + (1 + b / p) * E + slack)
        ok("E3 full-interval cost and bound on v", I(np.abs(e)) <= u / (4 * p) + (1 + b / p) * E + slack and v.max() <= u + 4 * b * E + slack)
        ok("E4 one-sided full trace (6)", -4 * b * E - slack <= I(g) <= u + slack)
        # recursion (A) at a moving argument
        rho = 3.0 ** -4; sh = rng.uniform(1, c)
        ff = np.interp(x[J] - sh, x, v)
        ok("E5 recursion (A) uses the full interval", (rho * ff).max() <= rho * (u + 4 * b * E) + slack)
    # the scalar counterexample
    c, T, k = 1.3, 5.0, 1; M = 5; P = M * c; lam = .02; kp = math.pi ** 2 / 3; rho = 3.0 ** (-4 * k)
    Rr = 6.0; ok("E6 growth condition", lam * c * math.cosh(math.pi * Rr / P) ** 2 < 4 * k * math.log(3) and P > T)
    phi = lambda y: np.exp(lam * (y - T) * np.sin(math.pi * y / P) ** 2)
    dphi = lambda y: phi(y) * lam * (np.sin(math.pi * y / P) ** 2 + (y - T) * math.pi / P * np.sin(2 * math.pi * y / P))
    x = np.linspace(0, T, 20001); h = x[1] - x[0]; J = x >= c
    V = lambda i, y: rho ** (i // k) * phi(y - (i // k + 1) * c); e = lambda i, y: rho ** (i // k) * dphi(y - (i // k + 1) * c) / (4 * kp)
    for i in range(1, 60):
        ok("E7 shift identity", np.abs(V(i + k, x[J]) - rho * V(i, x[J] - c)).max() < 1e-12 * rho ** (i // k) + 1e-300)
        u0, u1 = V(i, x[J]).max(), V(i + k, x[J]).max(); neg = np.maximum(-e(i, x), 0)
        ok("E8 full-interval recursion holds", u1 <= rho * (u0 + 4 * kp * I(neg)) * (1 + 1e-6))
        ok("E9 inner trace holds", abs(I(np.where(J, 4 * kp * e(i, x), 0))) <= u0 * (1 + 1e-2))
    # the two direct substitutions at j = nM - 1, with the common factor rho^j divided out
    r1, r2 = [], []
    for n in (50, 100, 200, 400):
        w = phi(x - n * P); de = dphi(x - n * P) / (4 * kp)          # v_i / rho^j and e_i / rho^j
        u0 = w[J].max(); u1 = phi(x[J] - c - n * P).max()            # u_(i+k) / rho^(j+1)
        ok("E10 lower bound u_(i+k) >= rho^(j+1)", u1 >= 1 - 1e-9)
        r1.append(u1 / (u0 + 50 * I(np.where(J, np.maximum(-de, 0), 0)))); r2.append(abs(I(4 * kp * de)) / u0)
    ok("E11 inner interval for both fails, increasingly", r1[-1] > 100 and r1 == sorted(r1), r1)
    ok("E12 full interval for both fails, increasingly", r2[-1] > 100 and r2 == sorted(r2), r2)

for f in (group_A, group_B, group_C, group_D, group_E): f()
for name in sorted(COUNT, key=lambda s: (s[0], int("".join(ch for ch in s.split()[0][1:] if ch.isdigit())), s)):
    print(f"{COUNT[name]:6d}  {name}")
print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
