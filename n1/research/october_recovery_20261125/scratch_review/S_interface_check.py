#!/usr/bin/env python3
# Reviewer (lens: interface) checks for 14_coupled_shooting.md.
# Run: python3 -I -B S_interface_check.py   Output: S_interface_check.json next to this file.
# Part A: exact rationals (Fraction). Part B: explicit interface examples (exact).
# Part C: float64 toy flow, grid-zoom search restricted to X_1 (method independent of the author's winding search).
import json
import os
import random
from fractions import Fraction as Fr

import numpy as np

OUT = {}
rnd = random.Random(8520261125)


def rfr(lo, hi, den=1009):
    return Fr(rnd.randint(lo * den, hi * den), den)


# ---------------------------------------------------------------- A1: coupling gates from the drift inequality
# Relays.drift (Criteria.lean:90): |beta_{k+1}(v) - beta_k(u) - s l| <= delta.
# Admissible beta_k(u), given beta_{k+1}(v) = B: the interval [B - s l - delta, B - s l + delta].
# gates (Reach.lean:81-82): B = floor_{k+1} => beta_k(u) < floor_k ; B = ceil_{k+1} => beta_k(u) > ceil_k.
cnt = 0
for _ in range(3000):
    s = rfr(1, 9) / 11 + Fr(1, 1000)
    l = rfr(1, 9) / 4 + Fr(1, 100)          # stands for log L_k > 0
    t = rfr(0, 50)                           # t_k >= 0
    bar = rfr(1, 20) / 3 + Fr(1, 10)
    fl0, ce0 = bar + s / 2 * t, bar + 2 * s * t
    fl1, ce1 = bar + s / 2 * (t + l), bar + 2 * s * (t + l)
    hat0 = bar + s * t
    for delta in (Fr(0), s * l / 9, s * l / 4):          # Drifting: delta <= (s/4) l
        up = fl1 - s * l + delta                         # sup of admissible beta_k(u) at the floor
        lo = ce1 - s * l - delta                         # inf of admissible beta_k(u) at the ceiling
        assert up == fl0 - s * l / 2 + delta and up <= fl0 - s * l / 4 and up < fl0       # (3.4)
        assert lo == ce0 + s * l - delta and lo >= ce0 + 3 * s * l / 4 and lo > ce0       # (3.5)
        cnt += 1
    # the constant 1/4 of Drifting is sufficient, not sharp: floor gate fails exactly from delta = s l / 2
    assert fl1 - s * l + s * l / 2 == fl0
    assert ce1 - s * l - s * l == ce0
    # limits (Reach.lean:60-68) and band (Criteria.lean:63), hatBeta (History.lean:79)
    assert fl0 - hat0 / 2 == bar / 2 > 0 and 2 * hat0 - ce0 == bar > 0 and fl0 <= ce0
    assert ce1 - fl1 == Fr(3, 2) * s * (t + l) > 0
OUT["A1_gate_cases"] = cnt

# ---------------------------------------------------------------- A2: row `trial` / `bottom_gates` (Extension/UV/Shoot.lean:13-15,25)
cnt = 0
for _ in range(2000):
    s = rfr(1, 9) / 11 + Fr(1, 1000)
    l0 = rfr(1, 9) / 4 + Fr(1, 100)
    bar = rfr(1, 20) / 3 + Fr(1, 10)
    margin = min(bar / 2, s * l0 / 4)
    fl1, ce1 = bar + s / 2 * l0, bar + 2 * s * l0
    for b in (bar - margin, bar, bar + margin, bar + margin * rfr(-1, 1)):
        for delta in (Fr(0), s * l0 / 4):
            assert fl1 - s * l0 + delta <= b          # v.beta = floor_1 => u.beta <= b  (non-strict)
            assert ce1 - s * l0 - delta >= b          # v.beta = ceil_1  => b <= u.beta
            assert bar / 2 <= b <= 2 * bar            # band_insert
            cnt += 1
    if s * l0 / 4 <= bar / 2:                         # equality case: gate at k = 0 is not strict
        assert fl1 - s * l0 + s * l0 / 4 == bar - margin
OUT["A2_bottom_gate_cases"] = cnt

# ---------------------------------------------------------------- A3: Remark 3.2, widths forced by (3.6)
cnt = 0
for _ in range(500):
    N = rnd.randint(1, 8)
    A, B = [rfr(0, 3)], None
    B = [A[0] + rfr(0, 2)]
    dl, ok = [], True
    for k in range(N):
        kap, d = rfr(-2, 4), rfr(0, 2) / 3
        eps1, eps2 = rfr(0, 2) / 7 + Fr(1, 100), rfr(0, 2) / 7 + Fr(1, 100)
        A.append(A[k] + kap - d - eps1)               # A_{k+1} - kap + d < A_k
        B.append(B[k] + kap + d + eps2)               # B_{k+1} - kap - d > B_k
        dl.append(d)
        assert A[k + 1] - kap + d < A[k] and B[k + 1] - kap - d > B[k]
        assert B[k + 1] - A[k + 1] > (B[0] - A[0]) + 2 * sum(dl)
    cnt += 1
OUT["A3_remark32_cases"] = cnt

# ---------------------------------------------------------------- A4: Lemma M, Lemma R
cnt = 0
for _ in range(400):
    N = rnd.randint(1, 14)
    zm = rfr(1, 4) / 3 + Fr(1, 7)
    L = [rnd.choice([3, 4, 5, 9, 81]) for _ in range(N)]
    sig = [rfr(0, 5) / 40 for _ in range(N)]
    sig[0] += Fr(1, 997)
    rho = [Fr(0)]
    for k in range(N):
        rho.append(2 * (rho[k] + sig[k]) / (zm * L[k]))
        assert rho[k + 1] > 0
        assert zm * L[k] * rho[k + 1] - sig[k] - rho[k] == rho[k] + sig[k] > 0
        # Lemma M at the extreme admissible values: z = z_- (worst case), remainder = -+ sigma
        assert zm * L[k] * rho[k + 1] - sig[k] > rho[k]
        assert -zm * L[k] * rho[k + 1] + sig[k] < -rho[k]
    q = Fr(2) / (3 * zm)
    for k in range(N + 1):
        closed = Fr(0)
        for j in range(k):
            pr = Fr(1)
            for i in range(j, k):
                pr *= Fr(2) / (zm * L[i])
            closed += sig[j] * pr
        assert closed == rho[k]
        assert rho[k] <= sum(sig[j] * q ** (k - j) for j in range(k))
        if q < 1:
            assert rho[k] <= 2 * max(sig) / (3 * zm - 2)
    cnt += 1
# sigma_0 = 0 breaks rho_1 > 0 (hypothesis sigma_0 > 0 of Lemma R is needed for rho_k > 0)
assert 2 * (Fr(0) + Fr(0)) / (Fr(1) * 3) == 0
OUT["A4_lemmaR_cases"] = cnt

# ---------------------------------------------------------------- A5: free mass map quoted in section 5 item 4
cnt = 0
for _ in range(400):
    m = rfr(-1, 1) / 7000 + Fr(1, 10 ** 8)
    for j in range(0, 7):
        b = 3 ** j
        D = lambda bb: 2 * bb * m / (2 + (bb - 1) * m)
        assert D(3 * b) == 3 * D(b) / (1 + D(b))
        z = 1 / (1 + D(b))
        assert D(3 * b) == z * 3 * D(b)                 # form (3.7): L = 3, sigma = 0
        cnt += 1
OUT["A5_free_mass_cases"] = cnt

# ---------------------------------------------------------------- A6: (N2) counterexample of section 4.3(c)
h = Fr(1, 2)
c_aff = lambda x1, x2: (4 * (2 * (x1 - h) - (x2 - h)), 4 * ((x1 - h) + 2 * (x2 - h)))
M = 24
grid = [Fr(i, M) for i in range(M + 1)]
for r in grid:
    assert c_aff(Fr(0), r)[0] <= -2 and c_aff(Fr(1), r)[0] >= 2
    assert c_aff(r, Fr(0))[1] <= -2 and c_aff(r, Fr(1))[1] >= 2
bad = 0
for z1 in grid:
    for z2 in grid:
        for w2 in grid:
            if w2 < z2:
                continue
            left_const = c_aff(z1, z2)[0] == c_aff(z1, w2)[0]      # necessary for c^1 = a^1 on the left face
            if z2 < w2:
                assert not left_const
            else:
                # degenerate K': bottom face = top face, cannot carry c^2 = -1 and c^2 = +1
                assert c_aff(z1, z2)[1] == c_aff(z1, w2)[1]
            bad += 1
OUT["A6_N2_subrectangles_checked"] = bad

# ---------------------------------------------------------------- B1: n = 1, N = 2. X_1 is not an interval.
# W_2 = [0,1], W_1 = [0,1]; c_2 = id; c_1 piecewise linear through the nodes below.
nodes = [(Fr(0), Fr(-1, 2)), (Fr(1, 4), Fr(3, 5)), (Fr(1, 2), Fr(-3, 10)), (Fr(1), Fr(3, 2))]
assert nodes[0][1] < 0 and nodes[-1][1] > 1                       # gates (2.1) at k = 1: c_2 = 0 => c_1 < 0 ; c_2 = 1 => c_1 > 1


def crossings(val):
    out = []
    for (x0, y0), (x1, y1) in zip(nodes[:-1], nodes[1:]):
        if (y0 - val) * (y1 - val) <= 0 and y0 != y1:
            out.append(x0 + (val - y0) * (x1 - x0) / (y1 - y0))
    return sorted(set(out))


zeros, ones = crossings(Fr(0)), crossings(Fr(1))
assert len(zeros) == 3 and len(ones) == 1
x1_, x2_, x3_ = zeros
x4_ = ones[0]
assert x1_ < x2_ < x3_ < x4_
# X_1 = c_1^{-1}([0,1]) = [x1,x2] u [x3,x4]  (c_1 < 0 on (x2,x3), c_1 <= 3/5 on [x1,x2])
comp = [[x1_, x2_], [x3_, x4_]]
# `narrow` (Reach.lean:18-35): w = least point with c_1 = ceil, z = greatest point <= w with c_1 = floor.
w = min(ones)
z = max(p for p in zeros if p <= w)
assert [z, w] == comp[1] and comp[0][1] < comp[1][0]
OUT["B1_one_parameter_example"] = {
    "X_1_components": [[str(a), str(b)] for a, b in comp],
    "narrow_interval": [str(z), str(w)],
    "statement": "Theorem S (n=1) needs c_0 on both components of X_1; `steps` calls Issues.advances on [z,w] only",
}

# ---------------------------------------------------------------- B2: n = 2. X = c^{-1}(W) is not a product of intervals.
# c = affine map of A6, W = [-1,1]^2. Corners of X (preimages of the corners of W):
def inv_aff(y1, y2):
    # c = 4 * [[2,-1],[1,2]] (x - 1/2);  inverse matrix = (1/20) [[2,1],[-1,2]]
    return (h + (2 * y1 + y2) / 20, h + (-y1 + 2 * y2) / 20)


corners = [inv_aff(Fr(a), Fr(b)) for a in (-1, 1) for b in (-1, 1)]
for p in corners:
    assert c_aff(*p) in [(Fr(a), Fr(b)) for a in (-1, 1) for b in (-1, 1)]
bx = (min(p[0] for p in corners), max(p[0] for p in corners))
by = (min(p[1] for p in corners), max(p[1] for p in corners))
corner_of_box = (bx[0], by[0])
v = c_aff(*corner_of_box)
assert not (-1 <= v[0] <= 1 and -1 <= v[1] <= 1)       # bounding rectangle of X contains points with c outside W
OUT["B2_planar_preimage"] = {
    "X_corners": [[str(p[0]), str(p[1])] for p in corners],
    "bounding_rectangle": [[str(bx[0]), str(bx[1])], [str(by[0]), str(by[1])]],
    "c_at_rectangle_corner": [str(v[0]), str(v[1])],
    "statement": "premise (window membership) of a rectangle-form `advances` fails on the bounding rectangle of X",
}

# ---------------------------------------------------------------- C: toy flow, grid-zoom restricted to X_1
rng = np.random.default_rng(1125)
N = 4
Lk = rng.choice([3.0, 4.0, 5.0], size=N)
lk = np.log(Lk)
s, bar, zm, zp = 0.2, 1.5, 0.8, 1.3
tk = np.concatenate([[0.0], np.cumsum(lk)])
flo, cei = bar + 0.5 * s * tk, bar + 2.0 * s * tk
dr = np.concatenate([[0.0], 0.25 * s * lk])
sig = rng.uniform(0.01, 0.04, size=N)
rho = np.zeros(N + 1)
for k in range(N):
    rho[k + 1] = 2.0 * (rho[k] + sig[k]) / (zm * Lk[k])
fq = rng.uniform(3.0, 12.0, size=(N, 4))
ph = rng.uniform(0.0, 6.28, size=(N, 4))


def step(k, b, m):
    x = m / rho[k + 1]
    d = np.sin(fq[k, 0] * b + ph[k, 0] + 2.0 * x)
    zz = zm + (zp - zm) * 0.5 * (1.0 + np.sin(fq[k, 1] * b + ph[k, 1]) * np.cos(1.7 * x + ph[k, 2]))
    e = np.cos(fq[k, 2] * b + 1.3 * x + ph[k, 3])
    return b - s * lk[k] + dr[k + 1] * d, zz * Lk[k] * m + sig[k] * e


def flow(b, m):
    bs, ms = [None] * (N + 1), [None] * (N + 1)
    bs[N], ms[N] = b, m
    for k in range(N - 1, -1, -1):
        bs[k], ms[k] = step(k, bs[k + 1], ms[k + 1])
    return bs, ms


# faces of W_N, statement (2.6)
n = 200001
bb = np.linspace(flo[N], cei[N], n)
mm = np.linspace(-rho[N], rho[N], n)
# (2.6) is a statement about the gated extensions g_k; for a globally defined flow it need not hold for
# the raw composite outside X_1, so it is only recorded, not asserted.
raw_left = bool(np.all(flow(np.full(n, flo[N]), mm)[0][0] < bar))
raw_right = bool(np.all(flow(np.full(n, cei[N]), mm)[0][0] > bar))

box = [flo[N], cei[N], -rho[N], rho[N]]
best = None
for it in range(22):
    g = 401
    B, Mm = np.meshgrid(np.linspace(box[0], box[1], g), np.linspace(box[2], box[3], g), indexing="ij")
    bs, ms = flow(B, Mm)
    mask = np.ones_like(B, dtype=bool)
    for k in range(1, N + 1):
        mask &= (bs[k] >= flo[k]) & (bs[k] <= cei[k]) & (np.abs(ms[k]) <= rho[k])
    assert mask.any()
    res = np.maximum(np.abs(bs[0] - bar), np.abs(ms[0]) / rho[1])
    res = np.where(mask, res, np.inf)
    i, j = np.unravel_index(np.argmin(res), res.shape)
    best = (float(B[i, j]), float(Mm[i, j]), float(res[i, j]))
    wb, wm = (box[1] - box[0]) / 8.0, (box[3] - box[2]) / 8.0
    box = [max(flo[N], best[0] - wb), min(cei[N], best[0] + wb), max(-rho[N], best[1] - wm), min(rho[N], best[1] + wm)]
assert best[2] < 1e-9, best
bs, ms = flow(best[0], best[1])
for k in range(1, N + 1):
    assert flo[k] <= bs[k] <= cei[k] and abs(ms[k]) <= rho[k]                         # (C4)
    assert abs(bs[k] - bs[k - 1] - s * lk[k - 1]) <= dr[k] + 1e-12                    # (H1)
    assert abs(bs[k] - bar - s * tk[k]) <= float(np.sum(dr[1:k + 1])) + 1e-9         # (C5)
OUT["C_toy_flow"] = {
    "L": Lk.tolist(), "rho": rho.tolist(), "x_star": [best[0], best[1]], "residual": best[2],
    "beta_trail": [float(v) for v in bs], "mu_trail": [float(v) for v in ms],
    "raw_composite_sign_on_beta_faces_of_W_N": [raw_left, raw_right],
}

OUT["status"] = "all assertions passed"
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "S_interface_check.json"), "w") as fh:
    json.dump(OUT, fh, indent=1, sort_keys=True)
print(json.dumps(OUT, indent=1, sort_keys=True))
