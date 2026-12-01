#!/usr/bin/env python3
# Checks for 14_coupled_shooting.md.  Run:  python3 -I -B 14_coupled_shooting_check.py
# Part A: exact rational identities (Fraction).  Part B: toy two-parameter flow (float64).
# Deterministic (fixed seeds).  Output: 14_coupled_shooting_check.json next to this file.
import json
import math
import os
import random
from fractions import Fraction as Fr

import numpy as np

OUT = {}

# ---------------------------------------------------------------- Part A (exact)
rnd = random.Random(20261125)


def rfr(lo, hi, den=997):
    return Fr(rnd.randint(lo * den, hi * den), den)


# A1. coupling gate, section 3.2 (3.4)-(3.5): rational l stands for log L.
cnt = 0
for _ in range(2000):
    s, l, t, bar = rfr(1, 5) / 7 + Fr(1, 100), rfr(1, 9) / 3 + Fr(1, 50), rfr(0, 40), rfr(1, 9) + Fr(1, 10)
    for drift in (Fr(0), s * l / 8, s * l / 4):
        fl0, ce0 = bar + s / 2 * t, bar + 2 * s * t
        fl1, ce1 = bar + s / 2 * (t + l), bar + 2 * s * (t + l)
        assert fl1 - s * l + drift <= fl0 - s * l / 4 < fl0          # (3.4)
        assert ce1 - s * l - drift >= ce0 + 3 * s * l / 4 > ce0       # (3.5)
        assert fl1 < ce1 and bar / 2 + s / 2 * t <= fl0 <= ce0 <= 2 * bar + 2 * s * t
        cnt += 1
OUT["A1_coupling_gate_cases"] = cnt

# A2. window recursion, section 3.4: recursion == closed form, gate margin, bounds for L >= 3.
cnt = 0
for _ in range(300):
    N = rnd.randint(1, 12)
    zm = rfr(1, 3) / 2 + Fr(1, 5)                      # z_- in (0.2, 1.7]
    L = [rnd.choice([3, 5, 7, 9, 27]) for _ in range(N)]
    sig = [rfr(0, 3) / 50 for _ in range(N)]
    sig[0] += Fr(1, 1000)                              # sigma_0 > 0
    rho = [Fr(0)]
    for k in range(N):
        rho.append(2 * (rho[k] + sig[k]) / (zm * L[k]))
        assert rho[k + 1] > 0
        assert zm * L[k] * rho[k + 1] - sig[k] - rho[k] == rho[k] + sig[k] > 0      # (3.9)
    q = Fr(2) / (3 * zm)
    for k in range(N + 1):
        closed = sum(sig[j] * math.prod(Fr(2) / (zm * L[i]) for i in range(j, k)) for j in range(k))
        assert closed == rho[k]                                                       # (3.10)
        assert rho[k] <= sum(sig[j] * q ** (k - j) for j in range(k))                # (3.11)
        if q < 1:
            assert rho[k] <= 2 * max(sig) / (3 * zm - 2)                              # (3.12)
    cnt += 1
OUT["A2_window_recursion_cases"] = cnt

# A3. project free flat-channel mass map (quoted in section 5, item 4): one-step form.
cnt = 0
for _ in range(500):
    m = rfr(-1, 1) / 5000 + Fr(1, 10 ** 7)
    for j in range(0, 8):
        b = 3 ** j
        D = lambda bb: 2 * bb * m / (2 + (bb - 1) * m)
        assert 1 / D(b) - (1 - Fr(1, b)) / 2 == 1 / (b * m)
        assert D(3 * b) == 3 * D(b) / (1 + D(b))
        cnt += 1
OUT["A3_free_mass_map_cases"] = cnt

# A4. affine example of section 4.3: face inequalities; c^1 strictly monotone on vertical segments.
c_aff = lambda x1, x2: (4 * (2 * (x1 - Fr(1, 2)) - (x2 - Fr(1, 2))), 4 * ((x1 - Fr(1, 2)) + 2 * (x2 - Fr(1, 2))))
for i in range(0, 101):
    r = Fr(i, 100)
    assert c_aff(0, r)[0] <= -2 and c_aff(1, r)[0] >= 2 and c_aff(r, 0)[1] <= -2 and c_aff(r, 1)[1] >= 2
    for jx in range(0, 100):
        assert c_aff(r, Fr(jx, 100))[0] - c_aff(r, Fr(jx + 1, 100))[0] == Fr(4, 100)
OUT["A4_affine_example"] = "ok"

# ---------------------------------------------------------------- Part B (toy flow)
rng = np.random.default_rng(20261125)
N = 5
Lk = rng.choice([3, 5], size=N).astype(float)
lk = np.log(Lk)
s, bar, zm, zp = 0.3, 2.0, 0.75, 1.25
tk = np.concatenate([[0.0], np.cumsum(lk)])
floor_, ceil_ = bar + 0.5 * s * tk, bar + 2.0 * s * tk
drift = np.concatenate([[0.0], 0.25 * s * lk])          # drift[k+1] = (s/4) l_k  (largest admitted)
sig = rng.uniform(0.01, 0.05, size=N)
rho = np.zeros(N + 1)
for k in range(N):
    rho[k + 1] = 2.0 * (rho[k] + sig[k]) / (zm * Lk[k])
W = rng.uniform(5.0, 25.0, size=(N, 2))                  # beta-frequencies: non-monotone coupling map
Wm = rng.uniform(0.5, 3.0, size=(N, 4))
PH = rng.uniform(0.0, 2 * math.pi, size=(N, 5))


def step(k, b, m):
    """level k+1 -> level k; |beta_k - beta_{k+1} + s l_k| <= drift_{k+1}; |mu_k - Z L_k mu_{k+1}| <= sig_k."""
    x = m / rho[k + 1]
    D = np.sin(W[k, 0] * b + PH[k, 0]) * np.cos(Wm[k, 0] * x + PH[k, 1])
    Z = zm + (zp - zm) * 0.5 * (1.0 + np.sin(W[k, 1] * b + PH[k, 2]) * np.sin(Wm[k, 1] * x + PH[k, 3]))
    E = np.cos(Wm[k, 2] * b + PH[k, 4] + Wm[k, 3] * x)
    return b - s * lk[k] + drift[k + 1] * D, Z * Lk[k] * m + sig[k] * E


def trail(b, m):
    bs, ms = [None] * (N + 1), [None] * (N + 1)
    bs[N], ms[N] = b, m
    for k in range(N - 1, -1, -1):
        bs[k], ms[k] = step(k, bs[k + 1], ms[k + 1])
    return bs, ms


# B1. one-step gates on the faces of W_{k+1}.
for k in range(N):
    n = 20001
    mm = np.linspace(-rho[k + 1], rho[k + 1], n)
    bb = np.linspace(floor_[k + 1], ceil_[k + 1], n)
    assert np.all(step(k, np.full(n, floor_[k + 1]), mm)[0] < floor_[k])
    assert np.all(step(k, np.full(n, ceil_[k + 1]), mm)[0] > ceil_[k])
    assert np.all(step(k, bb, np.full(n, rho[k + 1]))[1] > rho[k])
    assert np.all(step(k, bb, np.full(n, -rho[k + 1]))[1] < -rho[k])
nonmono = [int(k) for k in range(N) if np.min(np.diff(step(k, np.linspace(floor_[k + 1], ceil_[k + 1], 20001), 0.0)[0])) < 0]
assert len(nonmono) >= 1                                  # some one-step coupling map is not monotone
OUT["B1_one_step_gates"] = {"status": "ok", "levels_with_non_monotone_coupling_map": nonmono}


def boundary(box, ns):
    (x0, x1), (y0, y1) = box
    u = np.linspace(0.0, 1.0, ns, endpoint=False)
    xs = np.concatenate([x0 + (x1 - x0) * u, np.full(ns, x1), x1 - (x1 - x0) * u, np.full(ns, x0)])
    ys = np.concatenate([np.full(ns, y0), y0 + (y1 - y0) * u, np.full(ns, y1), y1 - (y1 - y0) * u])
    return xs, ys


def winding(f, box, scale):
    ns = 4000
    while True:
        xs, ys = boundary(box, ns)
        v1, v2 = f(xs, ys)
        ang = np.arctan2(v2 / scale[1], v1 / scale[0])
        d = np.diff(np.concatenate([ang, ang[:1]]))
        d = (d + math.pi) % (2 * math.pi) - math.pi
        if np.max(np.abs(d)) < 1.0:
            return int(round(float(np.sum(d)) / (2 * math.pi)))
        ns *= 2
        if ns > 2_100_000:
            return None


def solve(f, box, scale):
    """Zero of f in box by bisection on the winding number of f along the boundary, then Newton."""
    w0 = winding(f, box, scale)
    assert w0 == 1, w0
    size0 = [box[0][1] - box[0][0], box[1][1] - box[1][0]]
    for it in range(200):
        rel = [(box[i][1] - box[i][0]) / size0[i] for i in range(2)]
        if max(rel) < 1e-6:
            break
        i = 0 if rel[0] >= rel[1] else 1
        done = False
        for frac in (0.5, 0.381966, 0.618034, 0.45, 0.55):
            c = box[i][0] + frac * (box[i][1] - box[i][0])
            for half in ((box[i][0], c), (c, box[i][1])):
                nb = [box[0], box[1]]
                nb[i] = half
                w = winding(f, nb, scale)
                if w is not None and w != 0:
                    box, done = nb, True
                    break
            if done:
                break
        assert done, "no sub-box with nonzero winding number"
    x = np.array([0.5 * (box[0][0] + box[0][1]), 0.5 * (box[1][0] + box[1][1])])
    for _ in range(60):
        F = np.array([float(v) for v in f(x[0], x[1])])
        h = np.array([1e-7, 1e-7 * size0[1] / size0[0]])
        J = np.zeros((2, 2))
        for j in range(2):
            e = np.zeros(2)
            e[j] = h[j]
            Fp = np.array([float(v) for v in f(x[0] + e[0], x[1] + e[1])])
            Fm = np.array([float(v) for v in f(x[0] - e[0], x[1] - e[1])])
            J[:, j] = (Fp - Fm) / (2 * h[j])
        x = x - np.linalg.solve(J, F)
    return x, int(w0)


WN = [(floor_[N], ceil_[N]), (-rho[N], rho[N])]

# B2. faces of W_N: strict signs of c_0 - (bar, 0) (section 2, step 5).
n = 400001
bb = np.linspace(WN[0][0], WN[0][1], n)
mm = np.linspace(WN[1][0], WN[1][1], n)
assert np.all(trail(np.full(n, WN[0][0]), mm)[0][0] < bar) and np.all(trail(np.full(n, WN[0][1]), mm)[0][0] > bar)
assert np.all(trail(bb, np.full(n, WN[1][0]))[1][0] < 0) and np.all(trail(bb, np.full(n, WN[1][1]))[1][0] > 0)
OUT["B2_faces_of_W_N"] = "ok"

# B3. Corollary S2: x* with c_0(x*) = (bar, 0); windows at every level; drift sum; bare mass window.
f0 = lambda b, m: (trail(b, m)[0][0] - bar, trail(b, m)[1][0])
xs, w0 = solve(f0, WN, (1.0, rho[1]))
bs, ms = trail(xs[0], xs[1])
assert abs(bs[0] - bar) < 1e-9 and abs(ms[0]) < 1e-9 * rho[1]
for k in range(1, N + 1):
    assert floor_[k] - 1e-9 <= bs[k] <= ceil_[k] + 1e-9 and abs(ms[k]) <= rho[k] * (1 + 1e-9)
    assert abs(bs[k] - bar - s * tk[k]) <= np.sum(drift[1:k + 1]) + 1e-9
    assert abs(bs[k] - bs[k - 1] - s * lk[k - 1]) <= drift[k] + 1e-12
OUT["B3_solution"] = {"L": Lk.tolist(), "rho": rho.tolist(), "winding_number_on_W_N": w0,
                      "beta_N": float(bs[N]), "mu_N": float(ms[N]),
                      "beta_trail": [float(v) for v in bs], "mu_trail": [float(v) for v in ms],
                      "window_floor": floor_.tolist(), "window_ceil": ceil_.tolist()}

# B4. Remark 2.3: targets p in W_m at an intermediate level m (centre and one corner).
m_lvl = 2
res = []
for p in ((0.5 * (floor_[m_lvl] + ceil_[m_lvl]), 0.0), (floor_[m_lvl], rho[m_lvl]), (ceil_[m_lvl], -rho[m_lvl])):
    fm = lambda b, m, p=p: (trail(b, m)[0][m_lvl] - p[0], trail(b, m)[1][m_lvl] - p[1])
    xs, w = solve(fm, WN, (1.0, rho[m_lvl]))
    bs, ms = trail(xs[0], xs[1])
    assert abs(bs[m_lvl] - p[0]) < 1e-9 and abs(ms[m_lvl] - p[1]) < 1e-9 * rho[m_lvl]
    for k in range(m_lvl, N + 1):
        assert floor_[k] - 1e-8 <= bs[k] <= ceil_[k] + 1e-8 and abs(ms[k]) <= rho[k] * (1 + 1e-8)
    res.append({"target": [float(p[0]), float(p[1])], "x": [float(xs[0]), float(xs[1])], "winding_number": w})
OUT["B4_intermediate_targets"] = res

OUT["status"] = "all assertions passed"
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "14_coupled_shooting_check.json"), "w") as fh:
    json.dump(OUT, fh, indent=1, sort_keys=True)
print(json.dumps({k: OUT[k] for k in OUT if not k.startswith("B3") and not k.startswith("B4")}, sort_keys=True))
