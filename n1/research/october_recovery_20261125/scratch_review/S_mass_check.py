#!/usr/bin/env python3
# Reviewer script (lens: mass) for 14_coupled_shooting.md.
# Run:  python3 -I -B S_mass_check.py      Output: S_mass_check.json next to this file.
# Part A: exact rational arithmetic (fractions).  Part B: float64 toy flows (numpy), fixed seeds.
import json
import math
import os
import random
from fractions import Fraction as Fr

import numpy as np

OUT = {}
rnd = random.Random(8520261125)


def rfr(lo, hi, den=1009):
    return Fr(rnd.randint(lo * den, hi * den), den)


# ------------------------------------------------------------------ A1. Lemma M and sharpness of (3.8)
cnt = 0
sharp = 0
for _ in range(4000):
    zm = rfr(0, 2) + Fr(1, 97)                     # z_- in [1/97, 2+1/97]: includes z_- < 2/3 and z_- < 1
    L = Fr(rnd.choice([3, 5, 7, 9, 11, 27, 81]))
    rho1 = rfr(0, 1) / 10 + Fr(1, 10 ** 4)         # rho_{k+1} > 0
    sig = rfr(0, 1) / 20                           # sigma_k >= 0
    margin = zm * L * rho1 - sig
    # any rho_k >= 0 with rho_k < margin (includes rho_k = 0 when margin > 0)
    for rho0 in ((Fr(0), margin / 2, margin * Fr(999, 1000)) if margin > 0 else ()):
        assert zm * L * rho1 - sig > rho0                                   # (3.8)
        for _ in range(3):
            z = zm + rfr(0, 3)                                               # z >= z_-, no upper bound used
            e = sig * (rfr(-1, 1))                                           # |e| <= sigma_k
            mu_plus = z * L * rho1 + e                                       # (3.7) at mu_{k+1} = +rho_{k+1}
            mu_minus = -z * L * rho1 + e                                     # (3.7) at mu_{k+1} = -rho_{k+1}
            assert mu_plus > rho0 and mu_minus < -rho0                       # (H2)
            cnt += 1
    # sharpness: if (3.8) fails for some rho0 >= max(margin, 0), then z = z_-, e = -sigma violates (H2)
    rho0 = max(margin, Fr(0)) + rfr(0, 1) / 100
    mu_plus = zm * L * rho1 - sig
    assert abs(mu_plus - zm * L * rho1) <= sig and not (mu_plus > rho0)
    sharp += 1
OUT["A1_lemma_M_cases"] = cnt
OUT["A1_sharpness_counterexamples"] = sharp

# ------------------------------------------------------------------ A2. Lemma R, all regimes of z_- and L_k
patterns = {
    "const3": lambda N: [3] * N,
    "grow_odd": lambda N: [3 + 2 * k for k in range(N)],
    "grow_pow3": lambda N: [3 ** (k + 1) for k in range(N)],
    "shrink": lambda N: [3 + 2 * (N - 1 - k) for k in range(N)],
    "random": lambda N: [rnd.choice([3, 5, 7, 9, 27, 81]) for _ in range(N)],
}
cnt = 0
regimes = {"z<=2/3": 0, "2/3<z<1": 0, "z>=1": 0}
for _ in range(1500):
    N = rnd.randint(1, 14)
    zm = rnd.choice([Fr(1, 10), Fr(1, 3), Fr(1, 2), Fr(2, 3), Fr(7, 10), Fr(9, 10), Fr(1), Fr(3, 2)]) if rnd.random() < 0.5 \
        else rfr(0, 2) + Fr(1, 53)
    regimes["z<=2/3" if zm <= Fr(2, 3) else ("2/3<z<1" if zm < 1 else "z>=1")] += 1
    name = rnd.choice(sorted(patterns))
    L = patterns[name](N)
    assert all(x >= 3 for x in L)
    sig = [rfr(0, 3) / 50 if rnd.random() < 0.8 else Fr(0) for _ in range(N)]
    sig[0] = sig[0] + Fr(1, 1000)                                            # sigma_0 > 0
    rho = [Fr(0)]
    for k in range(N):
        rho.append(2 * (rho[k] + sig[k]) / (zm * L[k]))
        assert rho[k + 1] > 0                                                # (i)
        assert zm * L[k] * rho[k + 1] - sig[k] - rho[k] == rho[k] + sig[k] > 0   # (3.9) => (3.8)
    q = Fr(2) / (3 * zm)
    sbar = max(sig)
    for k in range(N + 1):
        closed = sum((sig[j] * math.prod([Fr(2) / (zm * L[i]) for i in range(j, k)]) for j in range(k)), Fr(0))
        closed2 = sum((sig[j] * (Fr(2) / zm) ** (k - j) / math.prod(L[j:k]) for j in range(k)), Fr(0))
        assert closed == rho[k] == closed2                                    # (3.10), both forms (e^{-(t_k-t_j)} = 1/prod L)
        assert rho[k] <= sum((sig[j] * q ** (k - j) for j in range(k)), Fr(0))   # (3.11), any z_- > 0
        if zm > Fr(2, 3):
            assert rho[k] <= 2 * sbar / (3 * zm - 2)                          # (3.12)
        Lam = min(L)                                                          # generalisation: L_i >= Lam > 2/z_-
        if zm * Lam > 2:
            assert rho[k] <= 2 * sbar / (zm * Lam - 2)
    cnt += 1
OUT["A2_lemma_R_cases"] = cnt
OUT["A2_regimes"] = regimes

# sigma_0 = 0  =>  rho_1 = 0  (hypothesis sigma_0 > 0 of Lemma R cannot be dropped)
assert 2 * (Fr(0) + Fr(0)) / (Fr(3, 4) * 3) == 0
# z_- = 2/3, L = 3, sigma constant: rho_k = k sigma (unbounded): z_- > 2/3 in (3.12) cannot be weakened for L = 3
r = Fr(0)
for k in range(40):
    r = 2 * (r + Fr(1, 100)) / (Fr(2, 3) * 3)
    assert r == (k + 1) * Fr(1, 100)
# z_- = 1/2, L = 3, sigma constant: rho_k = sigma * sum_{r=1..k} (4/3)^r  (geometric growth toward the bare level)
r = Fr(0)
for k in range(40):
    r = 2 * (r + Fr(1, 100)) / (Fr(1, 2) * 3)
    assert r == Fr(1, 100) * sum((Fr(4, 3) ** j for j in range(1, k + 2)), Fr(0))
OUT["A2_growth_z_half_L3_rho40_over_sigma"] = float(r * 100)
# z_- = 1/2, L_k = 3 + 2k (growing): rho_k stays bounded although q = 4/3 > 1; (3.11) overestimates
r = Fr(0)
rr = [r]
for k in range(40):
    r = 2 * (r + Fr(1, 100)) / (Fr(1, 2) * (3 + 2 * k))
    rr.append(r)
bound311 = sum((Fr(1, 100) * Fr(4, 3) ** (40 - j) for j in range(40)), Fr(0))
assert rr[40] <= bound311 and max(rr) < Fr(1, 100) * 5
OUT["A2_growing_L_z_half"] = {"rho_40_over_sigma": float(rr[40] * 100), "max_rho_over_sigma": float(max(rr) * 100),
                              "bound_3_11_over_sigma": float(bound311 * 100)}
# sigma_j proportional to L_j (sigma_j = c L_j): rho_{k+1} <= (2/(z_- L_k)) rho_k + 2c/z_- ; with L_i >= Lam > 2/z_-:
# rho_k <= 2 c Lam / (z_- Lam - 2)
for zm, Ls in ((Fr(3, 4), [3 ** (k + 1) for k in range(12)]), (Fr(9, 10), [3 + 2 * k for k in range(30)])):
    c = Fr(1, 1000)
    r = Fr(0)
    Lam = min(Ls)
    for k, Lk in enumerate(Ls):
        r = 2 * (r + c * Lk) / (zm * Lk)
        assert r <= 2 * c * Lam / (zm * Lam - 2)
        q = Fr(2) / (3 * zm)
    b311 = sum((c * Ls[j] * q ** (len(Ls) - j) for j in range(len(Ls))), Fr(0))
    assert r <= b311
    OUT.setdefault("A2_sigma_prop_L", []).append({"z_minus": float(zm), "rho_N": float(r), "bound_3_11": float(b311),
                                                   "bound_Lambda": float(2 * c * Lam / (zm * Lam - 2))})

# range of z_- actually sampled by the author's A2 block: Fr(randint(997, 2991), 997)/2 + 1/5
lo, hi = Fr(997, 997) / 2 + Fr(1, 5), Fr(2991, 997) / 2 + Fr(1, 5)
assert lo == Fr(7, 10) and hi == Fr(17, 10) and Fr(2) / (3 * lo) < 1
OUT["author_A2_z_minus_range"] = [float(lo), float(hi)]

# ------------------------------------------------------------------ A3. (C5) and the coupling gates
cnt = 0
for _ in range(1500):
    N = rnd.randint(1, 12)
    s = rfr(0, 2) + Fr(1, 100)
    bar = rfr(0, 5) + Fr(1, 10)
    l = [rfr(1, 4) + Fr(1, 10) for _ in range(N)]                             # rational stand-in for log L_k > 0
    t = [sum(l[:k], Fr(0)) for k in range(N + 1)]
    dr = [None] + [s / 4 * l[k] * rfr(0, 1) for k in range(N)]                # drift_{k+1} in [0, (s/4) l_k]
    beta = [bar]
    for k in range(N):
        beta.append(beta[k] + s * l[k] + dr[k + 1] * rfr(-1, 1))             # (H1)
    for k in range(N + 1):
        e = beta[k] - bar - s * t[k]
        assert abs(e) <= sum(dr[1:k + 1], Fr(0)) <= s / 4 * t[k]              # (C5) and its consequence
        assert bar + s / 2 * t[k] <= beta[k] <= bar + 2 * s * t[k]            # trail stays in [floor_k, ceil_k]
    for k in range(N):
        fl0, ce0 = bar + s / 2 * t[k], bar + 2 * s * t[k]
        fl1, ce1 = bar + s / 2 * t[k + 1], bar + 2 * s * t[k + 1]
        assert fl1 - s * l[k] + dr[k + 1] <= fl0 - s / 4 * l[k] < fl0        # (3.4)
        assert ce1 - s * l[k] - dr[k + 1] >= ce0 + 3 * s / 4 * l[k] > ce0     # (3.5)
    cnt += 1
OUT["A3_C5_and_coupling_gate_cases"] = cnt

# ------------------------------------------------------------------ A4. free flat-channel map, general block L
cnt = 0
for _ in range(600):
    m = rfr(-1, 1) / 3000 + Fr(1, 10 ** 7)
    D = lambda bb: 2 * bb * m / (2 + (bb - 1) * m)
    assert D(1) == m
    for j in range(0, 6):
        b = 3 ** j
        assert 1 / D(b) - (1 - Fr(1, b)) / 2 == 1 / (b * m)
        for Lb in (3, 5, 9, 27):
            assert D(Lb * b) == Lb * D(b) / (1 + Fr(Lb - 1, 2) * D(b))        # L = 3: 3 D/(1 + D)
            z = 1 / (1 + Fr(Lb - 1, 2) * D(b))
            assert D(Lb * b) == z * Lb * D(b)
            cnt += 1
OUT["A4_free_map_cases"] = cnt
# z = 1/(1+mu) on |mu| <= rho < 1 lies in [1/(1+rho), 1/(1-rho)]; z < 1 for mu > 0
for i in range(1, 100):
    rho = Fr(i, 100)
    for jx in range(-100, 101):
        mu = rho * Fr(jx, 100)
        z = 1 / (1 + mu)
        assert 1 / (1 + rho) <= z <= 1 / (1 - rho)
        assert (z < 1) == (mu > 0)
OUT["A4_free_z_interval"] = "ok"

# ------------------------------------------------------------------ A5. variants of the recursion (exact)
# (a) factor theta > 1 instead of 2: margin (theta-1)(rho_k+sigma_k) > 0; bounded if L_i >= Lam, z_- Lam > theta
# (b) level-dependent lower bounds z_{-,k}
cnt = 0
for _ in range(800):
    N = rnd.randint(1, 12)
    theta = 1 + rfr(0, 2) + Fr(1, 1000)
    zmk = [rfr(0, 1) + Fr(1, 20) for _ in range(N)]
    L = [rnd.choice([3, 5, 7, 9, 27]) for _ in range(N)]
    sig = [rfr(0, 3) / 50 for _ in range(N)]
    sig[0] += Fr(1, 1000)
    rho = [Fr(0)]
    for k in range(N):
        rho.append(theta * (rho[k] + sig[k]) / (zmk[k] * L[k]))
        assert rho[k + 1] > 0
        assert zmk[k] * L[k] * rho[k + 1] - sig[k] - rho[k] == (theta - 1) * (rho[k] + sig[k]) > 0
    for k in range(N + 1):
        closed = sum((sig[j] * math.prod([theta / (zmk[i] * L[i]) for i in range(j, k)]) for j in range(k)), Fr(0))
        assert closed == rho[k]
    zmin, Lam = min(zmk), min(L)
    if zmin * Lam > theta:
        assert max(rho) <= theta * max(sig) / (zmin * Lam - theta)
    cnt += 1
OUT["A5_theta_and_level_dependent_z_cases"] = cnt
# theta -> 1: L = 3, z_- = 1/2 (< 2/3), theta = 5/4 < 3 z_-: bounded windows, although (3.12) does not apply
r, mx = Fr(0), Fr(0)
for k in range(200):
    r = Fr(5, 4) * (r + Fr(1, 100)) / (Fr(1, 2) * 3)
    mx = max(mx, r)
assert mx <= Fr(5, 4) * Fr(1, 100) / (Fr(3, 2) - Fr(5, 4))
OUT["A5_z_half_L3_theta_5_4_max_rho_over_sigma"] = float(mx * 100)

# (c) tail form for growing blocks: Lam := min_{i >= k0} L_i, z_- Lam > 2  =>  for k >= k0:
#     rho_k <= (2/(z_- Lam))^(k-k0) rho_{k0} + 2 sbar/(z_- Lam - 2)        (any z_- > 0, in particular z_- <= 2/3)
cnt = 0
for _ in range(600):
    N = rnd.randint(2, 16)
    zm = rfr(0, 1) + Fr(1, 20)
    L = sorted(rnd.choice([3, 5, 7, 9, 11, 13, 27, 81, 243]) for _ in range(N))        # non-decreasing in k
    sig = [rfr(0, 3) / 50 for _ in range(N)]
    sig[0] += Fr(1, 1000)
    sbar = max(sig)
    rho = [Fr(0)]
    for k in range(N):
        rho.append(2 * (rho[k] + sig[k]) / (zm * L[k]))
    for k0 in range(N):
        Lam = min(L[k0:])
        if zm * Lam > 2:
            qL = Fr(2) / (zm * Lam)
            for k in range(k0, N + 1):
                assert rho[k] <= qL ** (k - k0) * rho[k0] + 2 * sbar / (zm * Lam - 2)
            cnt += 1
OUT["A5_tail_bound_growing_L_cases"] = cnt

# ------------------------------------------------------------------ A6. free flat-channel map, L = 3: joint condition
# mu_k = 3 mu_{k+1} / (1 + mu_{k+1});  z = 1/(1+mu_{k+1}) >= z_- on |mu_{k+1}| <= rho_{k+1} iff rho_{k+1} <= 1/z_- - 1.
zm, sbar = Fr(9, 10), Fr(7, 180)
rho = [Fr(0)]
for k in range(60):
    rho.append(2 * (rho[k] + sbar) / (zm * 3))
    assert rho[k + 1] <= 2 * sbar / (3 * zm - 2) == Fr(1, 9) == 1 / zm - 1          # (3.12); window inside z >= z_-
    assert 1 / (1 + rho[k + 1]) >= zm
    assert 3 * rho[k + 1] / (1 + rho[k + 1]) > rho[k]                                # (H2), upper face, free map
    assert -3 * rho[k + 1] / (1 - rho[k + 1]) < -rho[k]                              # (H2), lower face, free map
OUT["A6_free_map_joint_condition"] = {"z_minus": float(zm), "sigma_bar": float(sbar), "rho_60": float(rho[60])}
# with sigma_k = 0 for all k the recursion of Lemma R gives rho_k = 0: the natural sigma of the free map is excluded
rho = [Fr(0)]
for k in range(5):
    rho.append(2 * (rho[k] + 0) / (zm * 3))
assert all(x == 0 for x in rho)

# ------------------------------------------------------------------ B. adversarial toy flows (float64)
# One-step maps satisfy (H1) and (3.7) on W_{k+1}; outside W_{k+1} they are continuous but violate the gates.
# z_- < 2/3, block sizes growing with k, rho_0 = 0.  A point x* in X_1 with c_0(x*) = (bar, 0) is searched by
# level-by-level bounding boxes of X_j on grids, then Newton.  This is a sanity test, not a proof.


def make_cfg(seed, Ls, zm, zp):
    rng = np.random.default_rng(seed)
    N = len(Ls)
    Lk = np.array(Ls, dtype=float)
    lk = np.log(Lk)
    s, bar = 0.3, 2.0
    tk = np.concatenate([[0.0], np.cumsum(lk)])
    fl, ce = bar + 0.5 * s * tk, bar + 2.0 * s * tk
    drift = np.concatenate([[0.0], 0.25 * s * lk])
    sig = rng.uniform(0.01, 0.05, size=N)
    rho = np.zeros(N + 1)
    for k in range(N):
        rho[k + 1] = 2.0 * (rho[k] + sig[k]) / (zm * Lk[k])
    return dict(N=N, Lk=Lk, lk=lk, s=s, bar=bar, tk=tk, fl=fl, ce=ce, drift=drift, sig=sig, rho=rho, zm=zm, zp=zp,
                w=rng.uniform(2.0, 9.0, size=(N, 8)), ph=rng.uniform(0.0, 2 * math.pi, size=(N, 8)),
                amp=rng.uniform(20.0, 60.0, size=(N, 2)))


def step(c, k, b, m):
    """level k+1 -> k.  Returns beta_k, mu_k, Z, dout (dout = 0 iff the input lies in W_{k+1})."""
    y = (b - c["fl"][k + 1]) / (c["ce"][k + 1] - c["fl"][k + 1])
    x = m / c["rho"][k + 1]
    w, ph = c["w"][k], c["ph"][k]
    D = np.sin(w[0] * y + ph[0]) * np.cos(w[1] * x + ph[1])
    Z = c["zm"] + (c["zp"] - c["zm"]) * 0.5 * (1.0 + np.sin(w[2] * y + ph[2]) * np.sin(w[3] * x + ph[3]))
    E = np.cos(w[4] * y + ph[4] + w[5] * x)
    dout = np.maximum(0.0, np.maximum(np.maximum(-y, y - 1.0), np.abs(x) - 1.0))
    wild_b = c["amp"][k, 0] * dout * np.sin(w[6] * (x + y) + ph[6])
    wild_m = c["amp"][k, 1] * dout * np.cos(w[7] * (x - y) + ph[7]) * (c["rho"][k] + c["sig"][k])
    bk = b - c["s"] * c["lk"][k] + c["drift"][k + 1] * D + wild_b
    mk = Z * c["Lk"][k] * m + c["sig"][k] * E + wild_m
    return bk, mk, Z, dout


def trail(c, b, m):
    N = c["N"]
    bs, ms, Zs, ds = [None] * (N + 1), [None] * (N + 1), [None] * N, [None] * N
    bs[N], ms[N] = b, m
    for k in range(N - 1, -1, -1):
        bs[k], ms[k], Zs[k], ds[k] = step(c, k, bs[k + 1], ms[k + 1])
    return bs, ms, Zs, ds


def in_windows(c, bs, ms, jmin):
    ok = np.ones(np.shape(bs[c["N"]]), dtype=bool)
    for j in range(jmin, c["N"] + 1):
        ok &= (bs[j] >= c["fl"][j]) & (bs[j] <= c["ce"][j]) & (np.abs(ms[j]) <= c["rho"][j])
    return ok


def grid(box, G):
    bb = np.linspace(box[0][0], box[0][1], G)
    mm = np.linspace(box[1][0], box[1][1], G)
    return np.meshgrid(bb, mm, indexing="ij")


def solve(c, G=500):
    N = c["N"]
    box = [(c["fl"][N], c["ce"][N]), (-c["rho"][N], c["rho"][N])]
    # bounding boxes of X_j, j = N-1, ..., 1
    for j in range(N - 1, 0, -1):
        B, M = grid(box, G)
        bs, ms, _, _ = trail(c, B, M)
        ok = in_windows(c, bs, ms, j)
        assert ok.any(), ("empty grid mask for X_j", j)
        ib, im = np.where(ok.any(axis=1))[0], np.where(ok.any(axis=0))[0]
        hb, hm = (box[0][1] - box[0][0]) / (G - 1), (box[1][1] - box[1][0]) / (G - 1)
        box = [(max(box[0][0], box[0][0] + (ib[0] - 1) * hb), min(box[0][1], box[0][0] + (ib[-1] + 1) * hb)),
               (max(box[1][0], box[1][0] + (im[0] - 1) * hm), min(box[1][1], box[1][0] + (im[-1] + 1) * hm))]
    # cells of the grid over the bounding box of X_1 whose four corners lie in X_1 and on which both
    # components of c_0 - (bar, 0) change sign; Newton from the centre of each candidate cell.
    f = lambda v: np.array([float(trail(c, v[0], v[1])[0][0]) - c["bar"], float(trail(c, v[0], v[1])[1][0])])
    for GG in (G, 2 * G, 4 * G):
        B, M = grid(box, GG)
        bs, ms, _, _ = trail(c, B, M)
        ok = in_windows(c, bs, ms, 1)
        f1, f2 = bs[0] - c["bar"], ms[0]
        okc = ok[:-1, :-1] & ok[1:, :-1] & ok[:-1, 1:] & ok[1:, 1:]

        def changes(g):
            lo = np.minimum(np.minimum(g[:-1, :-1], g[1:, :-1]), np.minimum(g[:-1, 1:], g[1:, 1:]))
            hi = np.maximum(np.maximum(g[:-1, :-1], g[1:, :-1]), np.maximum(g[:-1, 1:], g[1:, 1:]))
            return (lo <= 0) & (hi >= 0)

        cand = np.argwhere(okc & changes(f1) & changes(f2))
        hb, hm = (box[0][1] - box[0][0]) / (GG - 1), (box[1][1] - box[1][0]) / (GG - 1)
        for i, j in cand:
            x = np.array([B[i, j] + 0.5 * hb, M[i, j] + 0.5 * hm])
            good = True
            for _ in range(40):
                F = f(x)
                J = np.zeros((2, 2))
                for jj, h in enumerate((1e-3 * hb, 1e-3 * hm)):
                    e = np.zeros(2)
                    e[jj] = h
                    J[:, jj] = (f(x + e) - f(x - e)) / (2 * h)
                if abs(np.linalg.det(J)) < 1e-300:
                    good = False
                    break
                dx = np.linalg.solve(J, F)
                x = x - dx
                if abs(x[0] - B[i, j] - 0.5 * hb) > 3 * hb or abs(x[1] - M[i, j] - 0.5 * hm) > 3 * hm:
                    good = False
                    break
                if abs(dx[0]) < 1e-14 and abs(dx[1]) < 1e-16:
                    break
            if not good:
                continue
            bs1, ms1, _, ds1 = trail(c, x[0], x[1])
            if abs(float(bs1[0]) - c["bar"]) < 1e-10 and abs(float(ms1[0])) < 1e-10 * c["rho"][1] \
                    and all(float(d) == 0.0 for d in ds1) and bool(in_windows(c, bs1, ms1, 1)):
                return x, int(len(cand)), GG
    raise AssertionError("no zero of c_0 - (bar,0) located in X_1")


runs = []
configs = [
    ("grow_3_5_7_9_z0.50", [3, 5, 7, 9], 0.50, 1.40),
    ("grow_3_5_7_9_11_z0.60", [3, 5, 7, 9, 11], 0.60, 1.10),
    ("const3_z0.40", [3, 3, 3, 3], 0.40, 0.90),
    ("grow_3_9_27_z0.30", [3, 9, 27], 0.30, 0.95),
    ("const3_z0.75", [3, 3, 3, 3, 3], 0.75, 1.25),
]
for name, Ls, zm, zp in configs:
    for seed in (11, 12, 13, 14):
        c = make_cfg(seed, Ls, zm, zp)
        N = c["N"]
        assert c["rho"][0] == 0.0 and np.all(c["rho"][1:] > 0)
        # one-step gates on the faces of W_{k+1} (inputs in W_{k+1}: dout = 0)
        for k in range(N):
            n = 4001
            mm = np.linspace(-c["rho"][k + 1], c["rho"][k + 1], n)
            bb = np.linspace(c["fl"][k + 1], c["ce"][k + 1], n)
            assert np.all(step(c, k, np.full(n, c["fl"][k + 1]), mm)[0] < c["fl"][k])
            assert np.all(step(c, k, np.full(n, c["ce"][k + 1]), mm)[0] > c["ce"][k])
            assert np.all(step(c, k, bb, np.full(n, c["rho"][k + 1]))[1] > c["rho"][k])
            assert np.all(step(c, k, bb, np.full(n, -c["rho"][k + 1]))[1] < -c["rho"][k])
        x, ncand, GG = solve(c)
        bs, ms, Zs, ds = trail(c, x[0], x[1])
        bs = [float(v) for v in bs]
        ms = [float(v) for v in ms]
        assert abs(bs[0] - c["bar"]) < 1e-9 and abs(ms[0]) < 1e-9 * c["rho"][1], (name, seed, bs[0], ms[0])   # (C4), k = 0
        for k in range(1, N + 1):
            assert c["fl"][k] - 1e-9 <= bs[k] <= c["ce"][k] + 1e-9 and abs(ms[k]) <= c["rho"][k] * (1 + 1e-9)   # (C4)
            assert abs(bs[k] - c["bar"] - c["s"] * c["tk"][k]) <= np.sum(c["drift"][1:k + 1]) + 1e-9             # (C5)
        assert abs(ms[N]) <= c["rho"][N]                                                                          # (C6)
        for k in range(N):
            assert float(ds[k]) == 0.0                                                                            # trail in X_1
            assert abs(bs[k + 1] - bs[k] - c["s"] * c["lk"][k]) <= c["drift"][k + 1] + 1e-12                       # (H1)
            assert c["zm"] - 1e-12 <= float(Zs[k]) and abs(ms[k] - float(Zs[k]) * c["Lk"][k] * ms[k + 1]) <= c["sig"][k] + 1e-12  # (3.7)
        runs.append({"config": name, "seed": seed, "z_minus": zm, "L": Ls, "rho": c["rho"].tolist(),
                     "x_star": [float(x[0]), float(x[1])], "candidate_cells": ncand, "grid": GG, "mu_trail": ms, "beta_trail": bs,
                     "rho_N_over_bound_3_11": float(c["rho"][N] / sum(c["sig"][j] * (2 / (3 * zm)) ** (N - j) for j in range(N)))})
OUT["B_toy_runs"] = runs
OUT["B_toy_runs_count"] = len(runs)

OUT["status"] = "all assertions passed"
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "S_mass_check.json"), "w") as fh:
    json.dump(OUT, fh, indent=1, sort_keys=True)
print(json.dumps({k: OUT[k] for k in OUT if k != "B_toy_runs"}, sort_keys=True))
