#!/usr/bin/env python3
"""Numerical checks for 16_determinant_in_rep.md.

Run:  python3 -I -B 16_determinant_in_rep_check.py
Python 3 + numpy only, fixed seeds, writes 16_determinant_in_rep_check.json next to this file.

Sections
  A  Hermitian Euclidean gamma matrices, four-gamma trace identity.
  B  t^2-coefficient of the continuum adjoint Majorana loop integrand = P_F(k)   (note, R3.3).
  C  S^3 averages; shell coefficients of P_G (October poleVec) and P_F; ratio 9/11 (note, R3.4).
  D  Lattice Wilson fermion with mass regulator mu: gauge identity and logarithmic slope (note, R3.6; evidence only).
  E  Constants of R2 (M, R_0, s_0, eps', bar S_{q,r}), threshold log(hatBeta) of the cubic inequality.
  F  Finite torus 6x3^3, lifted operator L = D_W + Q^T Q: C01 bounds, gauge invariance, symmetry tests,
     complex multiplicative perturbation bound (note, Lemma A; R1(d)).
  G  B_4 acting on Lambda^2 R^4: <chi^2> = 1.
"""
import json
import math
import os
import time

import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "16_determinant_in_rep_check.json")
res = {}

# ----------------------------------------------------------------------------- A
def gammas():
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    Z = np.zeros((2, 2), dtype=complex)
    I2 = np.eye(2, dtype=complex)
    g = [np.block([[Z, I2], [I2, Z]])]
    for s in (sx, sy, sz):
        g.append(np.block([[Z, -1j * s], [1j * s, Z]]))
    return g


GAM = gammas()
I4 = np.eye(4, dtype=complex)
for mu in range(4):
    assert np.allclose(GAM[mu], GAM[mu].conj().T)
    for nu in range(4):
        acomm = GAM[mu] @ GAM[nu] + GAM[nu] @ GAM[mu]
        assert np.allclose(acomm, 2.0 * (mu == nu) * I4)
err = 0.0
for a in range(4):
    for m in range(4):
        for b in range(4):
            for n in range(4):
                lhs = np.trace(GAM[a] @ GAM[m] @ GAM[b] @ GAM[n])
                rhs = 4.0 * ((a == m) * (b == n) - (a == b) * (m == n) + (a == n) * (m == b))
                err = max(err, abs(lhs - rhs))
assert err < 1e-12
res["A_trace_identity_max_error"] = err

# ----------------------------------------------------------------------------- B
C_G = 8.0  # October casimir for SU(2): C_G = 2 N^2


def P_F(k):
    k0, k1 = k[0], k[1]
    r2 = float(np.dot(k, k))
    return 2.0 * C_G * (8.0 * k1 ** 2 * k0 ** 2 / r2 ** 4 - 2.0 * k1 ** 2 / r2 ** 3 - 2.0 * k0 ** 2 / r2 ** 3 + 1.0 / r2 ** 2)


def P_G(k):
    k0, k1 = k[0], k[1]
    r2 = float(np.dot(k, k))
    return 4.0 * C_G * (k1 ** 2 / r2 ** 3 - 4.0 * k1 ** 2 * k0 ** 2 / r2 ** 4 - 1.0 / r2 ** 2)


def slash(k):
    return sum(k[i] * GAM[i] for i in range(4))


def cont_integrand(k, t):
    # (C_G/4) tr[ G(k) (i gamma_1) G(k + t e_0) (i gamma_1) ],  G(k) = (i kslash)^{-1}
    kp = k.copy()
    kp[0] += t
    G = np.linalg.inv(1j * slash(k))
    Gp = np.linalg.inv(1j * slash(kp))
    v = 1j * GAM[1]
    return (C_G / 4.0) * np.trace(G @ v @ Gp @ v)


rng = np.random.default_rng(20261125)
maxrel = 0.0
for _ in range(40):
    k = rng.normal(size=4)
    k *= (0.5 + rng.random()) / np.linalg.norm(k)
    h = 2e-3
    f = lambda t: cont_integrand(k, t)
    d2 = (-f(2 * h) + 16 * f(h) - 30 * f(0.0) + 16 * f(-h) - f(-2 * h)) / (12 * h * h)
    assert abs(d2.imag) < 1e-6 * (1 + abs(d2.real))
    maxrel = max(maxrel, abs(d2.real - P_F(k)) / (abs(P_F(k)) + 1e-3))
assert maxrel < 1e-6, maxrel
res["B_t2_coefficient_max_rel_error"] = maxrel

# ----------------------------------------------------------------------------- C
x, w = np.polynomial.hermite_e.hermegauss(8)
w = w / w.sum()
X = np.array(np.meshgrid(x, x, x, x, indexing="ij")).reshape(4, -1)
Wt = np.einsum("i,j,k,l->ijkl", w, w, w, w).ravel()
r2 = (X ** 2).sum(axis=0)
E = lambda f: float((Wt * f).sum())
Er2, Er4 = E(r2), E(r2 ** 2)
avg_w2 = E(X[1] ** 2) / Er2
avg_w2w2 = E(X[1] ** 2 * X[0] ** 2) / Er4
avg_w4 = E(X[1] ** 4) / Er4
assert abs(avg_w2 - 0.25) < 1e-12 and abs(avg_w2w2 - 1.0 / 24.0) < 1e-12 and abs(avg_w4 - 0.125) < 1e-12
# P(omega) on the unit sphere is a polynomial; shell integral = |S^3| <P> log(1/mu), |S^3| = 2 pi^2
avgPG = 4.0 * C_G * (avg_w2 - 4.0 * avg_w2w2 - 1.0)
avgPF = 2.0 * C_G * (8.0 * avg_w2w2 - 2.0 * avg_w2 - 2.0 * avg_w2 + 1.0)
coefG = 2.0 * math.pi ** 2 / (2.0 * math.pi) ** 4 * avgPG
coefF = 2.0 * math.pi ** 2 / (2.0 * math.pi) ** 4 * avgPF
s_G = 11.0 * C_G / (24.0 * math.pi ** 2)
assert abs(coefG + s_G) < 1e-12
assert abs(coefF - 2.0 * C_G / (24.0 * math.pi ** 2)) < 1e-12
assert abs((coefG + coefF) / coefG - 9.0 / 11.0) < 1e-12
assert abs(coefF / (-coefG) - 2.0 / 11.0) < 1e-12 and 2.0 / 11.0 < 0.25
res["C"] = {
    "avg_w1^2": avg_w2, "avg_w0^2w1^2": avg_w2w2, "avg_w1^4": avg_w4,
    "shell_coefficient_gauge_ghost": coefG, "shell_coefficient_majorana": coefF,
    "slopeConstant_SU2": s_G, "ratio_total_over_gauge": (coefG + coefF) / coefG,
}

# ----------------------------------------------------------------------------- D
def lattice_bubble(mu, n, r=1.0):
    """Brillouin-zone averages of tr[G v d2G v], tr[G w], tr[G v G v] for
       D_0(k) = mu + r sum(1-cos k) + i sum gamma sin k,  v = d/dk_1 D_0,  w = d^2/dk_1^2 D_0,  d2G = d^2/dk_0^2 G.
       Evenness in every k_mu reduces the zone to [0,pi]^4; midpoint rule in u after the periodic map
       k = pi (u - sin(2 pi u)/(2 pi)), u in [0,1] (Jacobian vanishing at both ends)."""
    u = (np.arange(n) + 0.5) / n
    kk = np.pi * (u - np.sin(2 * np.pi * u) / (2 * np.pi))
    jac = (1.0 - np.cos(2 * np.pi * u)) / n
    k1, k2, k3 = np.meshgrid(kk, kk, kk, indexing="ij")
    j1, j2, j3 = np.meshgrid(jac, jac, jac, indexing="ij")
    wts = (j1 * j2 * j3).ravel()
    k1, k2, k3 = k1.ravel(), k2.ravel(), k3.ravel()
    base = mu + r * ((1 - np.cos(k1)) + (1 - np.cos(k2)) + (1 - np.cos(k3)))
    s1, s2, s3 = np.sin(k1), np.sin(k2), np.sin(k3)
    spat = s1[:, None, None] * GAM[1] + s2[:, None, None] * GAM[2] + s3[:, None, None] * GAM[3]
    ssq = s1 ** 2 + s2 ** 2 + s3 ** 2
    vt = r * s1[:, None, None] * I4 + 1j * np.cos(k1)[:, None, None] * GAM[1]
    wm = r * np.cos(k1)[:, None, None] * I4 - 1j * s1[:, None, None] * GAM[1]
    tot = np.zeros(3, dtype=complex)
    for k0, j0 in zip(kk, jac):
        Ms = base + r * (1 - math.cos(k0))
        den = Ms ** 2 + ssq + math.sin(k0) ** 2
        G = (Ms[:, None, None] * I4 - 1j * (spat + math.sin(k0) * GAM[0])) / den[:, None, None]
        D1 = r * math.sin(k0) * I4 + 1j * math.cos(k0) * GAM[0]
        D2 = r * math.cos(k0) * I4 - 1j * math.sin(k0) * GAM[0]
        GD1 = G @ D1
        d2G = 2.0 * (GD1 @ GD1 @ G) - G @ D2 @ G
        Gv = G @ vt
        tot[0] += j0 * np.einsum("n,nij,nji->", wts, Gv @ d2G, vt)
        tot[1] += j0 * np.einsum("n,nij,nji->", wts, G, wm)
        tot[2] += j0 * np.einsum("n,nij,nji->", wts, Gv, Gv)
    return tot


D = {}
target = 2.0 * C_G / (24.0 * math.pi ** 2)  # coefficient of log(1/mu) per Majorana adjoint species


def alpha_lat(mu_, n_, r_):
    b2, trw, trvv = lattice_bubble(mu_, n_, r_)
    assert abs(b2.imag) < 1e-9 and abs(trw.imag) < 1e-9 and abs(trvv.imag) < 1e-9
    # lattice gauge identity  int tr[G d^2D_0/dk_1^2] = int tr[G dD_0/dk_1 G dD_0/dk_1]
    assert abs(trw.real - trvv.real) < 1e-8 * abs(trw.real), (mu_, n_, r_, trw, trvv)
    return (C_G / 4.0) * b2.real


# D1: naive fermions (r = 0): sixteen species
An = {mu_: alpha_lat(mu_, n_, 0.0) for mu_, n_ in [(0.4, 24), (0.2, 32), (0.1, 40)]}
n_fine = (An[0.1] - An[0.2]) / math.log(2.0) / (16.0 * target)
n_coarse = (An[0.2] - An[0.4]) / math.log(2.0) / (16.0 * target)
assert abs(n_fine - 1.0) < abs(n_coarse - 1.0) < 0.06 and abs(n_fine - 1.0) < 0.04
D["naive_r=0"] = {"alpha": {str(k_): v_ for k_, v_ in An.items()}, "slope_over_16target_0.1_0.2": n_fine,
                  "slope_over_16target_0.2_0.4": n_coarse}

# D2: Wilson fermions (r = 1), mass regulator mu
grid = [(0.1, 40), (0.05, 48), (0.025, 56), (0.0125, 64), (0.00625, 72), (0.003125, 80)]
Aw = {mu_: alpha_lat(mu_, n_, 1.0) for mu_, n_ in grid}
conv = abs(alpha_lat(0.003125, 64, 1.0) - Aw[0.003125]) / abs(Aw[0.003125])
assert conv < 2e-4, conv
mus = np.array(sorted(Aw))
Avals = np.array([Aw[m_] for m_ in mus])
slopes = [(Aw[mus[i]] - Aw[mus[i + 1]]) / math.log(2.0) / target for i in range(len(mus) - 1)]
assert all(sl > 1.0 for sl in slopes) and all(slopes[i] < slopes[i + 1] for i in range(len(slopes) - 1))
# model A(mu) = a log(1/mu) + c + d mu log(1/mu) + e mu   (power counting: note R3.6)
Xfit = np.stack([np.log(1.0 / mus), np.ones_like(mus), mus * np.log(1.0 / mus), mus], axis=1)
coef6 = np.linalg.lstsq(Xfit, Avals, rcond=None)[0]
coef5 = np.linalg.lstsq(Xfit[:5], Avals[:5], rcond=None)[0]
assert abs(coef6[0] / target - 1.0) < 0.01 and abs(coef5[0] / target - 1.0) < 0.01
assert coef6[0] > 0
D["wilson_r=1"] = {"alpha": {str(k_): v_ for k_, v_ in Aw.items()}, "grid_convergence_rel": conv,
                   "two_point_slopes_over_target(small mu first)": slopes,
                   "fit_a_over_target_6pts": coef6[0] / target, "fit_a_over_target_5pts": coef5[0] / target,
                   "fit_coefficients_6pts[a,c,d,e]": [float(v_) for v_ in coef6]}
D["target_log_coefficient"] = target
res["D"] = D

# ----------------------------------------------------------------------------- E
M = 2592.0
R0 = 1.0 / (1024.0 * M)
s0 = 2.0 * R0
eps = 1.0 / (200.0 * M * M)
eps1 = 13.0 / (3200.0 * M * M)
c_neu = 100.0 * M
assert 8.0 * math.expm1(s0) + math.expm1(16.0 * s0) <= 96.0 * R0
assert math.sqrt(1.0 - 2.0 / (c_neu * M) + 100.0 / c_neu ** 2) <= 1.0 - eps
assert (1.0 - eps) + 96.0 * R0 / c_neu <= 1.0 - eps1 + 1e-18
assert abs(96.0 * R0 - 3.0 / (32.0 * M)) < 1e-18


def log10_Sbar(q, r):
    p = (q + 1) * r + 2
    # bar S_{q,r} = 3072 (64 pi r)^r 6^p s0^{-r} * 2 (p-1)! / eps'^p      (note, R2.7)
    val = (math.log10(3072.0) + r * math.log10(64.0 * math.pi * r) + p * math.log10(6.0)
           - r * math.log10(s0) + math.log10(2.0) + math.lgamma(p) / math.log(10.0) - p * math.log10(eps1))
    return p, val


def threshold_x(lnC):
    f = lambda xx: 0.4 * xx - 3.0 * math.log(xx) ** 2 - lnC
    lo, hi = 70.0, 1e7
    assert f(lo) < 0 < f(hi)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return hi


# monotonicity of x -> 0.4 x - 3 log(x)^2 for x >= 70
assert all(0.4 - 6.0 * math.log(xx) / xx > 0 for xx in np.linspace(70.0, 1e5, 2000))
# sum_{k>=1} k^n exp(-e k) <= 2 n!/e^{n+1}  (0 < e <= 1): spot check
for n_, e_ in [(0, 0.3), (3, 0.05), (7, 0.2), (19, 0.5)]:
    kk_ = np.arange(1, 4000)
    assert float((kk_.astype(float) ** n_ * np.exp(-e_ * kk_)).sum()) <= 2.0 * math.factorial(n_) / e_ ** (n_ + 1)
# box geometry of Omega_k: side w_k = 3(2 floor(k/2)+1) <= 3(k+1) <= 6k
assert all(3 * (2 * (k_ // 2) + 1) <= 3 * (k_ + 1) <= 6 * k_ for k_ in range(1, 2000))
Etab = {}
for (q, r, kap) in [(2, 6, 1.0), (2, 8, 1.0), (3, 6, 1.0), (2, 6, 100.0)]:
    p, l10 = log10_Sbar(q, r)
    lnC = math.log(64.0) + kap + l10 * math.log(10.0)
    xs = threshold_x(lnC)
    Etab["q=%d,r=%d,kappa=%g" % (q, r, kap)] = {"p": p, "log10_Sbar": l10, "log_hatBeta_threshold": xs,
                                                 "log10_hatBeta_threshold": xs / math.log(10.0)}
res["E"] = {"M": M, "R0": R0, "s0": s0, "eps": eps, "eps_prime": eps1, "table": Etab}

# ----------------------------------------------------------------------------- F
# some BLAS builds raise spurious floating-point flags inside matmul; all results are checked for finiteness below
np.seterr(all="ignore")
DIMS = (6, 3, 3, 3)
V = int(np.prod(DIMS))
NS = 12


def site_index(xv):
    return int(np.ravel_multi_index(tuple(int(c) % DIMS[i] for i, c in enumerate(xv)), DIMS))


SITES = [np.array(np.unravel_index(i, DIMS)) for i in range(V)]
EYE3 = np.eye(3)


def rand_so3(rg):
    a, b, c, d = (lambda qv: qv / np.linalg.norm(qv))(rg.normal(size=4))
    return np.array([[a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)],
                     [2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)],
                     [2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d]])


def build_L(R, m=0.0, Rinv=None):
    """R[x,mu]: 3x3 link matrix (transport from x+mu to x); Rinv: algebraic inverses (default transpose).
       Antiperiodic in direction 0. Returns L = D_W + Q^sharp Q and Q, Q^sharp."""
    if Rinv is None:
        Rinv = np.transpose(R, (0, 1, 3, 2))
    Dw = np.zeros((V * NS, V * NS), dtype=complex)
    for i in range(V):
        Dw[i * NS:(i + 1) * NS, i * NS:(i + 1) * NS] += (m + 4.0) * np.eye(NS)
        xv = SITES[i]
        for mu in range(4):
            e = np.zeros(4, dtype=int)
            e[mu] = 1
            j = site_index(xv + e)
            sgn = -1.0 if (mu == 0 and xv[0] == DIMS[0] - 1) else 1.0
            Pm = 0.5 * (I4 - GAM[mu])
            Pp = 0.5 * (I4 + GAM[mu])
            Dw[i * NS:(i + 1) * NS, j * NS:(j + 1) * NS] -= sgn * np.kron(Pm, R[i, mu])
            Dw[j * NS:(j + 1) * NS, i * NS:(i + 1) * NS] -= sgn * np.kron(Pp, Rinv[i, mu])
    cells = [(c0,) for c0 in range(DIMS[0] // 3)]
    Vc = len(cells)
    Q = np.zeros((Vc * NS, V * NS), dtype=complex)
    Qs = np.zeros((V * NS, Vc * NS), dtype=complex)
    for ci, (c0,) in enumerate(cells):
        root = np.array([3 * c0, 0, 0, 0])
        for r0 in range(3):
            for r1 in range(3):
                for r2_ in range(3):
                    for r3 in range(3):
                        rr = (r0, r1, r2_, r3)
                        cur = root.copy()
                        W = EYE3.astype(complex)
                        Winv = EYE3.astype(complex)
                        for mu in range(4):
                            for _ in range(rr[mu]):
                                i = site_index(cur)
                                W = W @ R[i, mu]
                                Winv = Rinv[i, mu] @ Winv
                                cur[mu] += 1
                        xi = site_index(cur)
                        Q[ci * NS:(ci + 1) * NS, xi * NS:(xi + 1) * NS] = np.kron(I4, W) / 9.0
                        Qs[xi * NS:(xi + 1) * NS, ci * NS:(ci + 1) * NS] = np.kron(I4, Winv) / 9.0
    return Dw + Qs @ Q, Q, Qs


def F_of(R, m=0.0):
    L, _, _ = build_L(R, m)
    assert np.all(np.isfinite(L))
    sign, logabs = np.linalg.slogdet(L)
    assert np.isfinite(logabs)
    return 0.5 * logabs, sign, L


def translate(R, b):
    out = np.empty_like(R)
    for i in range(V):
        out[i] = R[site_index(SITES[i] + np.array(b))]
    return out


def swap12(R):
    # U'(x, mu) = U(s x, s mu), s exchanging axes 1 and 2
    perm = [0, 2, 1, 3]
    out = np.empty_like(R)
    for i in range(V):
        xv = SITES[i]
        j = site_index(xv[perm])
        for mu in range(4):
            out[i, mu] = R[j, perm[mu]]
    return out


def gauge(R, g):
    out = np.empty_like(R)
    for i in range(V):
        for mu in range(4):
            e = np.zeros(4, dtype=int)
            e[mu] = 1
            out[i, mu] = g[i] @ R[i, mu] @ g[site_index(SITES[i] + e)].T
    return out


rgF = np.random.default_rng(85)
Rlinks = np.array([[rand_so3(rgF) for _ in range(4)] for _ in range(V)])
Fd = {}
for m_ in (0.0, -1.0 / 2592.0, 1.0 / 2592.0):
    F0, sign0, L0 = F_of(Rlinks, m_)
    herm_min = float(np.linalg.eigvalsh(0.5 * (L0 + L0.conj().T)).min())
    opnorm = float(np.linalg.norm(L0, 2))
    assert abs(sign0 - 1.0) < 1e-8, sign0          # det L > 0
    assert herm_min >= 1.0 / 2592.0 and opnorm < 10.0
    assert np.allclose(L0.conj().T, np.kron(np.eye(V), np.kron(GAM[0] @ GAM[1] @ GAM[2] @ GAM[3], EYE3)) @ L0 @
                       np.kron(np.eye(V), np.kron(GAM[0] @ GAM[1] @ GAM[2] @ GAM[3], EYE3)), atol=1e-10)
    Fd["m=%+.6f" % m_] = {"F": F0, "min_eig_Re_L": herm_min, "norm_L": opnorm}
F0, _, L0 = F_of(Rlinks, 0.0)
_, Q0, Qs0 = build_L(Rlinks, 0.0)
assert np.allclose(Q0 @ Qs0, np.eye(Q0.shape[0]), atol=1e-12)
gs = np.array([rand_so3(rgF) for _ in range(V)])
dF_gauge = abs(F_of(gauge(Rlinks, gs))[0] - F0)
dF_t3 = abs(F_of(translate(Rlinks, (3, 0, 0, 0)))[0] - F0)
dF_t1 = abs(F_of(translate(Rlinks, (1, 0, 0, 0)))[0] - F0)
dF_s1 = abs(F_of(translate(Rlinks, (0, 1, 0, 0)))[0] - F0)
dF_sw = abs(F_of(swap12(Rlinks))[0] - F0)
assert dF_gauge < 1e-8 and dF_t3 < 1e-8
assert dF_t1 > 1e-4 and dF_s1 > 1e-4 and dF_sw > 1e-4
Fd.update({"|F(gauge U)-F(U)|": dF_gauge, "|F(translate 3 e0)-F|": dF_t3, "|F(translate e0)-F|": dF_t1,
           "|F(translate e1)-F|": dF_s1, "|F(swap axes 1,2)-F|": dF_sw})


def expm3(Xm):
    out = np.eye(3, dtype=complex)
    term = np.eye(3, dtype=complex)
    for n_ in range(1, 30):
        term = term @ Xm / n_
        out = out + term
    return out


def ad_matrix(theta):
    a, b, c = theta
    return np.array([[0, -c, b], [c, 0, -a], [-b, a, 0]], dtype=complex)


# complex multiplicative perturbation W_e = exp(t_3 ad A_3) exp(t_2 ad A_2) exp(t_1 ad A_1), s = sup_e sum_j |t_j| ||ad A_{j,e}||
s_target = 0.02
tj = np.array([0.6 + 0.8j, -0.3 + 0.4j, 0.5j])
Adir = rgF.normal(size=(3, V, 4, 3))
norms = np.linalg.norm(Adir, axis=-1)                      # ||ad A|| = Euclidean norm of the rotation vector
s_e = np.einsum("j,jxm->xm", np.abs(tj), norms)
Adir *= s_target / s_e.max()
Rp = np.empty((V, 4, 3, 3), dtype=complex)
Rpinv = np.empty((V, 4, 3, 3), dtype=complex)
for i in range(V):
    for mu in range(4):
        Wm = np.eye(3, dtype=complex)
        Wi = np.eye(3, dtype=complex)
        for j in range(3):
            Wm = expm3(tj[j] * ad_matrix(Adir[j, i, mu])) @ Wm
            Wi = Wi @ expm3(-tj[j] * ad_matrix(Adir[j, i, mu]))
        Rp[i, mu] = Wm @ Rlinks[i, mu]
        Rpinv[i, mu] = Rlinks[i, mu].T @ Wi
Lp, _, _ = build_L(Rp, 0.0, Rpinv)
dL = float(np.linalg.norm(Lp - L0, 2))
bound = 8.0 * math.expm1(s_target) + math.expm1(16.0 * s_target)
assert dL <= bound
Fd.update({"perturbation_s": s_target, "||L'-L||": dL, "bound_8(e^s-1)+(e^16s-1)": bound})
res["F"] = Fd

# ----------------------------------------------------------------------------- G
import itertools

tot = 0.0
cnt = 0
for perm in itertools.permutations(range(4)):
    for signs in itertools.product((1.0, -1.0), repeat=4):
        S = np.zeros((4, 4))
        for i in range(4):
            S[i, perm[i]] = signs[i]
        chi = 0.5 * (np.trace(S) ** 2 - np.trace(S @ S))
        tot += chi * chi
        cnt += 1
assert cnt == 384 and abs(tot / cnt - 1.0) < 1e-12
res["G_B4_Lambda2_mean_chi_squared"] = tot / cnt

res["runtime_seconds"] = time.time() - T0
with open(OUT, "w") as fh:
    json.dump(res, fh, indent=2, sort_keys=True)
print(json.dumps(res, indent=2, sort_keys=True))
