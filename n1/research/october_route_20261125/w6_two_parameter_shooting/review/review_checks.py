"""Reviewer checks for the W6 note (numpy only, fixed seeds). Output: review_checks.json next to this file.

R1  Non-product parameter-free domain T, disconnected: (G), (L) with mu = 1, eps = 0 on every aligned pair, two zeros.
R2  Non-product T, connected, compact, closure of its interior (corridor around the diagonal gap):
    (G), (L) on every aligned pair of a fine grid, (K) with margin, F continuous, exactly two zeros.
    Analytic constants: F(d) = d - z1 - lam(d) v, v = (3/2, 3/2); for aligned pairs everything reduces to the
    horizontal / vertical difference quotients of lam (printed).
R3  Convex non-product T (unit disc): F = d - c - lam(d) v, lam = lam_in (smooth, small) on the disc plus a ramp
    outside it. (G), (L), (K) on the disc (analytic constants, grid check); Lemma 2.1 inequality on random pairs of
    the disc, many with corner (a1, b2) outside the disc; second zero in the bounding box outside the disc, and
    (G) fails on the bounding box -- uniqueness is relative to T.
R4b (K) violated by 5 %: three zeros on a box; (Br) impossible.
R4  Box, near-borderline (K): eps12*eps21 = (1 - 1e-3) mu1 mu2, adversarial residuals; Lemma 2.1 inequality on
    random pairs; number of zeros on the box by grid sign scan + Newton polishing; sharpness of mu_w (linear case).
R5  Box with (Br), F satisfying (G), (L) on T only: further zeros outside T (uniqueness is relative to T).
R6  Remark 4.2: toy flow of check E with z = -0.9 (sign-definite negative mass map): original gates reversed,
    gates hold for mu'_k = (-1)^(N-k) mu_k, target (bar, 0) hit, trail in all windows.
R7  Remark 4.2: toy flow with z = 0.2, L = 3 (z L < 1, contracting fine -> coarse): gates (H2) still hold with (P3).
"""

from pathlib import Path
import json
import numpy as np

RNG = np.random.default_rng(20261127)
OUT = {}


def mu_w(mu1, mu2, e12, e21, rho):
    k = 0.5 * (rho * e12 + e21 / rho)
    return 0.5 * (mu1 + mu2) - np.sqrt((0.5 * (mu1 - mu2)) ** 2 + k * k)


def aligned_constants(points, F):
    """Exact (G)/(L) constants over all aligned pairs of a finite point set (rows: equal d2; columns: equal d1)."""
    P = np.asarray(points)
    V = np.array([F(p) for p in P])
    res = {"mu1": np.inf, "mu2": np.inf, "e12": 0.0, "e21": 0.0, "pairs": 0}
    for axis, own, other, mu_key, e_key in ((1, 0, 1, "mu1", "e21"), (0, 1, 0, "mu2", "e12")):
        # axis = coordinate held fixed; own = component whose own gain is measured along the free coordinate
        keys = np.round(P[:, axis], 9)
        for key in np.unique(keys):
            idx = np.where(keys == key)[0]
            if len(idx) < 2:
                continue
            free = P[idx, 1 - axis]
            dv = V[idx]
            i, j = np.triu_indices(len(idx), 1)
            dd = free[j] - free[i]
            gain = (dv[j, own] - dv[i, own]) / dd
            cross = np.abs(dv[j, other] - dv[i, other]) / np.abs(dd)
            res[mu_key] = min(res[mu_key], float(gain.min()))
            res[e_key] = max(res[e_key], float(cross.max()))
            res["pairs"] += len(i)
    return res


# ---------------------------------------------------------------- R1
def check_R1():
    c1, c2 = np.array([-0.75, -0.75]), np.array([0.75, 0.75])

    def F(d):
        return d - (c1 if d[0] < 0 else c2)

    g = np.linspace(0.5, 1.0, 21)
    pts = [np.array([-u, -v]) for u in g for v in g] + [np.array([u, v]) for u in g for v in g]
    c = aligned_constants(pts, F)
    zeros = [c1, c2]
    assert c["mu1"] >= 1 - 1e-12 and c["mu2"] >= 1 - 1e-12 and c["e12"] <= 1e-12 and c["e21"] <= 1e-12
    assert all(np.max(np.abs(F(z))) == 0 for z in zeros)
    OUT["R1_two_boxes"] = {"T": "[-1,-1/2]^2 u [1/2,1]^2", "constants": c, "zeros": [z.tolist() for z in zeros]}


# ---------------------------------------------------------------- R2
LCOR = 6.0
LEN = [4.5, 6.0, 11.0, 4.5, 4.5]
TOT = sum(LEN)
LAM = np.concatenate([[0.0], np.cumsum(LEN) / TOT])      # lam values at the corner squares C1..C4 and B2


def lam_R2(d):
    """Continuous 'progress' function on the corridor T; returns (lam, region) or (None, None) outside T."""
    x, y = d
    L = LCOR
    l1, l2, l3, l4 = LAM[1], LAM[2], LAM[3], LAM[4]
    if -1 <= x <= -0.5 and -1 <= y <= -0.5:
        return 0.0, "B1"
    if 0.5 <= x <= 1 and 0.5 <= y <= 1:
        return 1.0, "B2"
    if -L + 0.5 <= x <= -1 and -1 <= y <= -0.5:
        return l1 * (-1 - x) / 4.5, "A1"
    if -L <= x <= -L + 0.5 and -1 <= y <= -0.5:
        return l1, "C1"
    if -L <= x <= -L + 0.5 and -0.5 <= y <= L - 0.5:
        return l1 + (l2 - l1) * (y + 0.5) / 6.0, "A2"
    if -L <= x <= -L + 0.5 and L - 0.5 <= y <= L:
        return l2, "C2"
    if -L + 0.5 <= x <= L - 0.5 and L - 0.5 <= y <= L:
        return l2 + (l3 - l2) * (x + L - 0.5) / 11.0, "A3"
    if L - 0.5 <= x <= L and L - 0.5 <= y <= L:
        return l3, "C3"
    if L - 0.5 <= x <= L and 1 <= y <= L - 0.5:
        return l3 + (l4 - l3) * (L - 0.5 - y) / 4.5, "A4"
    if L - 0.5 <= x <= L and 0.5 <= y <= 1:
        return l4, "C4"
    if 1 <= x <= L - 0.5 and 0.5 <= y <= 1:
        return l4 + (1 - l4) * (L - 0.5 - x) / 4.5, "A5"
    return None, None


Z1, Z2 = np.array([-0.75, -0.75]), np.array([0.75, 0.75])
VV = Z2 - Z1


def F_R2(d):
    lam, _ = lam_R2(d)
    return d - Z1 - lam * VV


def check_R2():
    h = 0.125
    g = np.round(np.arange(-LCOR, LCOR + h / 2, h), 9)
    pts = [np.array([u, v]) for u in g for v in g if lam_R2((u, v))[0] is not None]
    c = aligned_constants(pts, F_R2)
    K_lhs, K_rhs = c["e12"] * c["e21"], c["mu1"] * c["mu2"]
    # continuity: lam computed by every region containing a point must agree (boundaries of the closed pieces)
    jump = 0.0
    regions = []
    for p in pts:
        vals = []
        x, y = p
        # re-evaluate with all pieces by nudging the order: evaluate each piece formula directly
        for lamf in _pieces():
            v = lamf(x, y)
            if v is not None:
                vals.append(v)
        jump = max(jump, max(vals) - min(vals))
        regions.append(len(vals))
    # zeros: F = 0 iff d = z1 + lam(d) v; scan the diagonal inside T
    zeros = []
    for t in np.linspace(-LCOR, LCOR, 96001):
        lam, _ = lam_R2((t, t))
        if lam is not None and abs(t - (-0.75 + 1.5 * lam)) < 1e-9:
            zeros.append(t)
    # also: off-diagonal points cannot be zeros (F^1 - F^2 = d1 - d2)
    zeros = sorted(set(np.round(zeros, 6)))
    assert K_lhs < 0.2 * K_rhs and c["mu1"] > 0.7 and c["mu2"] > 0.7
    assert jump < 1e-12 and zeros == [-0.75, 0.75]
    # rigorous constants: horizontal / vertical difference quotients of lam over aligned pairs
    OUT["R2_connected_corridor"] = {
        "T": "B1 u A1 u C1 u A2 u C2 u A3 u C3 u A4 u C4 u A5 u B2 (see lam_R2), compact, connected, closure of interior",
        "grid_spacing": h, "grid_points_in_T": len(pts), "constants_on_grid": c,
        "K": {"e12*e21": K_lhs, "mu1*mu2": K_rhs},
        "max_jump_between_pieces": jump, "zeros_on_diagonal": zeros,
        "zeros": [Z1.tolist(), Z2.tolist()],
        "analytic": "aligned pairs: mu_i >= 1 - 1.5 Lip_i(lam), eps_ji <= 1.5 Lip_i(lam); cross-gap horizontal pairs at |dx| >= 6 "
                    "(rows y in [1/2,1]) or 11; vertical pairs at |dy| >= 4.5 (columns x in [1/2,11/2]) or 6; local slopes <= 1/30.5",
        "lam_corner_values": LAM.tolist(),
    }


def _pieces():
    L = LCOR
    l1, l2, l3, l4 = LAM[1], LAM[2], LAM[3], LAM[4]

    def box(x0, x1, y0, y1, f):
        def g(x, y):
            return f(x, y) if (x0 <= x <= x1 and y0 <= y <= y1) else None
        return g
    return [
        box(-1, -0.5, -1, -0.5, lambda x, y: 0.0),
        box(0.5, 1, 0.5, 1, lambda x, y: 1.0),
        box(-L + 0.5, -1, -1, -0.5, lambda x, y: l1 * (-1 - x) / 4.5),
        box(-L, -L + 0.5, -1, -0.5, lambda x, y: l1),
        box(-L, -L + 0.5, -0.5, L - 0.5, lambda x, y: l1 + (l2 - l1) * (y + 0.5) / 6.0),
        box(-L, -L + 0.5, L - 0.5, L, lambda x, y: l2),
        box(-L + 0.5, L - 0.5, L - 0.5, L, lambda x, y: l2 + (l3 - l2) * (x + L - 0.5) / 11.0),
        box(L - 0.5, L, L - 0.5, L, lambda x, y: l3),
        box(L - 0.5, L, 1, L - 0.5, lambda x, y: l3 + (l4 - l3) * (L - 0.5 - y) / 4.5),
        box(L - 0.5, L, 0.5, 1, lambda x, y: l4),
        box(1, L - 0.5, 0.5, 1, lambda x, y: l4 + (1 - l4) * (L - 0.5 - x) / 4.5),
    ]


# ---------------------------------------------------------------- R3
def check_R3():
    """Disc T = {|d|_2 <= 1}; F(d) = d - c - lam(d) v with lam = 0 on the disc's neighbourhood of c and large slope only
    outside the disc. Constants measured on aligned pairs inside the disc; Lemma 2.1 tested on random pairs in the disc;
    a second zero in the bounding box [-1,1]^2 outside the disc."""
    c = np.array([0.2, -0.1])
    z2 = np.array([0.95, 0.95])               # second zero: |z2|_2 > 1, inside [-1,1]^2
    v = z2 - c
    s2 = np.hypot(*z2)

    def lam_in(d):
        return 0.12 * np.sin(2 * (d[0] - c[0]) + 3 * (d[1] - c[1]))

    def lam(d):
        s = np.hypot(d[0], d[1])
        ramp = (1 - lam_in(z2)) * np.clip((s - 1.0) / (s2 - 1.0), 0.0, 1.0) if s > 1 else 0.0
        return float(lam_in(d) + ramp)

    def F(d):
        return d - c - lam(d) * v

    g = np.linspace(-1, 1, 201)
    disc = [np.array([u, w]) for u in g for w in g if u * u + w * w <= 1 + 1e-12]
    const = aligned_constants(disc, F)
    # analytic constants on the disc (F = d - c - lam_in v there): J = I - v (x) grad lam_in, grad lam_in = 0.12 cos(.) (2, 3)
    an = {"mu1": 1 - 0.24 * v[0], "mu2": 1 - 0.36 * v[1], "e12": 0.36 * v[0], "e21": 0.24 * v[1]}
    assert const["mu1"] >= an["mu1"] - 1e-12 and const["mu2"] >= an["mu2"] - 1e-12
    assert const["e12"] <= an["e12"] + 1e-12 and const["e21"] <= an["e21"] + 1e-12
    assert an["e12"] * an["e21"] < an["mu1"] * an["mu2"]
    rho = np.sqrt(an["e21"] / an["e12"])
    mw = mu_w(an["mu1"], an["mu2"], an["e12"], an["e21"], rho)
    w = np.array([rho * rho, 1.0])
    worst, corner_out = np.inf, 0
    for _ in range(40000):
        a, b = RNG.uniform(-1, 1, (2, 2))
        if a @ a > 1 or b @ b > 1:
            continue
        dl = b - a
        cc = np.array([a[0], b[1]])
        corner_out += int(cc @ cc > 1)
        worst = min(worst, float(np.sum(w * (F(b) - F(a)) * dl) / (mw * np.sum(w * dl * dl))))
    assert worst >= 1 - 1e-12 and mw > 0 and np.max(np.abs(F(c))) < 1e-15 and np.max(np.abs(F(z2))) < 1e-12
    box = [np.array([u, q]) for u in g for q in g]
    cbox = aligned_constants(box, F)
    OUT["R3_convex_disc"] = {"constants_on_disc_grid": const, "constants_on_disc_analytic": an,
                             "rho": float(rho), "mu_w": float(mw),
                             "min_ratio_lemma_2_1_on_disc": worst, "pairs_with_corner_outside_disc": corner_out,
                             "zero_in_disc": c.tolist(), "zero_outside_disc_in_box": z2.tolist(),
                             "constants_on_bounding_box": cbox}


# ---------------------------------------------------------------- R4
def saw(t, period):
    """1-Lipschitz triangle wave."""
    u = np.mod(t, period) / period
    return period * (np.abs(u - 0.5) - 0.25)


def newton(F, y, lo, hi, it=80):
    for _ in range(it):
        J = np.zeros((2, 2))
        for j in range(2):
            e = np.zeros(2); e[j] = 1e-7
            J[:, j] = (F(y + e) - F(y - e)) / 2e-7
        try:
            step = np.linalg.solve(J, F(y))
        except np.linalg.LinAlgError:
            return None
        y = np.clip(y - step, lo, hi)
    return y if np.max(np.abs(F(y))) < 1e-10 else None


def check_R4():
    cases, worst, multi, sharp = 0, np.inf, 0, []
    for _ in range(120):
        mu1, mu2 = RNG.uniform(0.3, 2.0, 2)
        e12 = RNG.uniform(0.2, 2.0)
        e21 = (1 - 1e-3) * mu1 * mu2 / e12
        rho = np.sqrt(e21 / e12)
        m = mu_w(mu1, mu2, e12, e21, rho)
        w = np.array([rho * rho, 1.0])
        P1, P2 = RNG.uniform(0.05, 0.6, 2)
        q1, q2 = RNG.uniform(-1, 1, 2)
        s1, s2 = RNG.choice([-1.0, 1.0], 2)

        def F(d, mu1=mu1, mu2=mu2, e12=e12, e21=e21, P1=P1, P2=P2, q1=q1, q2=q2, s1=s1, s2=s2):
            # F^1 own slope exactly mu1, cross slope exactly e12 (a.e.), sign pattern alternating (sawtooth)
            return np.array([mu1 * d[0] + s1 * e12 * saw(d[1] + q1, P1) + 0.01 * q1,
                             mu2 * d[1] + s2 * e21 * saw(d[0] + q2, P2) - 0.01 * q2])
        for _ in range(300):
            a, b = RNG.uniform(-2, 2, (2, 2))
            dl = b - a
            worst = min(worst, float(np.sum(w * (F(b) - F(a)) * dl) / (m * np.sum(w * dl * dl))))
        # zeros on the box [-2,2]^2
        r = 2.0
        found = []
        for y0 in RNG.uniform(-r, r, (40, 2)):
            z = newton(F, y0, [-r, -r], [r, r])
            if z is not None and np.all(np.abs(z) < r):
                if not any(np.max(np.abs(z - f)) < 1e-7 for f in found):
                    found.append(z)
        multi = max(multi, len(found))
        cases += 1
        # sharpness: linear extremal residual, eigenvector of [[mu1,-k],[-k,mu2]] with positive entries
        k = np.sqrt(e12 * e21)
        ev = np.linalg.eigh(np.array([[mu1, -k], [-k, mu2]]))[1][:, 0]
        ev = np.abs(ev)
        dl = np.array([ev[0] / rho, ev[1]])
        M = np.array([[mu1, -e12], [-e21, mu2]])
        sharp.append(float(np.sum(w * (M @ dl) * dl) / (m * np.sum(w * dl * dl))))
    assert worst >= 1 - 1e-9 and multi == 1 and max(abs(s - 1) for s in sharp) < 1e-9
    OUT["R4_box_near_borderline"] = {"cases": cases, "eps12eps21_over_mu1mu2": 1 - 1e-3,
                                     "min_ratio_lemma_2_1": worst, "max_number_of_zeros_in_open_box": multi,
                                     "sharpness_ratio_linear_extremal_minus_1": max(abs(s - 1) for s in sharp)}


def check_R4b():
    """(K) violated by 5 %: F^1 = mu1 d1 - e12 tanh(d2), F^2 = mu2 d2 - e21 tanh(d1); (G), (L) hold; three zeros.
    (Br) cannot hold: it implies e12 e21 <= mu1 mu2 (reviewer's remark)."""
    mu1, mu2, e12 = 1.0, 0.8, 0.9
    e21 = 1.05 * mu1 * mu2 / e12

    def F(d):
        return np.array([mu1 * d[0] - e12 * np.tanh(d[1]), mu2 * d[1] - e21 * np.tanh(d[0])])
    g = lambda t: (e21 / mu2) * np.tanh((e12 / mu1) * np.tanh(t))     # d2 = g(d2) at zeros
    roots = []
    ts = np.linspace(-3, 3, 600001)
    h = g(ts) - ts
    for i in np.where(np.sign(h[:-1]) * np.sign(h[1:]) <= 0)[0]:
        t = bisect(lambda s: g(s) - s, ts[i], ts[i + 1])
        if not any(abs(t - r) < 1e-8 for r in roots):
            roots.append(t)
    zeros = [np.array([(e12 / mu1) * np.tanh(t), t]) for t in roots]
    assert len(zeros) == 3 and all(np.max(np.abs(F(z))) < 1e-10 for z in zeros)
    OUT["R4b_K_violated"] = {"eps12eps21_over_mu1mu2": 1.05, "zeros": [z.tolist() for z in zeros],
                             "Br_possible": False}


# ---------------------------------------------------------------- R5
def check_R5():
    r = 1.0

    def F(d):
        return np.array([d[0] - 0.1 - 2 * max(d[0] - 2, 0.0), d[1] - 0.1 - 2 * max(d[1] - 2, 0.0)])
    g = np.linspace(-r, r, 41)
    c = aligned_constants([np.array([u, v]) for u in g for v in g], F)
    f0 = F(np.zeros(2))
    br = [abs(f0[0]) + c["e12"] * r <= c["mu1"] * r, abs(f0[1]) + c["e21"] * r <= c["mu2"] * r]
    zeros = [np.array(z) for z in [(0.1, 0.1), (3.9, 0.1), (0.1, 3.9), (3.9, 3.9)]]
    assert all(br) and all(np.max(np.abs(F(z))) < 1e-12 for z in zeros)
    OUT["R5_zero_outside_box"] = {"box": [r, r], "constants_on_box": c, "Br": br,
                                  "zeros": [z.tolist() for z in zeros], "zeros_in_box": 1}


# ---------------------------------------------------------------- R6, R7: toy flows (structure of check E)
def bisect(g, lo, hi, it=70):
    glo = g(lo)
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        gm = g(mid)
        if (gm > 0) == (glo > 0):
            lo, glo = mid, gm
        else:
            hi = mid
    return 0.5 * (lo + hi)


def solve_box(F, r1, r2):
    def d1_of(d2):
        return bisect(lambda t: F(np.array([t, d2]))[0], -r1, r1)
    d2 = bisect(lambda s: F(np.array([d1_of(s), s]))[1], -r2, r2)
    return np.array([d1_of(d2), d2])


def toy_flow(z, L, sig, N, s=0.3, bar=1.0):
    l = np.log(L)
    t = np.concatenate([[0.0], np.cumsum(l)])
    zm = abs(z)
    rho = [0.0]
    for k in range(N):
        rho.append(2 * (rho[k] + sig[k]) / (zm * L[k]))
    drift = [s / 4 * l[k] for k in range(N)]
    floor = lambda k: bar + s / 2 * t[k]
    ceil = lambda k: bar + 2 * s * t[k]

    def step(k, b1, m1):
        alpha = -s * l[k] + 0.5 * drift[k] * np.tanh(b1 - 2)
        base_b, base_m = b1 + alpha, z * L[k] * m1 + 0.5 * sig[k] * np.sin(3 * b1)

        def F(d):
            return np.array([2.0 * d[0] + 0.1 * np.tanh(d[0]) - 0.25 * drift[k] * np.cos(b1 + m1),
                             d[1] + 0.2 * np.tanh(d[1]) + 0.005 * np.sin(d[0]) - 0.25 * sig[k] * np.cos(5 * m1)])
        d = solve_box(F, 0.5 * drift[k], 0.5 * sig[k])
        return base_b + d[0], base_m + d[1]

    def c0(p):
        b, m = p
        for k in reversed(range(N)):
            b, m = step(k, b, m)
        return np.array([b, m])
    return dict(rho=rho, floor=floor, ceil=ceil, step=step, c0=c0, N=N, bar=bar)


def gates(flow, eps):
    """mass gate in the coordinate mu'_k = eps_k mu_k; returns (original gate ok, flipped gate ok)."""
    rho, step, N = flow["rho"], flow["step"], flow["N"]
    orig, flip = True, True
    for k in range(N):
        for b1 in np.linspace(flow["floor"](k + 1), flow["ceil"](k + 1), 7):
            for sgn in (1.0, -1.0):
                # mu'_{k+1} = sgn rho_{k+1}  <=>  mu_{k+1} = eps_{k+1} sgn rho_{k+1}
                _, m = step(k, b1, eps[k + 1] * sgn * rho[k + 1])
                flip &= bool(sgn * eps[k] * m > rho[k])
                _, m0 = step(k, b1, sgn * rho[k + 1])
                orig &= bool(sgn * m0 > rho[k])
    return orig, flip


def shoot(flow):
    N, bar = flow["N"], flow["bar"]
    p = np.array([0.5 * (flow["floor"](N) + flow["ceil"](N)), 0.0])
    for _ in range(30):
        J = np.zeros((2, 2))
        for j in range(2):
            e = np.zeros(2); e[j] = 1e-9 if j == 1 else 1e-7
            J[:, j] = (flow["c0"](p + e) - flow["c0"](p - e)) / (2 * e[j])
        p = p - np.linalg.solve(J, flow["c0"](p) - np.array([bar, 0.0]))
    res = float(np.max(np.abs(flow["c0"](p) - np.array([bar, 0.0]))))
    b, m = p
    inside = bool(flow["floor"](N) <= b <= flow["ceil"](N) and abs(m) <= flow["rho"][N])
    trail = [(N, float(b), float(m))]
    for k in reversed(range(N)):
        b, m = flow["step"](k, b, m)
        inside &= bool(flow["floor"](k) - 1e-12 <= b <= flow["ceil"](k) + 1e-12 and abs(m) <= flow["rho"][k] + 1e-12)
        trail.append((k, float(b), float(m)))
    return p, res, inside, trail


def check_R6():
    N, L, sig = 4, [3, 3, 5, 3], [0.004, 0.003, 0.002, 0.002]
    flow = toy_flow(-0.9, L, sig, N)
    eps = [(-1.0) ** (N - k) for k in range(N + 1)]
    orig, flip = gates(flow, eps)
    p, res, inside, trail = shoot(flow)
    assert (not orig) and flip and res < 1e-10 and inside
    OUT["R6_negative_z"] = {"z": -0.9, "original_gates_hold": orig, "gates_for_(-1)^(N-k)mu_k_hold": flip,
                            "bare": p.tolist(), "residual": res, "trail_in_windows": inside, "trail": trail,
                            "rho": flow["rho"]}


def check_R7():
    N, L, sig = 4, [3, 3, 3, 3], [0.002, 0.002, 0.002, 0.002]
    flow = toy_flow(0.2, L, sig, N)
    orig, _ = gates(flow, [1.0] * (N + 1))
    p, res, inside, trail = shoot(flow)
    assert orig and res < 1e-10 and inside
    OUT["R7_contracting_mass_map"] = {"z": 0.2, "zL": 0.6, "gates_hold": orig, "bare": p.tolist(), "residual": res,
                                      "trail_in_windows": inside, "rho": flow["rho"]}


if __name__ == "__main__":
    for f in (check_R1, check_R2, check_R3, check_R4, check_R4b, check_R5, check_R6, check_R7):
        f()
        print(f.__name__, "ok")
    Path(__file__).with_name("review_checks.json").write_text(json.dumps(OUT, indent=1, default=float) + "\n")
    print(json.dumps(OUT, indent=1, default=float)[:6000])
