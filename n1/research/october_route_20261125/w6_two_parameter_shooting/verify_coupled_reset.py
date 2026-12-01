"""Finite replay for W6 README: coupled reset on parameter sets and its use in two-parameter shooting.

Checks (numpy, fixed seeds). They test the stated algebra on constructed examples; they prove nothing
about the Wilson-Majorana measure.
  A  Lemma 2.1: weighted strong monotonicity with the explicit mu_w for random nonlinear residuals that
     satisfy (G) and (L) by construction; mu_w equals the smallest eigenvalue of [[mu1,-k],[-k,mu2]].
  B  Theorem 2.2: unique zero on a box for every x in a disconnected compact set X in R^2; posterior
     bound; continuity modulus of Lemma 1.4; multi-start uniqueness.
  C  Proposition 2.3: at eps12*eps21 = mu1*mu2 the linear residual has a line of zeros (exact rationals).
  D  Theorem 1.6 with n = 3 on a weighted ball: zero exists, is unique and obeys the bound.
  E  Proposition 4.1 on a toy flow: resets solved level by level, gates (H1), (H2) hold on the faces,
     and the two-parameter target (bar, 0) is hit with the trail inside all windows.
"""

from fractions import Fraction
from pathlib import Path
import json
import time

import numpy as np

RNG = np.random.default_rng(20261126)
OUT = {}


def mu_w(mu1, mu2, e12, e21, rho):
    k = 0.5 * (rho * e12 + e21 / rho)
    return 0.5 * (mu1 + mu2) - np.sqrt((0.5 * (mu1 - mu2)) ** 2 + k * k), k


def best_rho(e12, e21):
    if e12 > 0 and e21 > 0:
        return np.sqrt(e21 / e12)
    return 1e-3 if e21 == 0 else 1e3


def make_residual(mu1, mu2, e12, e21, eta1, eta2, phase):
    """F^1 = mu1 d1 + eta1 tanh(d1) + e12 sin(d2 + p1) + c1(x),  F^2 = mu2 d2 + eta2 tanh(d2) + e21 sin(d1 + p2) + c2(x)."""
    p1, p2 = phase

    def F(x, d):
        c1 = 0.3 * np.sin(x[0]) + 0.2 * x[1]
        c2 = -0.25 * np.cos(x[1]) + 0.1 * x[0] * x[1]
        return np.array([mu1 * d[0] + eta1 * np.tanh(d[0]) + e12 * np.sin(d[1] + p1) + c1,
                         mu2 * d[1] + eta2 * np.tanh(d[1]) + e21 * np.sin(d[0] + p2) + c2])
    return F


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


def solve_box(F, x, r1, r2):
    """Nested bisection: d1(d2) from F^1 = 0 (increasing in d1), then F^2(d1(d2), d2) = 0 (increasing in d2 under (K))."""
    def d1_of(d2):
        return bisect(lambda t: F(x, np.array([t, d2]))[0], -r1, r1)
    d2 = bisect(lambda s: F(x, np.array([d1_of(s), s]))[1], -r2, r2)
    return np.array([d1_of(d2), d2])


def check_A():
    worst, cases = np.inf, 0
    eig_err = 0.0
    for _ in range(400):
        mu1, mu2 = RNG.uniform(0.2, 2.0, 2)
        e12, e21 = RNG.uniform(0, 1.5, 2)
        if RNG.random() < 0.15:
            e12 = 0.0
        if e12 * e21 >= 0.98 * mu1 * mu2:
            continue
        F = make_residual(mu1, mu2, e12, e21, *RNG.uniform(0, 1, 2), RNG.uniform(0, 6, 2))
        rho = best_rho(e12, e21)
        m, k = mu_w(mu1, mu2, e12, e21, rho)
        eig = np.linalg.eigvalsh(np.array([[mu1, -k], [-k, mu2]]))[0]
        eig_err = max(eig_err, abs(eig - m))
        assert m > 0
        w = np.array([rho * rho, 1.0])
        x = RNG.uniform(-1, 1, 2)
        for _ in range(200):
            a, b = RNG.uniform(-3, 3, (2, 2))
            dl = b - a
            lhs = np.sum(w * (F(x, b) - F(x, a)) * dl)
            worst = min(worst, lhs / (m * np.sum(w * dl * dl)))
            cases += 1
    assert worst >= 1 - 1e-12 and eig_err < 1e-12
    OUT["A_weighted_monotonicity"] = {"pairs": cases, "min_ratio_to_mu_w": float(worst), "eigen_formula_error": float(eig_err)}


def in_X(x):
    return np.hypot(x[0] + 1.2, x[1]) <= 0.7 or np.hypot(x[0] - 1.0, x[1] - 0.3) <= 0.5


def check_B():
    mu1, mu2, e12, e21 = 1.0, 0.6, 0.5, 0.7
    F = make_residual(mu1, mu2, e12, e21, 0.4, 0.2, (0.3, 1.1))
    rho = best_rho(e12, e21)
    m, _ = mu_w(mu1, mu2, e12, e21, rho)
    w = np.array([rho * rho, 1.0])
    grid = [np.array([u, v]) for u in np.linspace(-2, 1.6, 73) for v in np.linspace(-0.8, 0.9, 35)]
    X = [x for x in grid if in_X(x)]
    sup1 = max(abs(F(x, np.zeros(2))[0]) for x in X)
    sup2 = max(abs(F(x, np.zeros(2))[1]) for x in X)
    r2 = (sup2 + e21 * (sup1 + 0.1) / mu1 + 0.2) / (mu2 - e12 * e21 / mu1)
    r1 = (sup1 + e12 * r2 + 0.1) / mu1
    for x in X:
        f0 = F(x, np.zeros(2))
        assert abs(f0[0]) + e12 * r2 <= mu1 * r1 + 1e-12 and abs(f0[1]) + e21 * r1 <= mu2 * r2 + 1e-12   # (Br)
    sols = {}
    worst_post, worst_mod, max_res, spread = 0.0, 0.0, 0.0, 0.0
    for x in X:
        d = solve_box(F, x, r1, r2)
        max_res = max(max_res, float(np.max(np.abs(F(x, d)))))
        assert abs(d[0]) <= r1 and abs(d[1]) <= r2
        sols[tuple(np.round(x, 9))] = (x, d)
        for _ in range(6):
            a = np.array([RNG.uniform(-r1, r1), RNG.uniform(-r2, r2)])
            lhs = np.sqrt(np.sum(w * (d - a) ** 2))
            rhs = np.sqrt(np.sum(w * F(x, a) ** 2)) / m
            worst_post = max(worst_post, lhs / rhs if rhs > 0 else 0.0)
        # multi-start damped Newton from random corners must return the same zero
        for _ in range(3):
            y = np.array([RNG.uniform(-r1, r1), RNG.uniform(-r2, r2)])
            for _ in range(60):
                J = np.zeros((2, 2))
                for j in range(2):
                    e = np.zeros(2); e[j] = 1e-7
                    J[:, j] = (F(x, y + e) - F(x, y - e)) / 2e-7
                y = np.clip(y - np.linalg.solve(J, F(x, y)), [-r1, -r2], [r1, r2])
            spread = max(spread, float(np.max(np.abs(y - d))))
    pts = list(sols.values())
    for i in range(len(pts)):
        for j in range(i + 1, min(i + 40, len(pts))):
            (x, dx), (y, dy) = pts[i], pts[j]
            lhs = np.sqrt(np.sum(w * (dy - dx) ** 2))
            rhs = np.sqrt(np.sum(w * (F(y, dx) - F(x, dx)) ** 2)) / m
            worst_mod = max(worst_mod, lhs / rhs if rhs > 1e-14 else 0.0)
    assert max_res < 1e-10 and worst_post <= 1 + 1e-9 and worst_mod <= 1 + 1e-6 and spread < 1e-8
    OUT["B_two_unknown_reset"] = {"parameter_points": len(X), "components_of_X": 2, "box": [r1, r2], "mu_w": float(m),
                                  "max_residual": max_res, "max_posterior_ratio": worst_post,
                                  "max_modulus_ratio": worst_mod, "multistart_spread": spread}


def check_C():
    cases = 0
    for mu1, mu2, e12 in [(Fraction(1), Fraction(2), Fraction(1)), (Fraction(3, 7), Fraction(5, 2), Fraction(9, 4)),
                          (Fraction(2), Fraction(2), Fraction(2))]:
        e21 = mu1 * mu2 / e12
        det = mu1 * mu2 - e12 * e21
        assert det == 0
        v = (e12, mu1)                      # kernel vector of [[mu1, -e12], [-e21, mu2]]
        assert mu1 * v[0] - e12 * v[1] == 0 and -e21 * v[0] + mu2 * v[1] == 0
        cases += 1
    OUT["C_sharpness"] = {"exact_cases": cases, "det": 0}


def check_D():
    n = 3
    w = np.array([1.0, 2.5, 0.4])
    Wh = np.diag(np.sqrt(w))
    A = RNG.normal(size=(n, n))
    S = 0.5 * (A + A.T)
    A = A - S + np.eye(n) * 1.2            # skew part plus 1.2 * identity in the w-geometry below
    Winv = np.diag(1 / np.sqrt(w))
    M = Winv @ A @ Wh                      # <M u, u>_w = <A y, y> with y = Wh u, so gain mu = 1.2
    mu = 1.2

    def F(x, d):
        return M @ d + 0.3 * np.tanh(d) / w + np.array([np.sin(x), 0.2 * x, -0.1]) * 0.5

    # monotone add-on: <tanh(b)-tanh(a), b-a>_w / w = sum (tanh b - tanh a)(b - a) >= 0
    worst = np.inf
    for _ in range(3000):
        a, b = RNG.normal(size=(2, n)) * 2
        dl = b - a
        worst = min(worst, np.sum(w * (F(0.3, b) - F(0.3, a)) * dl) / (mu * np.sum(w * dl * dl)))
    assert worst >= 1 - 1e-12
    r = 1.0
    worst_bound, max_res = 0.0, 0.0
    for x in np.linspace(-1, 1, 41):
        f0 = F(x, np.zeros(n))
        assert np.sqrt(np.sum(w * f0 * f0)) <= mu * r
        d = np.zeros(n)
        lip = np.linalg.norm(A, 2) + 0.3 / w.min()      # Lipschitz constant of F(x, .) in the w-metric
        tau = mu / lip ** 2                              # then |d - tau F|_w is a contraction with factor sqrt(1 - mu^2/lip^2)
        for _ in range(20000):
            d = d - tau * F(x, d)
        max_res = max(max_res, float(np.max(np.abs(F(x, d)))))
        nd = np.sqrt(np.sum(w * d * d))
        assert nd <= r + 1e-12
        worst_bound = max(worst_bound, nd / (np.sqrt(np.sum(w * f0 * f0)) / mu))
    assert max_res < 1e-10 and worst_bound <= 1 + 1e-9
    OUT["D_n3_ball"] = {"min_monotonicity_ratio": float(worst), "max_residual": max_res, "max_bound_ratio": worst_bound}


def check_E():
    N, s, bar, z = 4, 0.3, 1.0, 0.9
    L = [3, 3, 5, 3]
    l = np.log(L)
    t = np.concatenate([[0.0], np.cumsum(l)])
    sig = [0.004, 0.003, 0.002, 0.002]
    rho = [0.0]
    for k in range(N):
        rho.append(2 * (rho[k] + sig[k]) / (z * L[k]))
    drift = [s / 4 * l[k] for k in range(N)]
    floor = lambda k: bar + s / 2 * t[k]
    ceil = lambda k: bar + 2 * s * t[k]

    def step(k, b1, m1):
        """Level k+1 -> k: residuals with predictor alpha = -s l_k + small and mass map z L m1 + small, solved by Theorem 2.2."""
        alpha = -s * l[k] + 0.5 * drift[k] * np.tanh(b1 - 2)
        base_b, base_m = b1 + alpha, z * L[k] * m1 + 0.5 * sig[k] * np.sin(3 * b1)

        def F(x, d):
            return np.array([2.0 * d[0] + 0.1 * np.tanh(d[0]) - 0.25 * drift[k] * np.cos(b1 + m1),
                             d[1] + 0.2 * np.tanh(d[1]) + 0.005 * np.sin(d[0]) - 0.25 * sig[k] * np.cos(5 * m1)])
        rb, rm = 0.5 * drift[k], 0.5 * sig[k]
        d = solve_box(F, None, rb, rm)
        return base_b + d[0], base_m + d[1]

    def c0(p):
        b, m = p
        for k in reversed(range(N)):
            b, m = step(k, b, m)
        return np.array([b, m])

    # gates (H1), (H2) on the faces of every window
    for k in range(N):
        for m1 in np.linspace(-rho[k + 1], rho[k + 1], 9):
            b, _ = step(k, floor(k + 1), m1)
            assert b < floor(k)
            b, _ = step(k, ceil(k + 1), m1)
            assert b > ceil(k)
        for b1 in np.linspace(floor(k + 1), ceil(k + 1), 9):
            _, m = step(k, b1, rho[k + 1])
            assert m > rho[k]
            _, m = step(k, b1, -rho[k + 1])
            assert m < -rho[k]
    # find p in W_N with c0(p) = (bar, 0) by damped Newton started at the window centre
    p = np.array([0.5 * (floor(N) + ceil(N)), 0.0])
    for _ in range(25):
        J = np.zeros((2, 2))
        for j in range(2):
            e = np.zeros(2); e[j] = 1e-9 if j == 1 else 1e-7
            J[:, j] = (c0(p + e) - c0(p - e)) / (2 * e[j])
        p = p - np.linalg.solve(J, c0(p) - np.array([bar, 0.0]))
    res = c0(p) - np.array([bar, 0.0])
    assert np.max(np.abs(res)) < 1e-10
    b, m = p
    assert floor(N) <= b <= ceil(N) and abs(m) <= rho[N]
    trail = [(N, float(b), float(m))]
    for k in reversed(range(N)):
        b, m = step(k, b, m)
        assert floor(k) - 1e-12 <= b <= ceil(k) + 1e-12 and abs(m) <= rho[k] + 1e-12
        trail.append((k, float(b), float(m)))
    OUT["E_assembly"] = {"levels": N, "windows_rho": [float(r) for r in rho], "bare_parameters": [float(p[0]), float(p[1])],
                         "residual": float(np.max(np.abs(res))), "trail": trail}


if __name__ == "__main__":
    start = time.time()
    for f in (check_A, check_B, check_C, check_D, check_E):
        f()
        print(f.__name__, "ok")
    OUT["runtime_seconds"] = round(time.time() - start, 2)
    Path(__file__).with_name("coupled_reset_verification.json").write_text(json.dumps(OUT, indent=1) + "\n")
    print(json.dumps({k: v for k, v in OUT.items() if k != "E_assembly"}, indent=1))
    print("E bare parameters", OUT["E_assembly"]["bare_parameters"])
