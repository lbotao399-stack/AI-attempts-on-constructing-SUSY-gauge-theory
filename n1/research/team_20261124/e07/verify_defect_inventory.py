"""Finite replay for the E07 defect inventory (README.md in this directory).

Part 1 (c-number, linear terms). On smooth SU(2) backgrounds U_{x,mu} = exp(a A_mu(x + a mu/2)) and a smooth
adjoint spinor lambda_cell = a^{3/2} lambda_phys, evaluate at one site every term of the finite identity
(10) of current_and_ward.md:
    sum_mu d^c_mu S_mu = -gamma^nu E_nu lambda + gamma(F) D_W lambda - m gamma(F) lambda - gamma(F) W lambda + R,
check that it holds to round-off at every spacing, and fit the power of a of each term divided by a^{9/2}.
Part 2 (Grassmann, cubic term). At U = 1 evaluate the point-split cubic term of (19) exactly in a Grassmann
algebra: it vanishes for a site-independent field and is nonzero at first order in a one-direction gradient.
These are classical (tree-level, smooth-field) statements; they say nothing about the interacting measure.
"""

from itertools import product
from pathlib import Path
import json
import time

import numpy as np

S1 = np.array([[0, 1], [1, 0]], complex)
S2 = np.array([[0, -1j], [1j, 0]])
S3 = np.array([[1, 0], [0, -1]], complex)
PAULI = [S1, S2, S3]
Z2 = np.zeros((2, 2), complex)
I2 = np.eye(2, dtype=complex)
G = [np.diag([1, 1, -1, -1]).astype(complex)] + [np.block([[Z2, 1j * s], [-1j * s, Z2]]) for s in PAULI]
EPS = 1j * S2                                     # [[0,1],[-1,0]]
C = np.block([[Z2, EPS], [EPS, Z2]])
T = [-0.5j * s for s in PAULI]                    # anti-Hermitian generators, tr(T_a T_b) = -delta/2
I4 = np.eye(4, dtype=complex)


def gamma2(r, s):
    return 0.5 * (G[r] @ G[s] - G[s] @ G[r])


def gamma3(r, s, m):
    out = np.zeros((4, 4), complex)
    for perm, sign in (((r, s, m), 1), ((s, m, r), 1), ((m, r, s), 1), ((s, r, m), -1), ((r, m, s), -1), ((m, s, r), -1)):
        out += sign * G[perm[0]] @ G[perm[1]] @ G[perm[2]]
    return out / 6


def expm2(X):
    """exp of an su(2) matrix X = sum c_a T_a (closed form)."""
    c = np.array([(-2 * np.trace(Ta @ X)).real for Ta in T])
    th = np.linalg.norm(c) / 2
    if th < 1e-300:
        return I2.copy()
    n = c / np.linalg.norm(c)
    return np.cos(th) * I2 - 1j * np.sin(th) * sum(n[i] * PAULI[i] for i in range(3))


def comp(X):
    return np.array([-2 * np.trace(Ta @ X) for Ta in T])        # X = sum_a X^a T_a


def Ad(U):
    Ui = U.conj().T
    return np.array([[(-2 * np.trace(T[a] @ U @ T[b] @ Ui)).real for b in range(3)] for a in range(3)])


class Background:
    """Smooth physical fields: A_mu(x) in su(2), lambda(x) adjoint spinor (3 colours x 4 spins)."""

    def __init__(self, seed):
        r = np.random.default_rng(seed)
        self.kA = r.normal(size=(4, 3, 4)) * 0.7
        self.cA = r.normal(size=(4, 3)) * 0.8
        self.pA = r.uniform(0, 2 * np.pi, (4, 3))
        self.kL = r.normal(size=(3, 4, 4)) * 0.7
        self.cL = r.normal(size=(3, 4)) + 1j * r.normal(size=(3, 4))
        self.pL = r.uniform(0, 2 * np.pi, (3, 4))

    def A(self, mu, x):
        return sum(self.cA[mu, a] * np.sin(self.kA[mu, a] @ x + self.pA[mu, a]) * T[a] for a in range(3))

    def lam(self, x):
        return self.cL * np.cos(np.einsum('asd,d->as', self.kL, x) + self.pL)   # shape (colour, spin)


class Lattice:
    def __init__(self, bg, a, m):
        self.bg, self.a, self.m = bg, a, m
        self.cache = {}

    def e(self, mu):
        v = np.zeros(4); v[mu] = 1
        return v

    def U(self, n, mu):
        key = (tuple(n), mu)
        if key not in self.cache:
            x = self.a * (np.asarray(n, float) + 0.5 * self.e(mu))
            self.cache[key] = expm2(self.a * self.bg.A(mu, x))
        return self.cache[key]

    def Uinv(self, n, mu):
        return self.U(n, mu).conj().T

    def lam(self, n):
        return self.a ** 1.5 * self.bg.lam(self.a * np.asarray(n, float))

    def step(self, n, mu, s):
        n = list(n); n[mu] += s
        return tuple(n)

    def path(self, n, steps):
        P = I2.copy()
        for mu, s in steps:
            if s > 0:
                P = P @ self.U(n, mu); n = self.step(n, mu, 1)
            else:
                n = self.step(n, mu, -1); P = P @ self.Uinv(n, mu)
        return P

    def F(self, n, mu, nu):
        if mu == nu:
            return Z2.copy()
        loops = [[(mu, 1), (nu, 1), (mu, -1), (nu, -1)], [(nu, 1), (mu, -1), (nu, -1), (mu, 1)],
                 [(mu, -1), (nu, -1), (mu, 1), (nu, 1)], [(nu, -1), (mu, 1), (nu, 1), (mu, -1)]]
        out = Z2.copy()
        for L in loops:
            P = self.path(tuple(n), L)
            out += P - P.conj().T
        return out / 8

    def gF(self, n):
        """gamma(F^a) for a = 1..3: list of 4x4 matrices."""
        out = []
        for a in range(3):
            g = np.zeros((4, 4), complex)
            for r in range(4):
                for s in range(4):
                    if r != s:
                        g += gamma2(r, s) * comp(self.F(n, r, s))[a] / 2
            out.append(g)
        return out

    def apply_gF(self, gF, lam):           # sum_a gamma(F^a) lam^a  -> spinor
        return sum(gF[a] @ lam[a] for a in range(3))

    # transports of adjoint-spinor fields to n
    def Tf(self, field, n, mu):
        return Ad(self.U(n, mu)) @ field(self.step(n, mu, 1))

    def Tb(self, field, n, mu):
        m = self.step(n, mu, -1)
        return Ad(self.U(m, mu)).T @ field(m)

    def S(self, n, mu):
        gF = self.gF(n); lam = self.lam(n)
        return sum(gF[a] @ G[mu] @ lam[a] for a in range(3))

    def plaq_sum_link(self, n, nu, Unew):
        """sum over plaquettes containing link (n, nu) of tr U_p with that link replaced by Unew."""
        saved = self.cache[(tuple(n), nu)]
        self.cache[(tuple(n), nu)] = Unew
        tot = 0.0
        for mu in range(4):
            if mu == nu:
                continue
            for s in (1, -1):
                base = tuple(n) if s > 0 else self.step(n, mu, -1)
                Up = self.path(base, [(mu, 1), (nu, 1), (mu, -1), (nu, -1)]) if True else None
                # plaquette in the (mu, nu) plane at base contains link (n, nu) when base = n or n - mu
                tot += np.trace(Up).real
        self.cache[(tuple(n), nu)] = saved
        return tot

    def XS(self, n, nu, a, h=1e-4):
        """X_{(n,nu),a} S_W by central difference of U -> exp(t T_a) U."""
        self.U(n, nu)
        Ue = self.U(n, nu)
        plus = self.plaq_sum_link(n, nu, expm2(h * T[a]) @ Ue)
        minus = self.plaq_sum_link(n, nu, expm2(-h * T[a]) @ Ue)
        return -2 * (plus - minus) / (2 * h)

    def E(self, n, nu):
        m = self.step(n, nu, -1)
        f = np.array([self.XS(n, nu, a) for a in range(3)])
        b = np.array([self.XS(m, nu, a) for a in range(3)])
        return -0.5 * (f + Ad(self.U(m, nu)).T @ b)

    def terms(self, n=(0, 0, 0, 0)):
        lam = self.lam
        lam0 = lam(n)
        gF = self.gF(n)
        # left side: sum_mu central difference of S_mu (gauge-invariant spinor, ordinary difference)
        lhs = sum(0.5 * (self.S(self.step(n, mu, 1), mu) - self.S(self.step(n, mu, -1), mu)) for mu in range(4))
        # force term
        force = -sum(G[nu] @ sum(self.E(n, nu)[a] * lam0[a] for a in range(3)) for nu in range(4))
        # D_W lambda, K, W
        Klam = sum(0.5 * (np.einsum('st,at->as', G[mu], self.Tf(lam, n, mu)) - np.einsum('st,at->as', G[mu], self.Tb(lam, n, mu)))
                   for mu in range(4))
        Wlam = sum(lam0 - 0.5 * (self.Tf(lam, n, mu) + self.Tb(lam, n, mu)) for mu in range(4))
        DWlam = Klam + Wlam + self.m * lam0
        eom = self.apply_gF(gF, DWlam)
        mass = -self.m * self.apply_gF(gF, lam0)
        wil = -self.apply_gF(gF, Wlam)
        # R_product
        Rp = np.zeros(4, complex)
        for mu in range(4):
            Fp = [comp(self.U(n, mu) @ self.F(self.step(n, mu, 1), r, s) @ self.Uinv(n, mu)) for r in range(4) for s in range(4)]
            m_ = self.step(n, mu, -1)
            Fm = [comp(self.Uinv(m_, mu) @ self.F(m_, r, s) @ self.U(m_, mu)) for r in range(4) for s in range(4)]
            F0 = [comp(self.F(n, r, s)) for r in range(4) for s in range(4)]

            def gam(Fl):
                return [sum(gamma2(r, s) * Fl[4 * r + s][a] / 2 for r in range(4) for s in range(4) if r != s) for a in range(3)]
            gdp = gam([Fp[i] - F0[i] for i in range(16)])
            gdm = gam([Fm[i] - F0[i] for i in range(16)])
            dlp = self.Tf(lam, n, mu) - lam0
            dlm = self.Tb(lam, n, mu) - lam0
            Rp += 0.5 * sum(gdp[a] @ G[mu] @ dlp[a] - gdm[a] @ G[mu] @ dlm[a] for a in range(3))
        # covariant central derivative of F_{rs}: (T_mu F - T_mu^dag F)/2
        def nablaF(mu, r, s):
            m_ = self.step(n, mu, -1)
            return 0.5 * (comp(self.U(n, mu) @ self.F(self.step(n, mu, 1), r, s) @ self.Uinv(n, mu))
                          - comp(self.Uinv(m_, mu) @ self.F(m_, r, s) @ self.U(m_, mu)))
        nF = {(mu, r, s): nablaF(mu, r, s) for mu in range(4) for r in range(4) for s in range(4) if r != s}
        Rb = 0.5 * sum(gamma3(r, s, mu) @ sum(nF[(mu, r, s)][a] * lam0[a] for a in range(3))
                       for mu in range(4) for r in range(4) for s in range(4) if r != s)
        Rf = np.zeros(4, complex)
        for nu in range(4):
            div = sum(nF[(mu, mu, nu)] for mu in range(4) if mu != nu)
            Ev = self.E(n, nu)
            Rf += -G[nu] @ sum((div[a] - Ev[a]) * lam0[a] for a in range(3))
        R = Rp + Rb + Rf
        rhs = force + eom + mass + wil + R
        return {"lhs_divergence": lhs, "force": force, "eom": eom, "mass": mass, "wilson": wil,
                "R_product": Rp, "R_bianchi": Rb, "R_force": Rf, "identity_residual": lhs - rhs}


def part1():
    out = {}
    spacings = [0.2, 0.1, 0.05, 0.025]
    for seed in (1, 2):
        bg = Background(seed)
        for label, mfun in (("m_fixed_dimensionless", lambda a: 0.01), ("m_phys_fixed", lambda a: 0.5 * a)):
            rows = {}
            for a in spacings:
                L = Lattice(bg, a, mfun(a))
                t = L.terms()
                rows[a] = {k: float(np.linalg.norm(v)) / a ** 4.5 for k, v in t.items()}
                rel = np.linalg.norm(t["identity_residual"]) / max(np.linalg.norm(t["lhs_divergence"]), 1e-300)
                assert rel < 1e-7, rel
            slopes = {}
            for k in rows[spacings[0]]:
                if k == "identity_residual":
                    continue
                y = np.log([rows[a][k] for a in spacings[1:]]); x = np.log(spacings[1:])
                slopes[k] = float(np.polyfit(x, y, 1)[0])
            out[f"seed{seed}_{label}"] = {"normalized_norms": {str(a): rows[a] for a in spacings}, "fitted_power_of_a": slopes}
    # expected classical orders (power of a after division by a^{9/2})
    expect = {"lhs_divergence": 0, "force": 0, "wilson": 1, "R_product": 2, "R_bianchi": 2, "R_force": 2}
    for key, res in out.items():
        for k, p in expect.items():
            assert abs(res["fitted_power_of_a"][k] - p) < 0.15, (key, k, res["fitted_power_of_a"][k])
        if "phys" in key:                  # with m fixed in lattice units gamma(F) D_W lambda contains the a^{-1} mass part
            assert abs(res["fitted_power_of_a"]["eom"]) < 0.15, (key, res["fitted_power_of_a"]["eom"])
        pm = res["fitted_power_of_a"]["mass"]
        assert abs(pm - (-1 if "dimensionless" in key else 0)) < 0.15, (key, pm)
    return out


# ---------------- Part 2: Grassmann cubic ----------------

class Grass:
    def __init__(self, terms=None):
        self.t = terms or {}

    @staticmethod
    def gen(i):
        return Grass({1 << i: 1.0 + 0j})

    def __add__(self, o):
        t = dict(self.t)
        for k, v in o.t.items():
            t[k] = t.get(k, 0) + v
        return Grass(t)

    def scale(self, c):
        return Grass({k: c * v for k, v in self.t.items()}) if c != 0 else Grass()

    def __mul__(self, o):
        t = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                if k1 & k2:
                    continue
                # sign: number of pairs (i in k1, j in k2) with i > j
                s = 0
                x = k2
                while x:
                    j = (x & -x).bit_length() - 1
                    s += bin(k1 >> (j + 1)).count("1")
                    x &= x - 1
                k = k1 | k2
                t[k] = t.get(k, 0) + (-v1 * v2 if s & 1 else v1 * v2)
        return Grass(t)

    def norm(self):
        return max((abs(v) for v in self.t.values()), default=0.0)


def adT(a):
    return np.array([[(-2 * np.trace(T[c] @ (T[a] @ T[b] - T[b] @ T[a]))).real for b in range(3)] for c in range(3)])


def cubic_at_identity(field):
    """(g^2/4) sum_{mu,a} gamma_mu lambda_x^a [lambda^T C (X_{(x,mu),a} D_W + X_{(x-mu,mu),a} D_W) lambda] at U = 1,
    g = 1, x = origin; field(site) returns a 3x4 array of Grass elements (colour, spin)."""
    x = (0, 0, 0, 0)
    out = [Grass() for _ in range(4)]

    def shift(n, mu, s):
        n = list(n); n[mu] += s
        return tuple(n)

    def bil(lrow, M, lcol):        # lrow^T (C (x) 1) M lcol with M = spin (x) colour block
        res = Grass()
        for (al, b) in product(range(4), range(3)):
            for (be, c) in product(range(4), range(3)):
                coef = M[0][al, be] * M[1][b, c]
                if abs(coef) < 1e-15:
                    continue
                res = res + (lrow[b][al] * lcol[c][be]).scale(coef)
        return res

    for mu in range(4):
        CPm = C @ (I4 - G[mu]); CPp = C @ (I4 + G[mu])
        for a in range(3):
            ad = adT(a)
            # link (x, mu): rows x, cols x+mu: -1/2 (1-g_mu) ad ; rows x+mu, cols x: +1/2 (1+g_mu) ad
            lx, lp, lm = field(x), field(shift(x, mu, 1)), field(shift(x, mu, -1))
            b1 = bil(lx, (-0.5 * CPm, ad), lp) + bil(lp, (0.5 * CPp, ad), lx)
            # link (x-mu, mu): rows x-mu, cols x ; rows x, cols x-mu ; transport Ad(U^{-1}) = 1 at U = 1
            b2 = bil(lm, (-0.5 * CPm, ad), lx) + bil(lx, (0.5 * CPp, ad), lm)
            br = b1 + b2
            for s in range(4):
                spin = Grass()
                for t in range(4):
                    if abs(G[mu][s, t]) > 0:
                        spin = spin + lx[a][t].scale(G[mu][s, t])
                out[s] = out[s] + (spin * br).scale(0.25)
    return out


def fierz(lam):
    """E01 (5)-(6): O_T, O_S, O_E, O_B with eps_abc (lam^a C Gamma lam^b) Gamma lam^c."""
    eps = np.zeros((3, 3, 3))
    for (i, j, k), s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((1, 0, 2), -1), ((0, 2, 1), -1), ((2, 1, 0), -1)):
        eps[i, j, k] = s

    def op(gammas):
        out = [Grass() for _ in range(4)]
        for Gm in gammas:
            CG = C @ Gm
            for a_, b_, c_ in product(range(3), repeat=3):
                if eps[a_, b_, c_] == 0:
                    continue
                bil = Grass()
                for al, be in product(range(4), range(4)):
                    if abs(CG[al, be]) > 0:
                        bil = bil + (lam[a_][al] * lam[b_][be]).scale(CG[al, be])
                for s in range(4):
                    sp = Grass()
                    for u in range(4):
                        if abs(Gm[s, u]) > 0:
                            sp = sp + lam[c_][u].scale(Gm[s, u])
                    out[s] = out[s] + (bil * sp).scale(eps[a_, b_, c_])
        return out
    OT = op([G[0]])
    OS = op([G[1], G[2], G[3]])
    OE = op([G[0] @ G[i] for i in (1, 2, 3)])
    OB = op([G[i] @ G[j] for i, j in ((1, 2), (1, 3), (2, 3))])

    def comb(x, y, s):
        return max((o1 + o2.scale(s)).norm() for o1, o2 in zip(x, y))
    return {"max_OT": max(o.norm() for o in OT), "OS_plus_OT": comb(OS, OT, 1), "OE_minus_OT": comb(OE, OT, -1),
            "OB_plus_OT": comb(OB, OT, 1)}


def nonzero(g, tol=1e-12):
    return {k: v for k, v in g.t.items() if abs(v) > tol}


def part2():
    # constant field: lambda_y = lambda (12 generators)
    lam = [[Grass.gen(4 * b + al) for al in range(4)] for b in range(3)]
    fz = fierz(lam)
    assert fz["max_OT"] > 0.5 and fz["OS_plus_OT"] < 1e-12 and fz["OE_minus_OT"] < 1e-12 and fz["OB_plus_OT"] < 1e-12
    const = cubic_at_identity(lambda n: lam)
    c0 = max(o.norm() for o in const)
    # linear profile in direction 1: lambda_y = lambda + y_1 eta (24 generators)
    eta = [[Grass.gen(12 + 4 * b + al) for al in range(4)] for b in range(3)]

    def lin(n):
        return [[lam[b][al] + eta[b][al].scale(n[1]) for al in range(4)] for b in range(3)]
    first = cubic_at_identity(lin)
    nz = [nonzero(o) for o in first]
    c1 = max((abs(v) for d in nz for v in d.values()), default=0.0)
    eta_mask = sum(1 << i for i in range(12, 24))
    degrees = sorted({bin(k & eta_mask).count("1") for d in nz for k in d})
    assert c0 < 1e-12 and c1 > 1e-3 and degrees == [1]
    return {"fierz_E01_6": fz, "constant_field_max_coefficient": c0, "linear_profile_max_coefficient": c1,
            "linear_profile_nonzero_monomials_per_spin": [len(d) for d in nz],
            "linear_profile_nonzero_monomials_total": int(sum(len(d) for d in nz)), "eta_degrees": degrees}


if __name__ == "__main__":
    t0 = time.time()
    res = {"part1_linear_terms": part1()}
    print("part1 ok")
    res["part2_cubic"] = part2()
    print("part2 ok", res["part2_cubic"])
    res["runtime_seconds"] = round(time.time() - t0, 1)
    for k, v in res["part1_linear_terms"].items():
        print(k, {kk: round(vv, 2) for kk, vv in v["fitted_power_of_a"].items()})
    Path(__file__).with_name("defect_inventory_verification.json").write_text(json.dumps(res, indent=1) + "\n")
    print("runtime", res["runtime_seconds"])
