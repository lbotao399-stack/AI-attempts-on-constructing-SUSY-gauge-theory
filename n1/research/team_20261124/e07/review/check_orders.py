"""Independent reviewer check of the normalizations of README §0 and the classical orders of D1, D2, D4-D6.

Written from CW (2), (4)-(9) only. Differences from the author's replay: links are path-ordered products of 32
sub-exponentials (not the one-midpoint exponential), the force E is computed with the exact substitution rule of
CW (6) (T_a U_e in the ordered plaquette) instead of a central difference, and the continuum targets are computed
from the analytic fields. Checked limits (cell fields lambda_cell = a^{3/2} lambda, F_cell = clover):
  F_cell / a^2                      -> F_{mu nu}
  E_cell / a^3                      -> nabla^mu F_{mu nu}
  sum_mu d^c_mu S_cell / a^{9/2}    -> partial^mu S_mu
  gamma(F) W lambda / a^{11/2}      -> -(1/2) gamma(F) nabla^2 lambda               (D2: k = 1)
  R_product / a^{13/2}              -> (1/2) sum_mu [gamma(nabla_mu F) gamma_mu nabla_mu^2 lambda
                                                  + gamma(nabla_mu^2 F) gamma_mu nabla_mu lambda]   (D4: k = 2)
  R_Bianchi, R_force                : fitted power of a after division by a^{9/2} is 2 and the a^{13/2}-normalized
                                      value is nonzero                              (D5, D6: k = 2)
  m gamma(F) lambda / a^{9/2}       : power -1 at fixed lattice m                   (D1)
"""
import json
from pathlib import Path
import numpy as np

s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.array([[1, 0], [0, -1]], complex)
sig = [s1, s2, s3]; Z2 = np.zeros((2, 2), complex); I2 = np.eye(2, dtype=complex)
gam = [np.diag([1, 1, -1, -1]).astype(complex)] + [np.block([[Z2, 1j * s], [-1j * s, Z2]]) for s in sig]
Tg = [-0.5j * s for s in sig]

def comp(X):
    return np.array([(-2 * np.trace(t @ X)).real for t in Tg])

def mat(c):
    return sum(c[a] * Tg[a] for a in range(3))

def expsu2(X):
    c = comp(X); th = np.linalg.norm(c) / 2
    if th == 0:
        return I2.copy()
    nvec = c / np.linalg.norm(c)
    return np.cos(th) * I2 - 1j * np.sin(th) * sum(nvec[i] * sig[i] for i in range(3))

def gF(Fc):
    """Fc[r][s] = components (3,) of F_{rs}; returns list over colour a of gamma(F^a) = sum_{r<s} gamma_r gamma_s F^a_{rs}."""
    return [sum(gam[r] @ gam[s] * Fc[r][s][a] for r in range(4) for s in range(4) if r < s) for a in range(3)]

def gam3(r, s, m):
    if len({r, s, m}) < 3:
        return np.zeros((4, 4), complex)
    return gam[r] @ gam[s] @ gam[m]        # distinct indices: antisymmetrized product equals the plain product

def act(G, lam):                          # sum_a G[a] lam[a], lam shape (3,4)
    return sum(G[a] @ lam[a] for a in range(3))

class Field:
    def __init__(self, seed):
        r = np.random.default_rng(seed)
        self.k = r.normal(size=(4, 3, 2, 4)) * 0.8; self.c = r.normal(size=(4, 3, 2)) * 0.7; self.p = r.uniform(0, 6.3, (4, 3, 2))
        self.kl = r.normal(size=(3, 4, 2, 4)) * 0.8; self.cl = r.normal(size=(3, 4, 2)) + 1j * r.normal(size=(3, 4, 2))
        self.pl = r.uniform(0, 6.3, (3, 4, 2))
    def A(self, mu, x):
        return mat([sum(self.c[mu, a, j] * np.sin(self.k[mu, a, j] @ x + self.p[mu, a, j]) for j in range(2)) for a in range(3)])
    def dA(self, nu, mu, x):              # partial_nu A_mu
        return mat([sum(self.c[mu, a, j] * self.k[mu, a, j, nu] * np.cos(self.k[mu, a, j] @ x + self.p[mu, a, j]) for j in range(2)) for a in range(3)])
    def lam(self, x, d=()):               # components (3,4); d = tuple of derivative directions (0, 1 or 2 entries)
        out = np.zeros((3, 4), complex)
        for a in range(3):
            for s in range(4):
                for j in range(2):
                    ph = self.kl[a, s, j] @ x + self.pl[a, s, j]; kk = np.prod([self.kl[a, s, j, q] for q in d]) if d else 1.0
                    out[a, s] += self.cl[a, s, j] * kk * [np.cos, lambda t: -np.sin(t), lambda t: -np.cos(t)][len(d)](ph)
        return out
    # continuum objects
    def F(self, r, s, x):
        return self.dA(r, s, x) - self.dA(s, r, x) + self.A(r, x) @ self.A(s, x) - self.A(s, x) @ self.A(r, x)

def cm(X, Y):
    return X @ Y - Y @ X

def fd1(f, x, mu, h=1e-3):
    e = np.zeros(4); e[mu] = h
    return (-f(x + 2 * e) + 8 * f(x + e) - 8 * f(x - e) + f(x - 2 * e)) / (12 * h)

def fd2(f, x, mu, h=2e-3):
    e = np.zeros(4); e[mu] = h
    return (-f(x + 2 * e) + 16 * f(x + e) - 30 * f(x) + 16 * f(x - e) - f(x - 2 * e)) / (12 * h * h)

def continuum(fl, x):
    A = [fl.A(m, x) for m in range(4)]; dAd = [fl.dA(m, m, x) for m in range(4)]
    F = [[fl.F(r, s, x) for s in range(4)] for r in range(4)]
    dF = [[[fd1(lambda y: fl.F(r, s, y), x, m) for s in range(4)] for r in range(4)] for m in range(4)]
    ddF = [[[fd2(lambda y: fl.F(r, s, y), x, m) for s in range(4)] for r in range(4)] for m in range(4)]
    nF = [[[dF[m][r][s] + cm(A[m], F[r][s]) for s in range(4)] for r in range(4)] for m in range(4)]
    nnF = [[[ddF[m][r][s] + cm(dAd[m], F[r][s]) + 2 * cm(A[m], dF[m][r][s]) + cm(A[m], cm(A[m], F[r][s]))
             for s in range(4)] for r in range(4)] for m in range(4)]
    divF = [sum(nF[m][m][n] for m in range(4)) for n in range(4)]
    return dict(A=A, F=F, nF=nF, nnF=nnF, divF=divF)

def continuum_c(fl, x):
    base = continuum(fl, x)
    A = base["A"]; dAd = [fl.dA(m, m, x) for m in range(4)]
    lam = fl.lam(x); nl, nnl = [], []
    for m in range(4):
        d1 = fl.lam(x, (m,)); d2 = fl.lam(x, (m, m))
        v1 = np.zeros((3, 4), complex); v2 = np.zeros((3, 4), complex)
        for s in range(4):
            def n1(re_l, re_d1):
                return comp(mat(re_d1) + cm(A[m], mat(re_l)))
            def n2(re_l, re_d1, re_d2):
                L, L1, L2 = mat(re_l), mat(re_d1), mat(re_d2)
                return comp(L2 + cm(dAd[m], L) + 2 * cm(A[m], L1) + cm(A[m], cm(A[m], L)))
            v1[:, s] = n1(lam[:, s].real, d1[:, s].real) + 1j * n1(lam[:, s].imag, d1[:, s].imag)
            v2[:, s] = n2(lam[:, s].real, d1[:, s].real, d2[:, s].real) + 1j * n2(lam[:, s].imag, d1[:, s].imag, d2[:, s].imag)
        nl.append(v1); nnl.append(v2)
    base.update(nl=nl, nnl=nnl, lam=lam)
    return base

class Lat:
    def __init__(self, fl, a, x0, sub=32):
        self.fl, self.a, self.x0, self.sub = fl, a, x0, sub; self.cache = {}
    def pos(self, n):
        return self.x0 + self.a * np.asarray(n, float)
    def U(self, n, mu):
        key = (tuple(n), mu)
        if key not in self.cache:
            d = self.a / self.sub; e = np.zeros(4); e[mu] = 1; P = I2.copy()
            for j in range(self.sub):           # path-ordered, start point on the left
                P = P @ expsu2(d * self.fl.A(mu, self.pos(n) + (j + 0.5) * d * e))
            self.cache[key] = P
        return self.cache[key]
    def sh(self, n, mu, s):
        n = list(n); n[mu] += s; return tuple(n)
    def link(self, n, mu, s):
        """(matrix, new site) for one step: forward U_{n,mu}, backward U_{n-mu,mu}^{-1}."""
        if s > 0:
            return self.U(n, mu), self.sh(n, mu, 1)
        m = self.sh(n, mu, -1); return self.U(m, mu).conj().T, m
    def path(self, n, steps):
        P = I2.copy()
        for mu, s in steps:
            L, n = self.link(n, mu, s); P = P @ L
        return P
    def clover(self, n, r, s):
        if r == s:
            return Z2.copy()
        out = Z2.copy()
        for st in ([(r, 1), (s, 1), (r, -1), (s, -1)], [(s, 1), (r, -1), (s, -1), (r, 1)],
                   [(r, -1), (s, -1), (r, 1), (s, 1)], [(s, -1), (r, 1), (s, 1), (r, -1)]):
            P = self.path(n, st); out = out + P - P.conj().T
        return out / 8
    def Fc(self, n):
        return [[comp(self.clover(n, r, s)) for s in range(4)] for r in range(4)]
    def lam(self, n):
        return self.a ** 1.5 * self.fl.lam(self.pos(n))
    def AdU(self, U):
        return np.array([comp(U @ Tg[b] @ U.conj().T) for b in range(3)]).T
    def Tf(self, n, mu, v_at):                 # (T_mu v)(n) for adjoint components
        Ad = self.AdU(self.U(n, mu)); w = v_at(self.sh(n, mu, 1))
        return Ad @ w.real + 1j * (Ad @ w.imag) if np.iscomplexobj(w) else Ad @ w
    def Tb(self, n, mu, v_at):
        m = self.sh(n, mu, -1); Ad = self.AdU(self.U(m, mu)).T; w = v_at(m)
        return Ad @ w.real + 1j * (Ad @ w.imag) if np.iscomplexobj(w) else Ad @ w
    def XS(self, e, a):
        """X_{e,a} S_W by the exact substitution rule: -2 sum_{p containing e} tr(T_a U_e staple)."""
        y, nu = e; tot = 0.0
        for mu in range(4):
            if mu == nu:
                continue
            P1 = self.path(y, [(nu, 1), (mu, 1), (nu, -1), (mu, -1)])
            P2 = self.path(y, [(nu, 1), (mu, -1), (nu, -1), (mu, 1)])
            tot += np.trace(Tg[a] @ P1).real + np.trace(Tg[a] @ P2).real
        return -2 * tot
    def E(self, n, nu):
        m = self.sh(n, nu, -1)
        f = np.array([self.XS((n, nu), a) for a in range(3)]); b = np.array([self.XS((m, nu), a) for a in range(3)])
        return -0.5 * (f + self.AdU(self.U(m, nu)).T @ b)

def measure(fl, a, x0, m_lat=0.01):
    L = Lat(fl, a, x0); n0 = (0, 0, 0, 0); out = {}
    Fc = L.Fc(n0); G = gF(Fc); lam0 = L.lam(n0)
    out["F"] = Fc
    out["E"] = [L.E(n0, nu) for nu in range(4)]
    # S_mu at a site, divergence
    def S(n, mu):
        return sum(gF(L.Fc(n))[a] @ gam[mu] @ L.lam(n)[a] for a in range(3))
    out["divS"] = sum(0.5 * (S(L.sh(n0, mu, 1), mu) - S(L.sh(n0, mu, -1), mu)) for mu in range(4))
    Tl = [np.array([L.Tf(n0, mu, lambda n, s=s: L.lam(n)[:, s]) for s in range(4)]).T for mu in range(4)]
    Tbl = [np.array([L.Tb(n0, mu, lambda n, s=s: L.lam(n)[:, s]) for s in range(4)]).T for mu in range(4)]
    W = sum(lam0 - 0.5 * (Tl[mu] + Tbl[mu]) for mu in range(4))
    out["gFW"] = act(G, W)
    out["mass"] = m_lat * act(G, lam0)
    # R_product
    Rp = np.zeros(4, complex)
    for mu in range(4):
        TF = [[L.Tf(n0, mu, lambda n, r=r, s=s: comp(L.clover(n, r, s))) for s in range(4)] for r in range(4)]
        TbF = [[L.Tb(n0, mu, lambda n, r=r, s=s: comp(L.clover(n, r, s))) for s in range(4)] for r in range(4)]
        dP = gF([[TF[r][s] - Fc[r][s] for s in range(4)] for r in range(4)])
        dM = gF([[TbF[r][s] - Fc[r][s] for s in range(4)] for r in range(4)])
        Rp += 0.5 * sum(dP[a] @ gam[mu] @ (Tl[mu][a] - lam0[a]) - dM[a] @ gam[mu] @ (Tbl[mu][a] - lam0[a]) for a in range(3))
        out.setdefault("nablacF", {})[mu] = [[0.5 * (TF[r][s] - TbF[r][s]) for s in range(4)] for r in range(4)]
    out["Rp"] = Rp
    nc = out["nablacF"]
    out["Rb"] = 0.5 * sum(gam3(r, s, mu) @ sum(nc[mu][r][s][a] * lam0[a] for a in range(3))
                          for mu in range(4) for r in range(4) for s in range(4))
    out["Rf"] = -sum(gam[nu] @ sum((sum(nc[mu][mu][nu] for mu in range(4)) - out["E"][nu])[a] * lam0[a] for a in range(3))
                     for nu in range(4))
    return out

def rel(x, y):
    return float(np.linalg.norm(np.ravel(x) - np.ravel(y)) / np.linalg.norm(np.ravel(y)))

results = {}
for seed in (11, 12):
    fl = Field(seed); x0 = np.array([0.3, -0.2, 0.1, 0.25])
    cont = continuum_c(fl, x0)
    Fphys = [[comp(cont["F"][r][s]) for s in range(4)] for r in range(4)]
    Gphys = gF(Fphys)
    nFc = [[[comp(cont["nF"][m][r][s]) for s in range(4)] for r in range(4)] for m in range(4)]
    nnFc = [[[comp(cont["nnF"][m][r][s]) for s in range(4)] for r in range(4)] for m in range(4)]
    divFc = [comp(cont["divF"][n]) for n in range(4)]
    lam = cont["lam"]
    lap = sum(cont["nnl"][m] for m in range(4))
    target_W = -0.5 * act(Gphys, lap)
    target_Rp = 0.5 * sum(act([g @ gam[m] for g in gF(nFc[m])], cont["nnl"][m]) + act([g @ gam[m] for g in gF(nnFc[m])], cont["nl"][m])
                          for m in range(4))
    # continuum divergence of S: partial_mu S_mu with S_mu = sum_a gamma(F^a) gamma_mu lambda^a
    def Sfun(mu):
        return lambda y: sum(gF([[comp(fl.F(r, s, y)) for s in range(4)] for r in range(4)])[a] @ gam[mu] @ fl.lam(y)[a] for a in range(3))
    target_divS = sum(fd1(Sfun(mu), x0, mu) for mu in range(4))
    rows = {}
    for a in (0.08, 0.04, 0.02, 0.01):
        o = measure(fl, a, x0)
        rows[a] = {
            "F/a^2 vs F": rel(np.array(o["F"]) / a ** 2, np.array(Fphys)),
            "E/a^3 vs div F": rel(np.array(o["E"]) / a ** 3, np.array(divFc)),
            "divS/a^4.5 vs dS": rel(o["divS"] / a ** 4.5, target_divS),
            "gFW/a^5.5 vs -1/2 gF lap": rel(o["gFW"] / a ** 5.5, target_W),
            "Rp/a^6.5 vs leading": rel(o["Rp"] / a ** 6.5, target_Rp),
            "|Rb|/a^6.5": float(np.linalg.norm(o["Rb"]) / a ** 6.5),
            "|Rf|/a^6.5": float(np.linalg.norm(o["Rf"]) / a ** 6.5),
            "|mass|/a^4.5": float(np.linalg.norm(o["mass"]) / a ** 4.5),
            "|Rp|/a^4.5": float(np.linalg.norm(o["Rp"]) / a ** 4.5),
            "|Rb|/a^4.5": float(np.linalg.norm(o["Rb"]) / a ** 4.5),
            "|Rf|/a^4.5": float(np.linalg.norm(o["Rf"]) / a ** 4.5),
            "|gFW|/a^4.5": float(np.linalg.norm(o["gFW"]) / a ** 4.5),
        }
    sp = sorted(rows)
    def slope(key):
        return float(np.polyfit(np.log(sp), np.log([rows[a][key] for a in sp]), 1)[0])
    results[f"seed{seed}"] = {"rows": {str(a): rows[a] for a in sp},
                              "fitted_power": {k: slope(k) for k in rows[sp[0]]}}
    print(seed, json.dumps(results[f"seed{seed}"]["fitted_power"], indent=0))
    for a in sp:
        print(a, {k: f"{v:.3e}" for k, v in rows[a].items()})
Path(__file__).with_name("check_orders.json").write_text(json.dumps(results, indent=1) + "\n")
