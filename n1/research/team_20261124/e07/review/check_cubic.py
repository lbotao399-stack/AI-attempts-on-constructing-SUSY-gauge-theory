"""Independent reviewer check of the point-split cubic term B_cubic of CW (19) (no Grassmann multiplication code).

A cubic Grassmann polynomial sum_{ijk} c_{s,ijk} th_i th_j th_k is represented by its totally antisymmetrized
coefficient tensor; the coefficient of the ordered monomial th_p th_q th_r (p<q<r) is sum_sigma sgn(sigma) c_{s,sigma(pqr)}.
Checks:
 (1) gamma/C conventions of CW and SLD (8c); E01 (6) Fierz relations O_S=-O_T, O_E=O_T, O_B=-O_T, O_T != 0.
 (2) B_cubic at U=1, constant field: zero.  Linear profile lambda_y = lambda + y_1 eta: nonzero, only eta-degree 1,
     equal to the closed form  -(g^2/2) sum_a gamma_1 lambda^a [lambda^T (C x ad T_a) eta]  derived by hand.
 (3) Gauge covariance at U != 1 (tests the forward/backward link derivative and the transport Ad(U^{-1}_{x-mu,mu})):
     pure-gauge links U_{y,mu}=h_y h_{y+mu}^{-1} with lambda_y=Ad(h_y)lambda  gives B_cubic = 0, and the gauge transform
     of the linear profile reproduces the U=1 value.  A deliberately wrong transport (Ad U instead of Ad U^{-1}) fails.
 (4) Smooth SU(2) background and smooth Grassmann profiles: B_cubic / a^{9/2} = O(a) (classical order k = 1), with
     leading term a^{11/2} (g^2/2) sum_mu eps_{abc} (lambda^{bT} C nabla_mu lambda^c) gamma_mu lambda^a.
"""
import itertools, json
from pathlib import Path
import numpy as np

s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.array([[1, 0], [0, -1]], complex)
sig = [s1, s2, s3]; Z = np.zeros((2, 2), complex)
gam = [np.diag([1, 1, -1, -1]).astype(complex)] + [np.block([[Z, 1j * s], [-1j * s, Z]]) for s in sig]
eps = np.array([[0, 1], [-1, 0]], complex)
C = np.block([[Z, eps], [eps, Z]])
Tg = [-0.5j * s for s in sig]
I4 = np.eye(4)

def comp(X):  # X = sum_a X^a T_a
    return np.array([(-2 * np.trace(t @ X)).real for t in Tg])

def Ad(U):   # Ad(U)_{ab} = component a of U T_b U^{-1}
    return np.array([comp(U @ Tg[b] @ U.conj().T) for b in range(3)]).T

def ad(a):   # ad(T_a)_{cb} = component c of [T_a, T_b]
    return np.array([comp(Tg[a] @ Tg[b] - Tg[b] @ Tg[a]) for b in range(3)]).T

def su2(rng):
    q = rng.normal(size=4); q /= np.linalg.norm(q)
    return q[0] * np.eye(2) - 1j * (q[1] * s1 + q[2] * s2 + q[3] * s3)

def antisym(c):  # c shape (4, n, n, n)
    out = np.zeros_like(c)
    for p in itertools.permutations(range(3)):
        sgn = np.linalg.det(np.eye(3)[list(p)])
        out += sgn * np.transpose(c, (0,) + tuple(1 + q for q in p))
    return out

conv = {
    "C_antisym": bool(np.allclose(C.T, -C)),
    "gT_C_eq_minus_C_g": bool(all(np.allclose(g.T @ C, -C @ g) for g in gam)),
    "clifford": bool(all(np.allclose(gam[m] @ gam[n] + gam[n] @ gam[m], 2 * (m == n) * I4) for m in range(4) for n in range(4))),
    "adT3_12": float(ad(2)[0, 1]),                      # SLD (8c): -1
    "C(1-g1)/2_11": complex((0.5 * (C @ (I4 - gam[1])))[0, 0]),  # SLD (8c): i/2
    "ad_is_eps": bool(all(np.isclose(ad(a)[c, b], np.sign(np.linalg.det(np.eye(3)[[a, b, c]])) if len({a, b, c}) == 3 else 0)
                         for a in range(3) for b in range(3) for c in range(3))),
}

# ---------- (1) Fierz of E01 (6) on 12 generators theta_{(colour b, spin al)} = index 4b+al
n12 = 12
def P_const():
    P = np.zeros((3, 4, n12));
    for b in range(3):
        for al in range(4):
            P[b, al, 4 * b + al] = 1
    return P

def fierz(Gam_list):
    """sum_Gam eps_{abc} (lam^a C Gam lam^b) Gam lam^c  as antisymmetrized tensor (4, 12,12,12)."""
    P = P_const(); c = np.zeros((4, n12, n12, n12), complex)
    for Gm in Gam_list:
        M = C @ Gm
        for a, b, cc in itertools.permutations(range(3)):
            e = np.linalg.det(np.eye(3)[[a, b, cc]])
            # bilinear part: th_i th_j with coefficient sum_{al,be} P[a,al,i] M[al,be] P[b,be,j]; then (Gam lam^c)_s th_k
            bil = np.einsum('ai,ab,bj->ij', P[a], M, P[b])
            vec = np.einsum('st,tk->sk', Gm, P[cc])
            c += e * np.einsum('ij,sk->sijk', bil, vec)
    return antisym(c)

OT = fierz([gam[0]]); OS = fierz([gam[i] for i in (1, 2, 3)])
OE = fierz([gam[0] @ gam[i] for i in (1, 2, 3)]); OB = fierz([gam[i] @ gam[j] for i, j in ((1, 2), (1, 3), (2, 3))])
fz = {"max|O_T|": float(abs(OT).max()), "max|O_S+O_T|": float(abs(OS + OT).max()),
      "max|O_E-O_T|": float(abs(OE - OT).max()), "max|O_B+O_T|": float(abs(OB + OT).max())}

# ---------- (2),(3) B_cubic(x) of CW (19), g = 1, x = origin, only sites x, x+-mu enter
def bcubic(field, links, transport_inverse=True):
    """field(site) -> array (3 colour, 4 spin, n) of generator coefficients; links(site, mu) -> SU(2) matrix.
    Returns antisymmetrized coefficient tensor (4, n, n, n)."""
    x = (0, 0, 0, 0)
    def sh(y, mu, s):
        y = list(y); y[mu] += s; return tuple(y)
    Px = field(x); n = Px.shape[-1]
    c = np.zeros((4, n, n, n), complex)
    for mu in range(4):
        xp, xm = sh(x, mu, 1), sh(x, mu, -1)
        Pp, Pm = field(xp), field(xm)
        U1, U2 = links(x, mu), links(xm, mu)
        A1, A2 = Ad(U1), Ad(U2)
        Mm = C @ (I4 - gam[mu]); Mp = C @ (I4 + gam[mu])
        def bil(Pr, spin, col, Pc):   # theta-matrix of lam_r^T (spin (x) col) lam_c
            return np.einsum('bai,ac,bd,dcj->ij', Pr, spin, col, Pc)
        for a in range(3):
            # link (x,mu): D(x,x+mu) = -1/2 (1-g) Ad(U1) -> -1/2 (1-g) ad(T_a) Ad(U1);
            #              D(x+mu,x) = -1/2 (1+g) Ad(U1)^{-1} -> +1/2 (1+g) Ad(U1)^{-1} ad(T_a)
            br = bil(Px, -0.5 * Mm, ad(a) @ A1, Pp) + bil(Pp, 0.5 * Mp, A1.T @ ad(a), Px)
            # link (x-mu,mu), colour index transported by Ad(U2^{-1})^{ab}
            tr = A2.T if transport_inverse else A2
            for b in range(3):
                if abs(tr[a, b]) < 1e-15:
                    continue
                br2 = bil(Pm, -0.5 * Mm, ad(b) @ A2, Px) + bil(Px, 0.5 * Mp, A2.T @ ad(b), Pm)
                br = br + tr[a, b] * br2
            vec = np.einsum('st,tk->sk', gam[mu], Px[a])     # (gamma_mu lambda_x^a)_s
            c += 0.25 * np.einsum('sk,ij->skij', vec, br)
    return antisym(c)

def stats(A, tol=1e-12):
    sel = [(s, i, j, k) for s in range(4) for i, j, k in itertools.combinations(range(A.shape[1]), 3) if abs(A[s, i, j, k]) > tol]
    return {"nonzero_ordered_monomials": len(sel), "max_coefficient": float(max((abs(A[t]) for t in sel), default=0.0))}

ident = lambda y, mu: np.eye(2, dtype=complex)
const = bcubic(lambda y: P_const(), ident)

n24 = 24
def P_lin(y, rot=None):
    P = np.zeros((3, 4, n24), complex)
    for b in range(3):
        for al in range(4):
            P[b, al, 4 * b + al] = 1
            P[b, al, 12 + 4 * b + al] = y[1]
    if rot is not None:
        P = np.einsum('ab,bsi->asi', rot, P)
    return P
lin = bcubic(P_lin, ident)

# eta-degree decomposition of lin: count eta indices (>= 12) in each ordered monomial
deg = {d: 0.0 for d in range(4)}
for i, j, k in itertools.combinations(range(n24), 3):
    d = (i >= 12) + (j >= 12) + (k >= 12)
    deg[d] = max(deg[d], float(abs(lin[:, i, j, k]).max()))

# hand closed form: -(1/2) sum_a gamma_1 lambda^a [lambda^T (C x ad T_a) eta]
Pl, Pe = P_lin((0, 0, 0, 0)), np.zeros((3, 4, n24), complex)
for b in range(3):
    for al in range(4):
        Pe[b, al, 12 + 4 * b + al] = 1
cf = np.zeros((4, n24, n24, n24), complex)
for a in range(3):
    bilm = np.einsum('bai,ac,bd,dcj->ij', Pl, C, ad(a), Pe)
    vec = np.einsum('st,tk->sk', gam[1], Pl[a])
    cf += -0.5 * np.einsum('sk,ij->skij', vec, bilm)
cf = antisym(cf)

# (3) pure gauge: h_y random at the 9 sites; U_{y,mu} = h_y h_{y+mu}^{-1}; lambda_y = Ad(h_y) lambda_y^{(0)}
rng = np.random.default_rng(7)
H = {}
def h(y):
    if y not in H:
        H[y] = su2(rng)
    return H[y]
def pg_links(y, mu):
    yp = list(y); yp[mu] += 1
    return h(y) @ h(tuple(yp)).conj().T
pg_const = bcubic(lambda y: np.einsum('ab,bsi->asi', Ad(h(y)), P_const()), pg_links)
pg_lin = bcubic(lambda y: P_lin(y, Ad(h(y))), pg_links)
pg_lin_wrong = bcubic(lambda y: P_lin(y, Ad(h(y))), pg_links, transport_inverse=False)


# ---------- (4) classical order of B_cubic on a smooth SU(2) background with smooth Grassmann profiles
# lambda(x) = sum_i phi_i(x) theta_i, n4 generators; lambda_cell(y) = a^{3/2} lambda(x0 + a y);
# U_{y,mu} = path-ordered exp of a A_mu along the link (16 sub-steps).
# Prediction (hand derivation, README D3): B_cubic = a^{11/2} (g^2/2) sum_mu eps_{abc} (lambda^{bT} C nabla_mu lambda^c) gamma_mu lambda^a + O(a^{13/2}).
n4 = 6
rg = np.random.default_rng(3)
KA = rg.normal(size=(4, 3, 4)) * 0.8; CA = rg.normal(size=(4, 3)) * 0.7; PA = rg.uniform(0, 6.3, (4, 3))
KL = rg.normal(size=(n4, 3, 4, 4)) * 0.8; CL = rg.normal(size=(n4, 3, 4)) + 1j * rg.normal(size=(n4, 3, 4)); PL = rg.uniform(0, 6.3, (n4, 3, 4))
def Acont(mu, xx):
    return sum(CA[mu, a] * np.sin(KA[mu, a] @ xx + PA[mu, a]) * Tg[a] for a in range(3))
def phi(xx, d=None):      # (3, 4, n4); d = derivative direction or None
    ph = np.einsum('iasd,d->ias', KL, xx) + PL
    if d is None:
        v = CL * np.cos(ph)
    else:
        v = -CL * KL[..., d] * np.sin(ph)
    return np.transpose(v, (1, 2, 0))
def expsu2(X):
    c = np.array([(-2 * np.trace(t @ X)).real for t in Tg]); th = np.linalg.norm(c) / 2
    if th == 0:
        return np.eye(2, dtype=complex)
    nv = c / np.linalg.norm(c)
    return np.cos(th) * np.eye(2) - 1j * np.sin(th) * sum(nv[i] * sig[i] for i in range(3))
x0 = np.array([0.2, -0.1, 0.3, 0.05])
def lattice_B(a):
    def field(y):
        return a ** 1.5 * phi(x0 + a * np.asarray(y, float))
    def links(y, mu):
        e = np.zeros(4); e[mu] = 1; P = np.eye(2, dtype=complex); d = a / 16
        for j in range(16):
            P = P @ expsu2(d * Acont(mu, x0 + a * np.asarray(y, float) + (j + 0.5) * d * e))
        return P
    return bcubic(field, links)
# prediction tensor
P0 = phi(x0)
pred = np.zeros((4, n4, n4, n4), complex)
for mu in range(4):
    Am = Acont(mu, x0)
    adA = np.array([comp(Am @ Tg[b] - Tg[b] @ Am) for b in range(3)]).T     # ad(A_mu) on components
    nab = phi(x0, mu) + np.einsum('cb,bsk->csk', adA, P0)                  # (nabla_mu phi)^c_s,k
    for a, b, c in itertools.permutations(range(3)):
        e = np.linalg.det(np.eye(3)[[a, b, c]])
        bil = np.einsum('sj,st,tk->jk', P0[b], C, nab[c])                   # phi_j^{bT} C nabla phi_k^c
        vec = np.einsum('st,ti->si', gam[mu], P0[a])                         # (gamma_mu phi_i^a)_s
        pred += 0.5 * e * np.einsum('si,jk->sijk', vec, bil)
pred = antisym(pred)
order_rows = {}
for a in (0.08, 0.04, 0.02, 0.01):
    Bt = lattice_B(a)
    order_rows[a] = {"|B|/a^4.5": float(np.linalg.norm(Bt) / a ** 4.5),
                     "rel(B/a^5.5, prediction)": float(np.linalg.norm(Bt / a ** 5.5 - pred) / np.linalg.norm(pred))}
sp = sorted(order_rows)
order_fit = {k: float(np.polyfit(np.log(sp), np.log([order_rows[a][k] for a in sp]), 1)[0]) for k in order_rows[sp[0]]}
res = {
    "conventions": conv,
    "E01_fierz": fz,
    "Bcubic_U1_constant": stats(const),
    "Bcubic_U1_linear_profile": stats(lin),
    "Bcubic_U1_linear_eta_degree_max": deg,
    "Bcubic_U1_linear_minus_closed_form_max": float(abs(lin - cf).max()),
    "pure_gauge_constant_max": float(abs(pg_const).max()),
    "pure_gauge_linear_minus_U1_linear_max": float(abs(pg_lin - lin).max()),
    "pure_gauge_linear_with_wrong_transport_minus_U1_max": float(abs(pg_lin_wrong - lin).max()),
    "smooth_background_rows": {str(a): order_rows[a] for a in sp},
    "smooth_background_fitted_power": order_fit,
}
assert fz["max|O_S+O_T|"] < 1e-12 and fz["max|O_E-O_T|"] < 1e-12 and fz["max|O_B+O_T|"] < 1e-12 and fz["max|O_T|"] > 0.5
assert stats(const)["nonzero_ordered_monomials"] == 0
assert res["Bcubic_U1_linear_minus_closed_form_max"] < 1e-12
assert res["pure_gauge_constant_max"] < 1e-12 and res["pure_gauge_linear_minus_U1_linear_max"] < 1e-12
assert res["pure_gauge_linear_with_wrong_transport_minus_U1_max"] > 1e-3
assert abs(order_fit["|B|/a^4.5"] - 1) < 0.1 and order_rows[sp[0]]["rel(B/a^5.5, prediction)"] < 0.05
print(json.dumps(res, indent=1, default=str))
Path(__file__).with_name("check_cubic.json").write_text(json.dumps(res, indent=1, default=str) + "\n")
