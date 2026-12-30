"""Horizontal Hessian at (a) constant abelian flux theta per (0,1)-plaquette (Wilson, Phi = 1-cos, beta=1 units),
U_1(x) = exp(i theta x_0 sigma_3), Dirichlet box side L; (b) collar Phi_w at a flat field with one rotated link.
Horizontal = interior-vertex covariant divergence free; computed as kappa -> infinity of H + kappa D D^T (kappa = 200, 2000).
mu(L) = lam_min_hor(|alpha|^2)/|xi|^2 at theta = 0; c(theta) = lam_min_hor(H, M_U), M_U = Dc^T Dc + D D^T.
Author: Claude Opus 5.5. Usage: python no_threshold.py"""
import time, functools, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from su2hess import Box, expm_su2
import collar_w as cw
t0 = time.time()
print = functools.partial(print, flush=True)
def lam_hor(H, D, kap, M=None, shift=-30.0):
    Hk = (H + kap * (D @ D.T)).tocsc()
    if M is None:
        return sla.eigsh(Hk, k=1, sigma=shift, which='LM', return_eigenvectors=False)[0]
    return sla.eigsh(Hk, k=1, M=M.tocsc(), sigma=shift, which='LM', return_eigenvectors=False)[0]
def flux_field(B, th):
    g = B.g; U = {}
    for s in np.nonzero(g['inbox'])[0]:
        U[4 * s + 1] = expm_su2([0, 0, th * g['sites'][s][0]])
    return U
print("(a) Wilson, constant abelian flux")
for L in (3, 4, 5, 6):
    B = Box(L)
    U0 = {}
    H0, Dc0, _ = B.hessian(U0, np.sin, np.cos); D0 = B.gauge_map(U0)
    mu = lam_hor(H0, D0, 2000.0, shift=-1.0)
    def lam(th, kap=2000.0, gen=False):
        U = flux_field(B, th)
        H, Dc, ths = B.hessian(U, np.sin, np.cos); D = B.gauge_map(U)
        if gen:
            return lam_hor(H, D, kap, M=Dc.T @ Dc + D @ D.T, shift=-30.0)
        return lam_hor(H, D, kap, shift=-1.0)
    rows = []
    for th in (0.02, 0.05, 0.1, 0.2):
        rows.append(f"th={th}: lam_hor={lam(th):+.5f} (kappa 200: {lam(th, 200.0):+.5f}), c={lam(th, gen=True):+.4f}")
    lo, hi = 0.0, 1.5
    for it in range(15):
        mid = (lo + hi) / 2
        if lam(mid) > 0: lo = mid
        else: hi = mid
    thc = (lo + hi) / 2
    print(f" L={L}: mu(L)={mu:.5f}; theta_c={thc:.5f}; theta_c*L^2={thc*L*L:.4f}; theta_c*(L+1)^2={thc*(L+1)**2:.4f}; theta_c/mu={thc/mu:.4f}")
    for r in rows: print("     " + r)
print("(b) collar only (beta = 0), L = 4, one interior link (centre, direction 0) rotated by phi about sigma_3; units 2 kappa_w = 240^2 Phi_w''(0)")
B = Box(4)
k2 = cw.d2Phi(0.0, 1e-2) * 240 ** 2
cache = {}
def derivs(th):
    key = round(th, 9)
    if key not in cache:
        if th < 1e-9:
            cache[key] = (0.0, k2)
        else:
            v = 480 * np.sin(th / 2); dv = 240 * np.cos(th / 2); d2v = -120 * np.sin(th / 2)
            p1, p2 = cw.dPhi(v), cw.d2Phi(v)
            cache[key] = (p1 * dv, p2 * dv * dv + p1 * d2v)
    return cache[key]
c = 2; x = np.array([c, c, c, c]); lid = B.g['lid'](x, 0)
U0 = {}
H0, _, _ = B.hessian(U0, lambda t: derivs(t)[0], lambda t: derivs(t)[1]); D0 = B.gauge_map(U0)
print(f"   flat: lam_hor/(2kappa_w) = {lam_hor(H0 / k2, D0, 2000.0, shift=-1.0):+.5f}")
for v in (0.5, 1.0, 1.5, 1.8, 1.9, 1.95):
    phi = 2 * np.arcsin(v / 480)
    U = {lid: expm_su2([0, 0, phi])}
    H, Dc, ths = B.hessian(U, lambda t: derivs(t)[0], lambda t: derivs(t)[1]); D = B.gauge_map(U)
    print(f"   v=240*chord={v}: #rough plaquettes {int(np.sum(ths > 1e-12))}, lam_hor/(2kappa_w) = {lam_hor(H / k2, D, 2000.0, shift=-400.0):+.5f}")
print(f"time {time.time()-t0:.1f}s")
