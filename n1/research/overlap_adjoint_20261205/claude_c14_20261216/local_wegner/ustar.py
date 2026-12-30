# Maximiser self-selection test: actual field U (holonomy offset delta from the 2D J5 analogue) vs fibre maximiser U*.
# For link e: r_max, Lemma L bound at U* (eps_*), Lemma L' bound at U (eps'), and B_e (lower estimate from circle points).
# Usage: python3 -I -B ustar.py L seed noise delta1,delta2,...
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import warnings, numpy as np
warnings.filterwarnings("ignore", category=RuntimeWarning)
import lw2d as T
t0 = time.time()
L = int(sys.argv[1]); rng = np.random.default_rng(int(sys.argv[2])); noise = float(sys.argv[3])
dels = [float(x) for x in sys.argv[4].split(',')]
lat = T.Lat(L); x1, x2, mu = L//2, L//2, 1

def staples_ok(U, Ue):
    U2 = [[[U[m][a][b] for b in range(L)] for a in range(L)] for m in range(2)]
    U2[mu][x1][x2] = Ue
    return T.plaq(U2, L) < 1/120.

def lf(U, Ue):  # log f_e = 1/2 log|det D|
    U2 = [[[U[m][a][b] for b in range(L)] for a in range(L)] for m in range(2)]
    U2[mu][x1][x2] = Ue
    R, H, lam, VH, D, v, VD = T.spec(lat, U2)
    return 0.25*np.sum(np.log(np.maximum(v, 1e-300))), (R, H, lam, VH, D, v, VD), U2

def maximise(U, U0):
    best = (-np.inf, None)
    h = 0.0045
    for lev in range(4):
        cen = best[1] if best[1] is not None else U0
        grid = np.arange(-2, 3)*h
        for a in grid:
            for b in grid:
                for c in grid:
                    Ue = T.su2(np.array([a, b, c])) @ cen
                    if not staples_ok(U, Ue): continue
                    val = lf(U, Ue)[0]
                    if val > best[0]: best = (val, Ue)
        h /= 2.5
    return best

def Lbounds(sp, eps, W, sg, mult):
    R, H, lam, VH, D, v, VD = sp
    g = np.abs(lam).min(); c = eps*g/(g - eps); r = W/sg
    Lam = np.log1p(0.5*c*r.sum())
    return np.minimum(mult*Lam, T.RD4*c*r).sum(), r.max(), sg.min()

def Be(U, Ustar, m_log):
    # rays: 6 axes + direction to the field point; gnomonic chart at U*; circle |tau| = kappa0 rho
    dirs = [np.eye(3)[i]*s for i in range(3) for s in (1, -1)]
    best = 0.
    for d in dirs:
        lo, hi = 0., np.tan(T.RF)*1.2
        for _ in range(30):
            mid = 0.5*(lo + hi); Ue = (np.eye(2) + 1j*mid*(d[0]*T.s1 + d[1]*T.s2 + d[2]*T.s3)) @ Ustar/np.sqrt(1 + mid**2)
            if staples_ok(U, Ue): lo = mid
            else: hi = mid
        rho = lo
        if rho <= 0: continue
        R0 = [[[T.adj(U[m][a][b]).real for b in range(L)] for a in range(L)] for m in range(2)]
        for j in range(8):
            tau = T.K0*rho*np.exp(2j*np.pi*j/8)
            Z = (np.eye(2) + 1j*tau*(d[0]*T.s1 + d[1]*T.s2 + d[2]*T.s3)) @ Ustar
            RZ = [[[R0[m][a][b] for b in range(L)] for a in range(L)] for m in range(2)]
            RZ[mu][x1][x2] = T.adj(Z)
            HZ = lat.chir @ lat.X(RZ); S = HZ.copy()
            for it in range(80):
                Sn = 0.5*(S + np.linalg.inv(S))
                if np.linalg.norm(Sn - S) < 1e-12*np.linalg.norm(S): S = Sn; break
                S = Sn
            DZ = 0.5*(np.eye(lat.n) + lat.chir @ S)
            best = max(best, 0.5*np.linalg.slogdet(DZ)[1] - m_log)
    return best

print(f'L={L} V={L*L} link=({x1},{x2},dir{mu+1}) noise={noise:g} kappa0={T.K0}')
print('delta | sig_min(U) r_max(U) L\'(U) | sig_min(U*) r_max(U*) L(U*) | B_e(est) | log f(U*)-log f(U) | d(U,U*)')
nvec = np.array([0., 0., 1.])
for dl in dels:
    U, th, nv = T.field(L, rng, noise, np.array([dl, np.pi/2 + dl]), nvec)
    U0 = U[mu][x1][x2]
    l0, sp0, _ = lf(U, U0)
    gr = T.groups(sp0[5]); W, sg, mult, _ = T.local(lat, sp0[2], sp0[3], sp0[5], sp0[6], x1, x2, mu, gr)
    LU, rU, sU = Lbounds(sp0, T.EPS_P, W, sg, mult)
    ls, Us = maximise(U, U0)
    _, sps, _ = lf(U, Us)
    gr = T.groups(sps[5]); W, sg, mult, _ = T.local(lat, sps[2], sps[3], sps[5], sps[6], x1, x2, mu, gr)
    LS, rS, sS = Lbounds(sps, T.EPS_S, W, sg, mult)
    B = Be(U, Us, ls)
    dist = np.arccos(min(1., abs(np.trace(Us @ U0.conj().T).real)/2))
    print(f'{dl:.1e} | {sU:.3e} {rU:9.2f} {LU:8.3f} | {sS:.3e} {rS:8.2f} {LS:8.3f} | {B:7.4f} | {ls-l0:8.4f} | {dist:.5f}  [t={time.time()-t0:.0f}s]', flush=True)
print(f'[t={time.time()-t0:.1f}s]')
