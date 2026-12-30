# nu^sharp(R_a^c): theta_0 smeared by wrapped N(0,sigma^2) mod pi (reference_law.md sec. 5), R_a as in nu_Ra.py.
# Streaming version (no array > ~15 MB): Gaussian part j(B - chi) on product grid, one theta_0 node at a time;
# corner part re-generated node block by node block with the quadrature of c14/nu/corner.py, 16 Dirichlet frames per node,
# spatial angle |theta_s| = lam^-1/4 sqrt(|Z|^2 - |Z e_0|^2) placed on one axis (abelian approximation of the corner).
# usage: python3 nu_sharp.py N        (N in 288, 864, 2592)
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ndtr
from fa_common import v_of, interp_matrix

N = int(sys.argv[1]); assert N in (288, 864, 2592); t0 = time.time()
lam = 236193.3192
Ztil = {288: 6.847433, 864: 6.847640, 2592: 6.847663}[N]
sigN = {288: 0.0175, 864: 0.0304, 2592: 0.0527}[N]              # reference_law.md:240
here = os.path.dirname(os.path.abspath(__file__))
d = np.load(os.path.join(here, "inputs", "H_N%d.npz" % N)); xn, HP = d["xn"], d["HP"]
hist = np.load(os.path.join(here, "inputs", "corner.npz"))["hist"]
def chi_Z(R, R1=4.0, R2=8.0):
    x = np.clip((R2 - R)/(R2 - R1), 0, 1)
    with np.errstate(divide='ignore', over='ignore'):
        a = np.where(x > 0, np.exp(-1/np.maximum(x, 1e-300)), 0.0); b = np.where(x < 1, np.exp(-1/np.maximum(1 - x, 1e-300)), 0.0)
    return a/(a + b)
def gl(n, a, b):
    x, w = leggauss(n); return (a + b)/2 + (b - a)/2*x, (b - a)/2*w
def panels(edges, n):
    X, W = zip(*[gl(n, a, b) for a, b in zip(edges[:-1], edges[1:])]); return np.concatenate(X), np.concatenate(W)
def Lwin(a, Ts):
    """half-width in theta_0 about pi/2 of R_a^c at spatial angles Ts (n,3); 0 if N sigma(theta_0 = pi/2) >= a"""
    out = np.zeros(len(Ts))
    for s in range(0, len(Ts), 40000):
        T = Ts[s:s+40000]; lo = np.zeros(len(T)); hi = np.full(len(T), np.pi/2)
        f = lambda L: N*np.sqrt(v_of(np.concatenate([2*L[:, None], 2*T], 1)/N)) < a
        ins = f(lo)
        for _ in range(50):
            mid = (lo + hi)/2; m = f(mid); lo = np.where(m, mid, lo); hi = np.where(m, hi, mid)
        out[s:s+40000] = np.where(ins, (lo + hi)/2, 0.0)
    return out
def gwin(th0, L, s):
    if s == np.inf: return 2*L/np.pi
    out = np.zeros(np.broadcast(th0, L).shape)
    for m in (-2, -1, 0, 1, 2):
        out += ndtr((np.pi/2 + L - th0 + m*np.pi)/s) - ndtr((np.pi/2 - L - th0 + m*np.pi)/s)
    return np.where(L > 0, out, 0.0)
sigs = (0.0101, sigN, 0.3, 1.0, np.inf); As = (0.1, 0.5, 1.0)
print("N=%d  sigma_N=%.4f  sigmas=%s" % (N, sigN, ", ".join("%.4f" % s for s in sigs)))
# ---- Gaussian part
x0, w0 = panels([0, 1e-3, 0.01, 0.05, 0.15, 0.3, 0.5, 0.8, 1.1, 1.3, 1.45, 1.52, 1.56, np.pi/2], 8)
M0 = interp_matrix(xn, x0)
gauss = np.zeros((len(As), len(sigs)))
for ia, a in enumerate(As):
    xs, ws = panels([0, 1e-3, 3e-3, 0.01, 0.03, 0.1, 0.3*a, 0.6*a, 0.85*a, a], 6)
    TS = np.stack(np.meshgrid(xs, xs, xs, indexing='ij'), -1).reshape(-1, 3); WS = np.einsum('a,b,c->abc', ws, ws, ws).ravel()
    Ls = Lwin(a, TS); keep = Ls > 0; TS = TS[keep]; WS = WS[keep]; Ls = Ls[keep]
    Ms = interp_matrix(xn, xs); as_ = N**2*np.sin(xs/N)**2
    Ssp = (as_[:, None, None] + as_[None, :, None] + as_[None, None, :]).ravel()[keep]; R2s = (TS*TS).sum(1)
    for i in range(len(x0)):
        Hs = np.einsum('ia,jb,kc,abc->ijk', Ms, Ms, Ms, np.tensordot(M0[i], HP, axes=(0, 0)), optimize=True).ravel()[keep]
        Di = WS*(np.exp(-2*Hs) - chi_Z(np.sqrt(x0[i]**2 + R2s)*lam**0.25))/(N**2*np.sin(x0[i]/N)**2 + Ssp)**2
        for js, s in enumerate(sigs):
            gauss[ia, js] += w0[i]*(Di*gwin(x0[i], Ls, s)).sum()
    print("  gaussian part a=%.2f done: %d spatial nodes (%.1fs)" % (a, len(TS), time.time() - t0)); sys.stdout.flush()
# ---- corner part (quadrature of c14/nu/corner.py, streamed per x node)
Rc = 8.0; R2 = Rc*Rc; C = 4*np.pi**6
rng = np.random.default_rng(20261216); g = rng.standard_normal((16, 4))**2; Dd = g/g.sum(1, keepdims=True)
zt = np.linspace(0, 1.0, 4001); Ltab = [Lwin(a, np.stack([zt, 0*zt, 0*zt], 1)) for a in As]   # L(|theta_s|) on one axis
corner = np.zeros((len(As), len(sigs))); cmass = 0.0
xs_, wx = panels([0, 0.25, 1, 2, 4, 8, 12, 16, 24, 32, 40, 48, 56, 64], 20)
for x, ax in zip(xs_, wx):
    vmax = min(x*x, x*(R2 - x))
    if vmax <= 0: continue
    vstar = x*(R2 - x)/2
    ve = sorted(set([0] + [e for e in (0.25, 1.0, 3.0, 8.0, vstar) if 0 < e < vmax] + [vmax]))
    vs, wv = panels(ve, 12)
    Pn = []; Wn = []
    for v, av in zip(vs, wv):
        wmax = min(v, x*(R2 - x) - v)
        if wmax <= 0: continue
        we = [0] + [e for e in (0.25, 1.0, 3.0) if e < wmax] + [wmax]
        wsn, ww = panels(we, 10)
        f = (1 - v/x**2)*(1 - wsn/x**2)*(v - wsn)*np.exp(-2*(v + wsn + v*wsn/x**2))/x
        Pn.append(np.stack([np.full_like(wsn, x), np.full_like(wsn, v/x), wsn/x], 1)); Wn.append(C*ax*av*ww*f)
    if not Pn: continue
    P = np.concatenate(Pn); W = np.concatenate(Wn); W = W*chi_Z(np.sqrt(P.sum(1))); cmass += W.sum()
    q = P[:, 0:1]*Dd[None, :, 0] + P[:, 1:2]*Dd[None, :, 1] + P[:, 2:3]*Dd[None, :, 2]
    z0 = np.sqrt(q)*lam**-0.25; zs = np.sqrt(np.clip(P.sum(1)[:, None] - q, 0, None))*lam**-0.25
    for ia in range(len(As)):
        Lc = np.interp(zs, zt, Ltab[ia], right=0.0)
        for js, s in enumerate(sigs):
            corner[ia, js] += (W[:, None]*gwin(z0, Lc, s)).sum()/len(Dd)
corner /= 4*np.pi**4
print("corner chi-mass %.6f vs corner.npz hist sum %.6f" % (cmass, hist.sum()))
for ia, a in enumerate(As):
    print("a=%.2f  nu^sharp(R_a^c) [gauss + corner]: %s" % (a, "  ".join("s=%.4f: %.6f (%.6f + %.6f)" % (s, (gauss[ia, js] + corner[ia, js])/Ztil, gauss[ia, js]/Ztil, corner[ia, js]/Ztil) for js, s in enumerate(sigs))))
print("[time %.1fs]" % (time.time() - t0))
