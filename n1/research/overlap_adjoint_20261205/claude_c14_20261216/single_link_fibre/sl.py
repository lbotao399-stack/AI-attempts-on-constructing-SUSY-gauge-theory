# Single-link fibre of the SU(2) adjoint overlap: Bernstein index, Remez check, Carleman bound, sublevel sets.
# Kernel: Wilson r=1, mass -1, H = G5 X (X = D_W(-1)), D = (1 + G5 sign H)/2, antiperiodic spin in the last direction.
# Complex link Z: R = Ad Z (holomorphic), backward hop R^T; sign(H_Z) by scaled Newton iteration.
# Fibre: geodesic ball |z| <= rF around U_e^0 (U = exp(i z.sigma) U_e^0), Haar weight (sin|z|/|z|)^2.
# Usage: python3 sl.py DIMS env alpha noise seed rF m ndir nc kappa0
#   DIMS e.g. 2,2,2,4 (4D) or 8,8 (2D); env in {free, j5}; ndir in {6,14}; directions from U* in the gnomonic chart.
import os, sys, time, itertools
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np, warnings
warnings.filterwarnings("ignore")  # spurious FP flags from Accelerate matmul (numpy 2.2); results checked finite

dims = tuple(int(a) for a in sys.argv[1].split(','))
env = sys.argv[2]; alpha = float(sys.argv[3]); noise = float(sys.argv[4]); seed = int(sys.argv[5])
rF = float(sys.argv[6]); m = int(sys.argv[7]); ndir = int(sys.argv[8]); nc = int(sys.argv[9]); kappa0 = float(sys.argv[10])
d = len(dims); rng = np.random.default_rng(seed)
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex); sig = [s1, s2, s3]
if d == 4:
    def blk(a, b, c, e): return np.block([[a, b], [c, e]])
    Z2 = np.zeros((2, 2))
    gam = [blk(Z2, -1j * sig[k], 1j * sig[k], Z2) for k in range(3)] + [blk(Z2, I2, I2, Z2)]
    g5 = gam[0] @ gam[1] @ gam[2] @ gam[3]
else:
    gam = [s1, s2]; g5 = s3.copy()
ns = gam[0].shape[0]
assert np.allclose(g5, np.diag(np.diag(g5)))
sites = list(itertools.product(*[range(a) for a in dims])); idx = {s: i for i, s in enumerate(sites)}
Vs = len(sites); bs = 3 * ns; n = bs * Vs
G5 = np.kron(np.ones(Vs * 3), np.diag(g5).real)

def ex(c):
    th = np.linalg.norm(c)
    if th == 0: return I2.copy()
    u = c / th; return np.cos(th) * I2 + 1j * np.sin(th) * (u[0] * s1 + u[1] * s2 + u[2] * s3)

def adj(A):  # holomorphic adjoint map, A in GL(2,C)
    Ai = np.linalg.inv(A)
    return np.array([[0.5 * np.trace(sig[a] @ A @ sig[b] @ Ai) for b in range(3)] for a in range(3)])

links = {}
for s in sites:
    for mu in range(d):
        U = I2.copy()
        if env == "j5":
            if mu == 0 and alpha != 0: U = ex(((-1) ** s[d - 1]) * alpha * np.array([0, 0, 1.]))
            if mu == d - 1 and s[d - 1] == dims[d - 1] - 1: U = 1j * s1
        if noise > 0: U = ex(noise * rng.standard_normal(3)) @ U
        links[(s, mu)] = U

def hop(s, mu, R):
    sn = list(s); sn[mu] += 1; sg = 1.0
    if sn[mu] == dims[mu]:
        sn[mu] = 0
        if mu == d - 1: sg = -1.0
    P = np.eye(ns)
    return idx[s], idx[tuple(sn)], -np.kron(R, (P - gam[mu]) / 2) * sg, -np.kron(R.T, (P + gam[mu]) / 2) * sg

X0 = np.zeros((n, n), complex)
for s in sites:
    i = idx[s]; X0[bs * i:bs * i + bs, bs * i:bs * i + bs] += (d - 1) * np.eye(bs)
    for mu in range(d):
        i, j, F, B = hop(s, mu, adj(links[(s, mu)]).real)
        X0[bs * i:bs * i + bs, bs * j:bs * j + bs] += F; X0[bs * j:bs * j + bs, bs * i:bs * i + bs] += B
esite = tuple([0] * d); emu = 1 if d == 4 else 0
U0 = links[(esite, emu)].copy()
i0, j0, F0, B0 = hop(esite, emu, adj(U0).real)
Pidx = np.r_[bs * i0:bs * i0 + bs, bs * j0:bs * j0 + bs]

def Hof(A):  # A in GL(2,C) representing the link; returns H (complex, non-Hermitian if A not unitary)
    i, j, F, B = hop(esite, emu, adj(A))
    X = X0.copy(); X[bs * i:bs * i + bs, bs * j:bs * j + bs] += F - F0; X[bs * j:bs * j + bs, bs * i:bs * i + bs] += B - B0
    return G5[:, None] * X

def sign_newton(H):
    Xk = H.copy()
    for it in range(60):
        Xi = np.linalg.inv(Xk)
        mu_ = np.sqrt(np.linalg.norm(Xi) / np.linalg.norm(Xk)) if it < 6 else 1.0
        Xn = 0.5 * (mu_ * Xk + Xi / mu_)
        if np.linalg.norm(Xn - Xk) <= 1e-13 * np.linalg.norm(Xn): return Xn, it + 1
        Xk = Xn
    return Xk, -1

def logf_complex(A):
    S, its = sign_newton(Hof(A)); D = 0.5 * (np.eye(n) + G5[:, None] * S)
    return 0.5 * np.linalg.slogdet(D)[1], its

def real_ops(A, greens=False):
    H = Hof(A); H = 0.5 * (H + H.conj().T)
    w, W = np.linalg.eigh(H); S = (W * np.sign(w)) @ W.conj().T
    D = 0.5 * (np.eye(n) + G5[:, None] * S)
    lf = 0.5 * np.linalg.slogdet(D)[1]
    out = dict(lf=lf, hgap=np.abs(w).min())
    if greens:
        v, Y = np.linalg.eigh(D.conj().T @ D); v = np.clip(v, 1e-300, None)
        out['vmin'] = v[0]
        C0 = Y.conj().T @ W; WP = W[Pidx, :].conj().T
        xg, wg = np.polynomial.legendre.leggauss(96); ph = 0.5 * np.pi * xg; wph = 0.5 * np.pi * wg
        g1 = []; g2 = []
        for p in ph:
            t = np.tan(p); Cm = C0 @ ((1 / (w - 1j * t))[:, None] * WP)
            M1 = Cm.conj().T @ ((v ** -0.5)[:, None] * Cm); M2 = Cm.conj().T @ ((v ** -1.0)[:, None] * Cm)
            g1.append(np.linalg.norm(M1, 2) / np.cos(p) ** 2); g2.append(np.trace(M2).real / np.cos(p) ** 2)
        out['G1'] = np.dot(wph, g1) / np.pi; out['G2'] = np.dot(wph, g2) / np.pi
    return out

def dist(A, Bm):  # geodesic distance on SU(2) = S^3
    c = 0.5 * np.trace(A @ Bm.conj().T).real
    return np.arccos(np.clip(c, -1, 1))

tag = f"{'x'.join(map(str, dims))} env={env} alpha={alpha} noise={noise} seed={seed} rF={rF} m={m} ndir={ndir} nc={nc} kappa0={kappa0}"
print(f"## sl.py {tag}  n={n}", flush=True)
t0 = time.time()
# real fibre grid
h = rF / m; pts = []
for a in itertools.product(range(-m, m + 1), repeat=3):
    z = h * np.array(a, float); r = np.linalg.norm(z)
    if r <= rF + 1e-15: pts.append((z, (np.sin(r) / r) ** 2 if r > 0 else 1.0))
lfs = []; wts = []; gaps = []
for z, hw in pts:
    o = real_ops(ex(z) @ U0); lfs.append(o['lf']); wts.append(hw); gaps.append(o['hgap'])
lfs = np.array(lfs); wts = np.array(wts) / np.sum(wts); gaps = np.array(gaps)
istar = int(np.argmax(lfs)); zstar = pts[istar][0]; Ustar = ex(zstar) @ U0; lm = lfs[istar]
print(f"grid h={h:.6f} nodes={len(pts)}  min|H| on grid={gaps.min():.4f}  log f range [{lfs.min():+.6f},{lm:+.6f}]  z*={np.round(zstar/h).astype(int).tolist()}  [t={time.time()-t0:.1f}s]", flush=True)
rel = np.exp(lfs - lm)
logPhi = -np.log(np.dot(wts, rel))
print(f"log Phi_unif = {logPhi:.6f}", flush=True)
for eta in [1e-1, 1e-2, 1e-3, 1e-4, 1e-6, 1e-8]:
    print(f"  sublevel: Haar fraction{{f < {eta:.0e} sup f}} = {np.dot(wts, rel < eta):.5f}", flush=True)
o = real_ops(Ustar, greens=True)
print(f"U*: log f={o['lf']:+.6f} v_min={o['vmin']:.4e} min|H|={o['hgap']:.4f} G1={o['G1']:.5e} G2={o['G2']:.5e}  [t={time.time()-t0:.1f}s]", flush=True)
g = o['hgap']
lc, itc = logf_complex(Ustar)
print(f"check Newton sign at U*: |log f_Newton - log f_eigh| = {abs(lc-o['lf']):.2e} (its={itc})", flush=True)
# directions in the gnomonic chart at U*
if ndir == 6: dirs = [np.eye(3)[k] * sgn for k in range(3) for sgn in (1, -1)]
else: dirs = [np.eye(3)[k] * sgn for k in range(3) for sgn in (1, -1)] + [np.array(c) / np.sqrt(3) for c in itertools.product((1, -1), repeat=3)]
# direction towards U_e^0 (if U* != U0)
if np.linalg.norm(zstar) > 0:
    q = U0 @ np.linalg.inv(Ustar)  # = cos w + i sin w th.sigma
    vec = np.array([np.trace(q @ sig[k]).imag / 2 for k in range(3)])
    if q[0, 0].real + q[1, 1].real < 0: vec = -vec
    dirs.append(vec / np.linalg.norm(vec)); tau0 = np.linalg.norm(vec) / (0.5 * (q[0, 0] + q[1, 1]).real)
else: tau0 = None

def Zof(th, tau): return (I2 + 1j * tau * (th[0] * s1 + th[1] * s2 + th[2] * s3)) @ Ustar

Bmax = 0.0; epsmax = 0.0; itmax = 0
for kdir, th in enumerate(dirs):
    lo, hi = 0.0, np.tan(2.5 * rF)
    for _ in range(60):
        mid = 0.5 * (lo + hi); A = Zof(th, mid); A = A / np.sqrt(np.linalg.det(A))
        if dist(A, U0) <= rF: lo = mid
        else: hi = mid
    rho = lo; Rad = kappa0 * rho
    if rho < 1e-12:
        print(f"dir {kdir:2d} th={np.round(th,3).tolist()} rho=0 (U* on the boundary, outward ray): B_th=0", flush=True); continue
    vals = []
    for k in range(nc):
        tau = Rad * np.exp(2j * np.pi * k / nc); A = Zof(th, tau)
        lv, its = logf_complex(A); vals.append(lv); itmax = max(itmax, its)
        epsmax = max(epsmax, np.linalg.norm(adj(A) - adj(Ustar), 2))
    vals = np.array(vals); Bth = vals.max() - o['lf']; Jen = vals.mean() - o['lf']; Bmax = max(Bmax, Bth)
    extra = ""
    if tau0 is not None and kdir == len(dirs) - 1:
        extra = f"  [direction to U_e^0: tau0={tau0:.5f}, Jensen lower bound for a zero of order q at tau0: q*log(R/tau0)={np.log(Rad/tau0):.4f}*q]"
    print(f"dir {kdir:2d} th={np.round(th,3).tolist()} rho={rho:.5f} R={Rad:.5f}: B_th={Bth:.5f}  Jensen mean={Jen:.5f}{extra}  [t={time.time()-t0:.1f}s]", flush=True)
from scipy.integrate import quad
J = quad(lambda t: 1.0 / (np.sqrt(g * g + t * t) - epsmax) ** 2, -np.inf, np.inf, limit=400)[0]
c1 = 3 * epsmax * g / (g - epsmax); c2 = epsmax ** 2 * J / (16 * np.pi)
print(f"B_e={Bmax:.5f}  eps*={epsmax:.5f} (g={g:.4f})  Newton its max={itmax}", flush=True)
print(f"Carleman bound c1*G1+c2*G2 = {c1:.4f}*{o['G1']:.4e} + {c2:.4f}*{o['G2']:.4e} = {c1*o['G1']+c2*o['G2']:.5f}  >= B_e: {c1*o['G1']+c2*o['G2'] >= Bmax}", flush=True)
for kap in [2.0, 3.0, 4.0]:
    if kappa0 / kap <= 1: continue
    hh = (kappa0 / kap + 1) / (kappa0 / kap - 1)
    a1 = hh + np.log(48 * kappa0 * (1 - 1 / kap) / np.cos(rF * 2) ** 4) / np.log(kap)
    print(f"Theorem A (s_F=1, kappa={kap}): log Phi_unif <= log 8 + {a1:.4f}*B_e = {np.log(8)+a1*Bmax:.4f}   (observed {logPhi:.4f})", flush=True)
print(f"[t={time.time()-t0:.1f}s]", flush=True)
