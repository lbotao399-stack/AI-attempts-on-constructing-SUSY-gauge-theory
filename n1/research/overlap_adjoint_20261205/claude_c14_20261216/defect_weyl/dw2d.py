# 2D U(1) charge-1 toy for defect_weyl.md: Wilson kernel H = s3 (D_W - 1), rho = 1, overlap D = (1 + s3 sgnH)/2, sgn0 := +1.
# periodic links; fermion seam sign (antiperiodic) in direction 2 applied in hopping only.
# usage: dw2d.py L model amp seed     models: free, flux:m, noise (iid angles amp), smooth (filtered noise amp), patch:r (iid uniform angles in r x r box + smooth amp), lump:m:r (flux 2pi m uniform on r x r box + smooth amp)
import sys, numpy as np, functools
print = functools.partial(print, flush=True)
L = int(sys.argv[1]); model = sys.argv[2]; amp = float(sys.argv[3]); seed = int(sys.argv[4])
rng = np.random.default_rng(seed); d = 2; V = L * L; n = 2
X1, X2 = np.meshgrid(np.arange(L), np.arange(L), indexing='ij')
def smooth_noise(a):
    th = rng.standard_normal((2, L, L)); k = np.fft.fftfreq(L) * 2 * np.pi
    K1, K2 = np.meshgrid(k, k, indexing='ij'); f = np.exp(-(4 * np.sin(K1 / 2) ** 2 + 4 * np.sin(K2 / 2) ** 2) * 4.0)
    th = np.real(np.fft.ifft2(np.fft.fft2(th) * f)); th *= a / max(th.std(), 1e-300); return th
A = np.zeros((2, L, L))
if model == 'free': pass
elif model.startswith('flux') or model.startswith('lump'):
    # plaquette flux profile f, total 2 pi m: flux:m uniform; lump:m:r uniform on r x r box
    parts = model.split(':'); m = int(parts[1]); f = np.zeros((L, L))
    if parts[0] == 'flux': f[:] = 2 * np.pi * m / V
    else:
        r = int(parts[2]); c = L // 2 - r // 2; f[c:c + r, c:c + r] = 2 * np.pi * m / r ** 2
    A[0] = -np.concatenate([np.zeros((L, 1)), np.cumsum(f, 1)[:, :-1]], 1)
    cc = f.sum(1); A[1][:, L - 1] = np.concatenate([[0.], np.cumsum(cc)[:-1]])
    if amp > 0: A += smooth_noise(amp)
elif model == 'noise': A = rng.uniform(-amp, amp, (2, L, L))
elif model == 'smooth': A = smooth_noise(amp)
elif model.startswith('patch'):
    r = int(model.split(':')[1]); A = smooth_noise(amp) if amp > 0 else A
    c = L // 2 - r // 2; A[:, c:c + r, c:c + r] = rng.uniform(-np.pi, np.pi, (2, r, r))
else: raise ValueError(model)
U = np.exp(1j * A)
G = rng.uniform(0, 2 * np.pi, (L, L)); U = np.exp(1j * G)[None] * U * np.stack([np.exp(-1j * np.roll(G, -1, 0)), np.exp(-1j * np.roll(G, -1, 1))])
idx = (X1 * L + X2).ravel()
def T(mu):
    M = np.zeros((V, V), complex); sh = [np.roll(X1, -1, 0), X1][mu], [X2, np.roll(X2, -1, 1)][mu]
    j = (sh[0] * L + sh[1]).ravel(); ph = U[mu].ravel().copy()
    if mu == 1: ph = ph * np.where(X2.ravel() == L - 1, -1.0, 1.0)
    M[idx, j] = ph; return M
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]], complex); s3 = np.diag([1., -1.]).astype(complex); I2 = np.eye(2)
g = [s1, s2]; Ts = [T(0), T(1)]
H0 = (d - 1) * np.eye(V * n, dtype=complex)
Lap = np.zeros((V * n, V * n), complex)
for mu in range(d):
    H0 -= np.kron(Ts[mu], (I2 - g[mu]) / 2) + np.kron(Ts[mu].conj().T, (I2 + g[mu]) / 2)
    Lap += np.kron(np.eye(V) - (Ts[mu] + Ts[mu].conj().T) / 2, I2)
Ch = np.kron(np.eye(V), s3); H = Ch @ H0; H = (H + H.conj().T) / 2
e, v = np.linalg.eigh(H); sg = np.where(e >= 0, 1.0, -1.0)
Sgn = (v * sg) @ v.conj().T; S = (v * np.abs(e)) @ v.conj().T; Sm = (v * (1 + np.abs(e)) ** -0.5) @ v.conj().T
D = 0.5 * (np.eye(V * n) + Ch @ Sgn); Xo = Ch @ S @ Ch
# plaquettes (gauge links only, no seam sign)
P = U[0] * np.roll(U[1], -1, 0) * np.conj(np.roll(U[0], -1, 1)) * np.conj(U[1])
om = np.abs(1 - P); w = om + np.roll(om, 1, 0) + np.roll(om, 1, 1) + np.roll(np.roll(om, 1, 0), 1, 1)
wv = np.repeat(w.ravel(), n)
idres = np.abs(Lap - (2 * D @ S @ D.conj().T + np.eye(V * n) - (S + Xo) / 2)).max()
hjl = np.linalg.eigvalsh(S @ S - np.eye(V * n) + 3 * np.diag(wv)).min()
DD = D.conj().T @ D; ed, vd = np.linalg.eigh((DD + DD.conj().T) / 2); ed = np.clip(ed, 0, None)
eL = np.linalg.eigvalsh(Lap)
nS = np.abs(e).max(); cd = 2 * nS
print('L=%d model=%s amp=%g seed=%d  maxplaq=%.3f  mean w=%.4f  max w=%.3f  |S|=%.4f (<=2d-1=3)  N(|H|<2^-1/2)=%d  ind=%d' % (
    L, model, amp, seed, om.max(), w.mean(), w.max(), nS, (np.abs(e) < 2 ** -0.5).sum(), int(round(np.trace(Ch @ (np.eye(V * n) - D)).real))))
print('identity L = 2DSD* + 1 - (S+X)/2: max residual %.2e;  lambda_min(S^2 - 1 + 3W) = %.4f' % (idres, hjl))
c_d = 2 * (2 * d - 1)
def NL(lam): return int((eL <= lam + 1e-12).sum())
def diam(mu):  # e n prod (2 + L sqrt(pi mu)/4) with min L, for -Delta threshold mu
    return np.e * n * min(L, 2 + L * np.sqrt(np.pi * mu) / 4) ** 2
print('   s     k_s | kappa=s^2: NL  2n|Y|  bound  diam | kappa=10s^2: NL 2n|Y| bound | best kappa: bound (kappa) | KyFan(kappa=0.5): NL(c s^2+lam)+2n|Y|+A/lam, lam=c s^2 | opchk')
for s in [0.02, 0.05, 0.1, 0.15, 0.2, 0.3]:
    ks = int((ed <= s * s + 1e-12).sum()); row = []
    for th in [1.0, 10.0]:
        kap = th * s * s; Y = (3 * w > kap); nY = 2 * n * Y.sum(); nl = NL(c_d * s * s + kap)
        row.append((nl, nY, nl + nY, diam(2 * (c_d * s * s + kap))))
    best = None
    for kap in np.concatenate([np.geomspace(1e-4, 10, 60), 3 * np.unique(w) + 1e-12]):
        b = NL(c_d * s * s + kap) + 2 * n * (3 * w > kap).sum()
        if best is None or b < best[0]: best = (b, kap)
    # Ky Fan with fixed defect threshold kappa0 = 0.5
    Y = (3 * w > 0.5); Wc = np.repeat(np.where(Y, 0, w).ravel(), n); Pi = vd[:, ed <= s * s + 1e-12]
    Gm = 3 * Sm @ np.diag(Wc) @ Sm; A_ = np.real(np.trace(Pi.conj().T @ Gm @ Pi)); lam = c_d * s * s
    kf = NL(c_d * s * s + lam) + 2 * n * Y.sum() + A_ / lam
    # operator check: L <= c_d D*D + (G + ChGCh)/2 + F at kappa = s^2
    kap = s * s; Y2 = (3 * w > kap); Wc2 = np.repeat(np.where(Y2, 0, w).ravel(), n); WY2 = np.repeat(np.where(Y2, w, 0).ravel(), n)
    G2 = 3 * Sm @ np.diag(Wc2) @ Sm; F2 = 3 * Sm @ np.diag(WY2) @ Sm
    R = c_d * DD + (G2 + Ch @ G2 @ Ch) / 2 + (F2 + Ch @ F2 @ Ch) / 2 - Lap
    opm = np.linalg.eigvalsh((R + R.conj().T) / 2).min()
    print('%5.2f %6d | %5d %5d %6d %8.1f | %5d %5d %6d | %6d (%.3g) | %8.1f (A=%.3g) | %.2e' % (
        s, ks, *row[0], *row[1][:3], best[0], best[1], kf, A_, opm))
