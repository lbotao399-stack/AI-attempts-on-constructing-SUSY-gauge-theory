# Locality bound for the single-link Bernstein index B_e (bernstein_locality.md, Lemma L).
# Kernel: Wilson r=1, mass -1, H = G5 X, D = (1 + G5 sign H)/2, antiperiodic spin in the last direction,
# adjoint SU(2) colour; link e = (origin, mu_e) (mu_e = 1 in 4D, 0 in 2D); fibre = round ball |z| <= rF about U_e^0.
# Complex link Z: R = Ad Z (holomorphic), backward hop R^T; sign(H(Z)) by scaled Newton iteration.
# Usage: python3 loc.py DIMS env noise seed rF m ndir nc kappa0
import os, sys, time, itertools
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np, warnings
warnings.filterwarnings("ignore")
from scipy.integrate import quad

dims = tuple(int(a) for a in sys.argv[1].split(','))
env = sys.argv[2]; noise = float(sys.argv[3]); seed = int(sys.argv[4])
rF = float(sys.argv[5]); mgrid = int(sys.argv[6]); ndir = int(sys.argv[7]); nc = int(sys.argv[8]); kappa0 = float(sys.argv[9])
d = len(dims); rng = np.random.default_rng(seed)
p1 = np.array([[0, 1], [1, 0]], complex); p2 = np.array([[0, -1j], [1j, 0]]); p3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex); pauli = [p1, p2, p3]
if d == 4:
    Z2 = np.zeros((2, 2))
    gam = [np.block([[Z2, -1j * pauli[k]], [1j * pauli[k], Z2]]) for k in range(3)] + [np.block([[Z2, I2], [I2, Z2]])]
    g5 = gam[0] @ gam[1] @ gam[2] @ gam[3]
    rank_delta = 12
else:
    gam = [p1, p2]; g5 = p3.copy()
    rank_delta = 6
ns = gam[0].shape[0]
sites = list(itertools.product(*[range(a) for a in dims])); sidx = {s: i for i, s in enumerate(sites)}
V = len(sites); bs = 3 * ns; n = bs * V
g5d = np.tile(np.diag(g5).real, 3 * V)

def expsu2(c):
    th = np.linalg.norm(c)
    if th == 0: return I2.copy()
    u = c / th; return np.cos(th) * I2 + 1j * np.sin(th) * (u[0] * p1 + u[1] * p2 + u[2] * p3)

def Ad(A):  # holomorphic adjoint, A in GL(2,C): R_ab = tr(s_a A s_b A^-1)/2
    Ai = np.linalg.inv(A)
    return np.array([[0.5 * np.trace(pauli[a] @ A @ pauli[b] @ Ai) for b in range(3)] for a in range(3)])

U = {}
for s in sites:
    for mu in range(d):
        L = I2.copy()
        if env == "j5" and mu == d - 1 and s[d - 1] == dims[d - 1] - 1: L = 1j * p1
        if noise > 0: L = expsu2(noise * rng.standard_normal(3)) @ L
        U[(s, mu)] = L

def blocks(s, mu, R):
    t = list(s); t[mu] += 1; sg = 1.0
    if t[mu] == dims[mu]:
        t[mu] = 0
        if mu == d - 1: sg = -1.0
    E = np.eye(ns)
    return sidx[s], sidx[tuple(t)], -sg * np.kron(R, (E - gam[mu]) / 2), -sg * np.kron(R.T, (E + gam[mu]) / 2)

X0 = np.zeros((n, n), complex)
for s in sites:
    i = sidx[s]; X0[bs * i:bs * i + bs, bs * i:bs * i + bs] += (d - 1) * np.eye(bs)
    for mu in range(d):
        i, j, Fw, Bw = blocks(s, mu, Ad(U[(s, mu)]).real)
        X0[bs * i:bs * i + bs, bs * j:bs * j + bs] += Fw; X0[bs * j:bs * j + bs, bs * i:bs * i + bs] += Bw
es = tuple([0] * d); emu = 1 if d == 4 else 0
Ue0 = U[(es, emu)].copy()
ie, je, Fe0, Be0 = blocks(es, emu, Ad(Ue0).real)
Pidx = np.r_[bs * ie:bs * ie + bs, bs * je:bs * je + bs]

def Hof(A):
    i, j, Fw, Bw = blocks(es, emu, Ad(A))
    X = X0.copy(); X[bs * i:bs * i + bs, bs * j:bs * j + bs] += Fw - Fe0; X[bs * j:bs * j + bs, bs * i:bs * i + bs] += Bw - Be0
    return g5d[:, None] * X

def sgn_newton(H):
    Xk = H.copy()
    for it in range(80):
        Xi = np.linalg.inv(Xk)
        c = np.sqrt(np.linalg.norm(Xi) / np.linalg.norm(Xk)) if it < 8 else 1.0
        Xn = 0.5 * (c * Xk + Xi / c)
        if np.linalg.norm(Xn - Xk) <= 1e-13 * np.linalg.norm(Xn): return Xn
        Xk = Xn
    raise RuntimeError("Newton sign did not converge")

def D_of(A, hermitian):
    H = Hof(A)
    if hermitian:
        H = 0.5 * (H + H.conj().T); w, W = np.linalg.eigh(H); S = (W * np.sign(w)) @ W.conj().T
        return 0.5 * (np.eye(n) + g5d[:, None] * S), w, W
    return 0.5 * (np.eye(n) + g5d[:, None] * sgn_newton(H)), None, None

def logf(D): return 0.5 * np.linalg.slogdet(D)[1]

def geod(A, B):
    return np.arccos(np.clip(0.5 * np.trace(A @ B.conj().T).real, -1, 1))

t0 = time.time()
print(f"## loc.py {'x'.join(map(str, dims))} env={env} noise={noise} seed={seed} rF={rF} m={mgrid} ndir={ndir} nc={nc} kappa0={kappa0} n={n}", flush=True)
# --- maximiser U* on the grid of the round fibre
h = rF / mgrid; best = None
for a in itertools.product(range(-mgrid, mgrid + 1), repeat=3):
    z = h * np.array(a, float)
    if np.linalg.norm(z) > rF + 1e-15: continue
    D, _, _ = D_of(expsu2(z) @ Ue0, True); lf = logf(D)
    if best is None or lf > best[0] + 1e-12: best = (lf, z)
lm, zs = best; Us = expsu2(zs) @ Ue0
D0, w, W = D_of(Us, True)
g = np.abs(w).min()
print(f"U*: z*/h={np.round(zs / h).astype(int).tolist()} log f(U*)={lm:+.6f} gap g=min|H(U*)|={g:.6f}  [t={time.time()-t0:.1f}s]", flush=True)
# --- spectral data of D0 (normal): D0*D0 = Y diag(v) Y*
v, Y = np.linalg.eigh(D0.conj().T @ D0); v = np.clip(v, 1e-300, None); sig = np.sqrt(v)
Om = (Y.conj().T @ D0 @ Y) / sig[None, :]  # Y* Omega Y (block diagonal, unitary)
# clusters (eigenspaces of |D0|)
cl = [[0]]
for j in range(1, n):
    if abs(sig[j] - sig[cl[-1][0]]) <= 1e-5 * max(sig[j], 1e-30) + 1e-14: cl[-1].append(j)
    else: cl.append([j])
mult = sorted(set(len(c) for c in cl))
print(f"|D0| eigenspaces: {len(cl)} clusters, multiplicities {mult}; sigma_min={sig[0]:.4e}  ||Om*Om-1||={np.linalg.norm(Om.conj().T @ Om - np.eye(n)):.1e}", flush=True)
# --- Q_e = (1/pi) int G_t P_e G_t^* dt in the H eigenbasis; W_j = <y_j, Q_e y_j>
WP = W[Pidx, :].conj().T                    # n x |P_e|  (W* P_e)
A = WP @ WP.conj().T                        # W* P_e W
sg = np.sign(w); aw = np.abs(w)
K = A * ((sg[:, None] == sg[None, :]) * 2.0 / (aw[:, None] + aw[None, :]))
C0 = Y.conj().T @ W                         # Y* W
Wj = np.einsum('ja,ja->j', C0 @ K, C0.conj()).real
print(f"check tr Q_e = tr(P_e|H|^-1): {Wj.sum():.6f} vs {np.sum(np.abs(WP)**2 / aw[:, None]):.6f}  (<= {len(Pidx)}/g = {len(Pidx)/g:.3f})", flush=True)
# --- G_1(U*) by quadrature (t = tan phi)
xg, wg = np.polynomial.legendre.leggauss(128); ph = 0.5 * np.pi * xg; wph = 0.5 * np.pi * wg
G1 = 0.0
for p, wq in zip(ph, wph):
    t = np.tan(p); Cm = C0 @ ((1 / (w - 1j * t))[:, None] * WP)
    M1 = Cm.conj().T @ ((v ** -0.5)[:, None] * Cm)
    G1 += wq * np.linalg.norm(M1, 2) / np.cos(p) ** 2
G1 /= np.pi
Wsig = np.array([Wj[c].sum() for c in cl]); ssig = np.array([sig[c[0]] for c in cl]); dsig = np.array([len(c) for c in cl])
ratio = Wsig / ssig
print(f"G1(U*)={G1:.5e}  sum_sigma W/sigma={ratio.sum():.5e}  (>= G1)", flush=True)
# --- exponential locality of W: W_sigma <= (J(b)/pi) m_sigma^(alpha), m = tr(E_sigma e^{-2 alpha phi})
L1 = lambda x, y: sum(min(abs(a - b), D_ - abs(a - b)) for a, b, D_ in zip(x, y, dims))
xe = sites[ie]; xe2 = sites[je]
phi = np.array([min(L1(s, xe), L1(s, xe2)) for s in sites], float)
mass = (np.abs(Y) ** 2).reshape(V, bs, n).sum(axis=1)  # site masses of eigenvectors
for bfrac in [0.25, 0.5]:
    b = bfrac * g; alpha = np.log(1 + b / d)
    J = quad(lambda t: 1.0 / (np.sqrt(g * g + t * t) - b) ** 2, -np.inf, np.inf, limit=400)[0]
    mj = (np.exp(-2 * alpha * phi)[:, None] * mass).sum(axis=0)
    msig = np.array([mj[c].sum() for c in cl])
    q = Wsig / ((J / np.pi) * msig)
    print(f"locality b={bfrac}g alpha={alpha:.4f} J(b)/pi={J/np.pi:.4f}: max_sigma W/((J/pi)m^alpha)={q.max():.4f} (<=1 required)", flush=True)
    if bfrac == 0.5: msig_half = msig; Jh = J
# --- complex circles: B_e and the intermediate inequalities
x = kappa0 * np.tan(2 * np.arcsin(1 / 120.)); eps_th = 2 * x / (1 - x)
if ndir == 6: dirs = [np.eye(3)[k] * s_ for k in range(3) for s_ in (1, -1)]
else: dirs = [np.eye(3)[k] * s_ for k in range(3) for s_ in (1, -1)] + [np.array(c) / np.sqrt(3) for c in itertools.product((1, -1), repeat=3)]
if np.linalg.norm(zs) > 0:
    q_ = Ue0 @ np.linalg.inv(Us); vec = np.array([np.trace(q_ @ pauli[k]).imag / 2 for k in range(3)])
    if (q_[0, 0] + q_[1, 1]).real < 0: vec = -vec
    vec = vec / np.linalg.norm(vec)
    if min(np.linalg.norm(vec - d_) for d_ in dirs) > 1e-9: dirs.append(vec)
def Zof(th, tau): return (I2 + 1j * tau * (th[0] * p1 + th[1] * p2 + th[2] * p3)) @ Us
Be = 0.0; epsm = 0.0; Ymax = 0.0; worst = []; top = None
for kd, th in enumerate(dirs):
    lo, hi = 0.0, np.tan(2.5 * rF)
    for _ in range(60):
        mid = 0.5 * (lo + hi); A_ = Zof(th, mid); A_ = A_ / np.sqrt(np.linalg.det(A_))
        if geod(A_, Ue0) <= rF: lo = mid
        else: hi = mid
    rho = lo
    if rho < 1e-12: continue
    Rad = kappa0 * rho; Bth = -np.inf
    for kc in range(nc):
        Z = Zof(th, Rad * np.exp(2j * np.pi * kc / nc))
        epsm = max(epsm, np.linalg.norm(Ad(Z) - Ad(Us), 2))
        DZ, _, _ = D_of(Z, False); lz = logf(DZ) - lm; Bth = max(Bth, lz)
        Yt = (v ** -0.25)[:, None] * (Om.conj().T @ (Y.conj().T @ (DZ - D0) @ Y)) * (v ** -0.25)[None, :]
        sv = np.linalg.svd(Yt, compute_uv=False)
        exact = 0.5 * np.linalg.slogdet(np.eye(n) + Yt)[1]
        weyl = 0.5 * np.sum(np.log1p(sv))
        Ymax = max(Ymax, sv[0])
        worst.append((lz, exact, weyl))
        if top is None or lz > top[0]: top = (lz, exact, weyl, sv[0], Yt, kd, kc)
        del Yt, DZ
    Be = max(Be, Bth)
    print(f"dir {kd:2d} rho={rho:.5f} R={Rad:.5f}: B_th={Bth:.5f}  [t={time.time()-t0:.1f}s]", flush=True)
print(f"B_e={Be:.5f}  eps(measured)={epsm:.5f}  eps*(theory, kappa0)={eps_th:.5f}  max_tau||Y_tau||={Ymax:.4f}", flush=True)
dev = max(abs(a - b) for a, b, _ in worst); wv = max(b - c for _, b, c in worst)
print(f"check log|g/m| = (1/2)log|det(1+Y)|: max dev {dev:.2e};  (1/2)log|det(1+Y)| - (1/2)sum log(1+s_j(Y)) <= {wv:.2e} (<=0 required)", flush=True)
# --- Lemma L, evaluated (eps* = theory; g = gap at U*)
for lab, eps in [("theory", eps_th), ("measured", epsm)]:
    cg = eps * g / (g - eps); Lam = np.log1p(0.5 * cg * G1)
    lin = (rank_delta / 4) * cg * ratio
    sat = dsig * Lam
    Sset = lin > sat
    bound = np.minimum(sat, lin).sum()
    Ne = dsig[Sset].sum() / 4
    lin_loc = (rank_delta / 4) * cg * (Jh / np.pi) * msig_half / ssig
    bound_loc = np.minimum(sat, lin_loc).sum(); Ne_loc = dsig[lin_loc > sat].sum() / 4
    print(f"[{lab}] eps={eps:.5f} c_g={cg:.5f} ||Y||<= c_g G1/2 = {0.5*cg*G1:.3f} Lambda={Lam:.4f}", flush=True)
    print(f"[{lab}]   Lemma L: B_e <= sum_sigma min(dim*Lambda, {rank_delta/4:g} c_g W/sigma) = {bound:.4f}  [N_e={Ne:g} quartet-equivalents saturated; saturated part {np.minimum(sat,lin)[Sset].sum():.4f}, linear rest {lin[~Sset].sum():.4f}]", flush=True)
    print(f"[{lab}]   Lemma L with W -> (J/pi) m^alpha (b=g/2): bound {bound_loc:.4f}  [N_e^loc={Ne_loc:g}]", flush=True)
    if lab == "theory":
        # intermediate step at the worst circle point: r log(1+||Y||) + (1/2)||Q'YQ'||_1 with the actual Y
        lz, exact, weyl, s0, Yt, kd, kc = top
        idxS = np.concatenate([np.array(c) for c, s_ in zip(cl, Sset) if s_]) if Sset.any() else np.array([], int)
        mask = np.ones(n, bool); mask[idxS] = False
        tn = np.linalg.svd(Yt[np.ix_(mask, mask)], compute_uv=False).sum()
        mid_ = len(idxS) * np.log1p(s0) + 0.5 * tn
        print(f"[{lab}]   worst point (dir {kd}, k={kc}): log|g/m|={lz:.4f} <= (1/2)sum log(1+s_j)={weyl:.4f} <= r log(1+||Y||)+(1/2)||Q'YQ'||_1 = {len(idxS)}*{np.log1p(s0):.4f}+{0.5*tn:.4f} = {mid_:.4f}", flush=True)
# smallest clusters
o = np.argsort(ssig)[:6]
print("lowest |D0| eigenspaces: " + "; ".join(f"sigma={ssig[i]:.3e} dim={dsig[i]} W={Wsig[i]:.3e} W/sigma={ratio[i]:.3f} m^a={msig_half[i]:.3e}" for i in o), flush=True)
print(f"[t={time.time()-t0:.1f}s]", flush=True)
