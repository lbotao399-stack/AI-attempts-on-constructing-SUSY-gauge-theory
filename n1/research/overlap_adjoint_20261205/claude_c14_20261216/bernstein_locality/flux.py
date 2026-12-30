# Abelian-flux environments for the SU(2) adjoint overlap (bernstein_locality.md, Section 3).
# Kernel as loc.py: Wilson r=1, mass -1, H = chir X, D = (1 + chir sign H)/2, antiperiodic spin in the last direction.
# Field: U_1(x) = exp(i a_1 sigma_3), U_2(x) = exp(i a_2 sigma_3) with uniform flux 2 pi n through the (1,2) torus:
#   a_1(x) = -2 pi n x_2 / N^2,  a_2(x) = 2 pi n x_1 / N  on x_2 = N-1 (else 0);  U_3 = 1;  U_4 = i sigma_3 on x_4 = T-1 (else 1).
# Modes:
#   python3 flux.py 2d N q n           2D U(1) charge-q overlap on N x N (periodic), uniform flux n: index, kernel, chirality
#   python3 flux.py 4d L1,L2,L3,L4 n s1,s2,..   4D SU(2) adjoint: kernel, index, block check; one-link fibre U_e = exp(i z.sigma) U_e^0,
#   [emu] [amp]                                 non-uniform flux: a_mu += amp*r_mu(x1,x2), r ~ N(0,1) (seed 7); z = s*u (u generic unit vector) and z = s*e_3, e = (origin, direction emu+1), emu default 0
import os, sys, time, itertools
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np, warnings
import scipy.linalg as sla
warnings.filterwarnings("ignore")
t0 = time.time()
p1 = np.array([[0, 1], [1, 0]], complex); p2 = np.array([[0, -1j], [1j, 0]]); p3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex); pauli = [p1, p2, p3]
TOL = 1e-11  # kernel threshold on eigenvalues of D*D

AMP = 0.0; RND = None
def afield(x1, x2, N, n):
    b1 = -2 * np.pi * n * x2 / N ** 2; b2 = (2 * np.pi * n * x1 / N if x2 == N - 1 else 0.0)
    if AMP > 0: b1 += AMP * RND[0][x1 % N, x2 % N]; b2 += AMP * RND[1][x1 % N, x2 % N]
    return b1, b2

def overlap_data(X, chir, vectors=True):
    # X is overwritten. Peak about three n x n complex arrays.
    X *= chir[:, None]; X += X.conj().T; X *= 0.5               # H = (chir X + h.c.)/2 (= chir X)
    w, W = sla.eigh(X, overwrite_a=True, check_finite=False); del X
    T = W * np.sign(w); S = T @ W.conj().T; del T, W
    S *= chir[:, None]; A = S + S.conj().T; del S                # {chir, S}
    A *= 0.25; A[np.diag_indices_from(A)] += 0.5                 # D*D = 1/2 + {chir,S}/4
    if vectors:
        v, Y = sla.eigh(A, overwrite_a=True, check_finite=False); return w, v, Y
    v = sla.eigh(A, overwrite_a=True, check_finite=False, eigvals_only=True); return w, v, None

mode = sys.argv[1]
if mode == "2d":
    N = int(sys.argv[2]); q = int(sys.argv[3]); nf = int(sys.argv[4])
    g = [p1, p2]; chir2 = np.diag(p3).real
    V = N * N; n = 2 * V; X = np.zeros((n, n), complex)
    idx = lambda x1, x2: (x1 % N) * N + (x2 % N)
    for x1 in range(N):
        for x2 in range(N):
            i = idx(x1, x2); X[2 * i:2 * i + 2, 2 * i:2 * i + 2] += np.eye(2)
            a = afield(x1, x2, N, nf)
            for mu, (y1, y2) in enumerate([(x1 + 1, x2), (x1, x2 + 1)]):
                j = idx(y1, y2); ph = np.exp(1j * q * a[mu])
                X[2 * i:2 * i + 2, 2 * j:2 * j + 2] += -0.5 * (np.eye(2) - g[mu]) * ph
                X[2 * j:2 * j + 2, 2 * i:2 * i + 2] += -0.5 * (np.eye(2) + g[mu]) * np.conj(ph)
    chir = np.tile(chir2, V)
    F = []
    for x1 in range(N):
        for x2 in range(N):
            f = afield(x1, x2, N, nf)[0] + afield((x1 + 1) % N, x2, N, nf)[1] - afield(x1, (x2 + 1) % N, N, nf)[0] - afield(x1, x2, N, nf)[1]
            F.append((f + np.pi) % (2 * np.pi) - np.pi)
    F = np.array(F)
    w, v, Y = overlap_data(X, chir)
    ind = -0.5 * np.sum(np.sign(w))
    ker = Y[:, v < TOL]; ch = np.linalg.eigvalsh(ker.conj().T @ (chir[:, None] * ker))  # chirality on the kernel
    print(f"## flux.py 2d N={N} q={q} n={nf}: plaquette angle (charge 1) min/max {F.min():.6f}/{F.max():.6f} = 2 pi n/N^2 = {2*np.pi*nf/N**2:.6f};"
          f" SU(2) chord 2 sin(|F|/2) = {2*np.sin(abs(F).max()/2):.6f} (admitted iff < 1/120 = {1/120:.6f})", flush=True)
    print(f"min|H| = {np.abs(w).min():.5f}; index n_+ - n_- = -tr sign(H)/2 = {ind:+.0f}; dim ker D = {ker.shape[1]} (v<{TOL:g}); chiralities of kernel: {np.round(ch).astype(int).tolist()}; next v = {v[v >= TOL][:2]}  [t={time.time()-t0:.1f}s]", flush=True)
    sys.exit(0)

# ---------------- 4D
dims = tuple(int(a) for a in sys.argv[2].split(',')); nf = int(sys.argv[3]); slist = [float(a) for a in sys.argv[4].split(',')] if len(sys.argv) > 4 else []
emu = int(sys.argv[5]) if len(sys.argv) > 5 else 0
AMP = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
RND = np.random.default_rng(7).standard_normal((2, dims[0], dims[0]))
N1, N2, L3, T = dims; assert N1 == N2; N = N1
Z2 = np.zeros((2, 2))
gam = [np.block([[Z2, -1j * pauli[k]], [1j * pauli[k], Z2]]) for k in range(3)] + [np.block([[Z2, I2], [I2, Z2]])]
g5 = gam[0] @ gam[1] @ gam[2] @ gam[3]
sites = list(itertools.product(*[range(a) for a in dims])); sidx = {s: i for i, s in enumerate(sites)}
V = len(sites); bs = 12; n = bs * V
chir = np.tile(np.diag(g5).real, 3 * V)

def ex(c):
    th = np.linalg.norm(c)
    if th == 0: return I2.copy()
    u = c / th; return np.cos(th) * I2 + 1j * np.sin(th) * (u[0] * p1 + u[1] * p2 + u[2] * p3)

def Ad(A):
    Ai = np.linalg.inv(A)
    return np.array([[0.5 * np.trace(pauli[a] @ A @ pauli[b] @ Ai) for b in range(3)] for a in range(3)]).real

U = {}
for s in sites:
    a = afield(s[0], s[1], N, nf)
    U[(s, 0)] = ex(np.array([0, 0, a[0]])); U[(s, 1)] = ex(np.array([0, 0, a[1]]))
    U[(s, 2)] = I2.copy(); U[(s, 3)] = 1j * p3 if s[3] == T - 1 else I2.copy()
chord = 0.0
for s in sites:
    for mu, nu in itertools.combinations(range(4), 2):
        sm = list(s); sm[mu] = (sm[mu] + 1) % dims[mu]; sn = list(s); sn[nu] = (sn[nu] + 1) % dims[nu]
        P = U[(s, mu)] @ U[(tuple(sm), nu)] @ np.linalg.inv(U[(tuple(sn), mu)]) @ np.linalg.inv(U[(s, nu)])
        chord = max(chord, np.linalg.norm(np.eye(2) - P, 2))

def build(Ue):
    X = np.zeros((n, n), complex)
    for s in sites:
        i = sidx[s]; X[bs * i:bs * i + bs, bs * i:bs * i + bs] += 3 * np.eye(bs)
        for mu in range(4):
            t = list(s); t[mu] += 1; sg = 1.0
            if t[mu] == dims[mu]:
                t[mu] = 0
                if mu == 3: sg = -1.0
            j = sidx[tuple(t)]
            L = Ue if (s == (0, 0, 0, 0) and mu == emu) else U[(s, mu)]
            R = Ad(L)
            X[bs * i:bs * i + bs, bs * j:bs * j + bs] += -sg * np.kron(R, (np.eye(4) - gam[mu]) / 2)
            X[bs * j:bs * j + bs, bs * i:bs * i + bs] += -sg * np.kron(R.T, (np.eye(4) + gam[mu]) / 2)
    return X

print(f"## flux.py 4d dims={dims} n={nf} s={slist} link e = (origin, direction {emu+1}) amp={AMP}  dim={n}; max SU(2) plaquette chord = {chord:.6f} (2 sin(pi n/N^2) = {2*np.sin(np.pi*nf/N**2):.6f}; admitted iff < {1/120:.6f})", flush=True)
Ue0 = U[((0, 0, 0, 0), emu)].copy()
w, v, Y = overlap_data(build(Ue0), chir)
ker = Y[:, v < TOL]; ch = np.linalg.eigvalsh(ker.conj().T @ (chir[:, None] * ker))  # chirality on the kernel
print(f"U_e^0: min|H| = {np.abs(w).min():.5f}; index n_+ - n_- = -tr sign(H)/2 = {-0.5*np.sum(np.sign(w)):+.0f}; dim ker D = {ker.shape[1]} = 4k, k = {ker.shape[1]/4:g};"
      f" chirality counts (+,-) = ({int(np.sum(ch > 0.5))},{int(np.sum(ch < -0.5))}); next v = {v[v >= TOL][0]:.4e}  [t={time.time()-t0:.1f}s]", flush=True)
# colour content of the kernel: weight on e_3 (neutral) vs e_1,e_2 (charge +-2); p34 = 0 content
cw = (np.abs(ker) ** 2).reshape(V, 3, 4, -1).sum(axis=(0, 2, 3))
kr = ker.reshape(N, N, L3, T, bs, -1)
p0 = np.abs(kr.sum(axis=(2, 3)) / np.sqrt(L3 * T)) ** 2
print(f"kernel colour weights (e1,e2,e3) = {np.round(cw, 6).tolist()}; weight in the (x3,x4)-constant sector = {p0.sum():.6f} of {ker.shape[1]}", flush=True)
del Y, ker, kr
u = np.array([0.6, 0.48, 0.64]); u = u / np.linalg.norm(u)
k0 = int(np.sum(v < TOL)) // 4
for s_ in slist:
    for lab, dirv in [("generic", u), ("e3", np.array([0, 0, 1.0]))]:
        Ue = ex(s_ * dirv) @ Ue0
        w2, v2, _ = overlap_data(build(Ue), chir, vectors=False)
        low = np.sort(v2)[:4 * k0 + 4]
        lf_low = np.sum(np.log(np.maximum(low[:4 * k0], 1e-300))) / 4
        print(f"fibre z = {s_:g}*{lab}: min|H| = {np.abs(w2).min():.5f}; dim ker = {int(np.sum(v2 < TOL))}; lowest 4k+4 eigenvalues of D*D: "
              + " ".join(f"{x:.3e}" for x in low[::4]) + f" (every 4th);  sum_{{4k lowest}} log v /4 = {lf_low:.4f}  [t={time.time()-t0:.1f}s]", flush=True)
print(f"[t={time.time()-t0:.1f}s]", flush=True)
