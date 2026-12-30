# lemma_G_components.md, Theorem 2.3 check (Author: Claude Opus 5.5).
# Explicit path from the abelian 12-flux field (bernstein_locality.md Sec. 3.2, seam i sigma_3 on x_4 = T-1) to the identity:
#   stage A (U(1) step): seam i sigma_3 exp(i tau sigma_3), tau: 0 -> -pi/2 (seam -> 1); all links commute, plaquettes unchanged.
#   stage B (curve step): comb-gauge 2D field (x_3,x_4-independent, U_3 = U_4 = 1) whose (1,2)-plaquettes are the steps
#            gamma_k gamma_{k-1}^-1 of the closed curve gamma_k = q_r(2 pi n k/(N1 N2)), k = 0..N1N2, q_r = circle of angular radius r
#            through 1; plaquette (x1,x2) <-> k = x1 N2 + (N2 - x2); r: pi/2 -> 0. At r = pi/2 this is the stage-A endpoint (checked).
# Kernel as bernstein_locality/flux.py: Wilson r=1, mass -1, H = chir X, D = (1 + chir sign H)/2, antiperiodic spin in direction 4.
# Output per point: max SU(2) plaquette chord, index -tr sign(H)/2, min|H|, dim ker D (D*D eigenvalue < 1e-11), sigma_min(D), log p_0 = (1/4) sum log eig(D*D).
# usage: python3 -I -B lg_path.py N1,N2,L3,T n [comma list of point indices]
import os, sys, time, itertools
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np
import scipy.linalg as sla
t0 = time.time()
p1 = np.array([[0, 1], [1, 0]], complex); p2 = np.array([[0, -1j], [1j, 0]]); p3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex); pauli = [p1, p2, p3]
TOL = 1e-11

dims = tuple(int(a) for a in sys.argv[1].split(',')); nf = int(sys.argv[2])
N1, N2, L3, T = dims
Z2 = np.zeros((2, 2))
gam = [np.block([[Z2, -1j * pauli[k]], [1j * pauli[k], Z2]]) for k in range(3)] + [np.block([[Z2, I2], [I2, Z2]])]
g5 = gam[0] @ gam[1] @ gam[2] @ gam[3]
sites = list(itertools.product(*[range(a) for a in dims])); sidx = {s: i for i, s in enumerate(sites)}
V = len(sites); bs = 12; n = bs * V
chir = np.tile(np.diag(g5).real, 3 * V)

def quat(a0, a1, a2, a3):  # a0 + i(a1 s1 + a2 s2 + a3 s3)
    return a0 * I2 + 1j * (a1 * p1 + a2 * p2 + a3 * p3)

def expm_su2(L):  # L antihermitian traceless
    return sla.expm(L)

def logm_su2(M):  # principal log, rotation angle < pi
    a0 = np.real(np.trace(M)) / 2; v = np.array([np.real(np.trace(M @ p) / 2j) for p in pauli])
    s = np.linalg.norm(v)
    if s < 1e-300: return np.zeros((2, 2), complex)
    th = np.arctan2(s, a0); u = v / s
    return 1j * th * (u[0] * p1 + u[1] * p2 + u[2] * p3)

def Ad(A):
    Ai = A.conj().T
    return np.array([[0.5 * np.trace(pauli[a] @ A @ pauli[b] @ Ai) for b in range(3)] for a in range(3)]).real

def qr(r, phi):  # point of the circle of angular radius r through 1 (quaternion units 1, i s3 (='i'), i s1 (='j'))
    return quat(np.cos(r) ** 2 + np.sin(r) ** 2 * np.cos(phi), np.sin(r) * np.cos(r) * (1 - np.cos(phi)), 0.0, np.sin(r) * np.sin(phi))

def comb2d(plaq):  # plaq[x1][x2]: (1,2)-plaquettes; comb gauge, h_1 = h_2 = 1 (requires ordered product = 1)
    U1 = [[None] * N2 for _ in range(N1)]; U2 = [[I2.copy() for _ in range(N2)] for _ in range(N1)]
    for x1 in range(N1):
        U1[x1][0] = I2.copy()
        for x2 in range(N2 - 1): U1[x1][x2 + 1] = plaq[x1][x2].conj().T @ U1[x1][x2]
    W = I2.copy()
    for x1 in range(N1 - 1):
        K = I2.copy()
        for x2 in range(N2): K = K @ plaq[x1][x2]
        W = K @ W; U2[x1 + 1][N2 - 1] = W.copy()
    return U1, U2

def field(stage, par):
    U = {}
    if stage == 'A':
        U1 = [[quat(np.cos(-2 * np.pi * nf * x2 / (N1 * N2)), 0, 0, np.sin(-2 * np.pi * nf * x2 / (N1 * N2))) for x2 in range(N2)] for x1 in range(N1)]
        U2 = [[quat(np.cos(2 * np.pi * nf * x1 / N1), 0, 0, np.sin(2 * np.pi * nf * x1 / N1)) if x2 == N2 - 1 else I2.copy() for x2 in range(N2)] for x1 in range(N1)]
        seam = 1j * p3 @ quat(np.cos(par), 0, 0, np.sin(par))
    else:
        gam_ = [qr(par, 2 * np.pi * nf * k / (N1 * N2)) for k in range(N1 * N2 + 1)]
        plaq = [[gam_[x1 * N2 + N2 - x2] @ gam_[x1 * N2 + N2 - x2 - 1].conj().T for x2 in range(N2)] for x1 in range(N1)]
        U1, U2 = comb2d(plaq); seam = I2.copy()
    for s in sites:
        x1, x2 = s[0], s[1]
        U[(s, 0)] = U1[x1][x2]; U[(s, 1)] = U2[x1][x2]; U[(s, 2)] = I2.copy()
        U[(s, 3)] = seam if s[3] == T - 1 else I2.copy()
    return U

def maxchord(U):
    c = 0.0
    for s in sites:
        for mu, nu in itertools.combinations(range(4), 2):
            sm = list(s); sm[mu] = (sm[mu] + 1) % dims[mu]; sn = list(s); sn[nu] = (sn[nu] + 1) % dims[nu]
            P = U[(s, mu)] @ U[(tuple(sm), nu)] @ U[(tuple(sn), mu)].conj().T @ U[(s, nu)].conj().T
            c = max(c, np.linalg.norm(I2 - P, 2))
    return c

def build(U):
    X = np.zeros((n, n), complex)
    for s in sites:
        i = sidx[s]; X[bs * i:bs * i + bs, bs * i:bs * i + bs] += 3 * np.eye(bs)
        for mu in range(4):
            t = list(s); t[mu] += 1; sg = 1.0
            if t[mu] == dims[mu]:
                t[mu] = 0
                if mu == 3: sg = -1.0
            j = sidx[tuple(t)]; R = Ad(U[(s, mu)])
            X[bs * i:bs * i + bs, bs * j:bs * j + bs] += -sg * np.kron(R, (np.eye(4) - gam[mu]) / 2)
            X[bs * j:bs * j + bs, bs * i:bs * i + bs] += -sg * np.kron(R.T, (np.eye(4) + gam[mu]) / 2)
    return X

def overlap(X):
    X *= chir[:, None]; X += X.conj().T; X *= 0.5
    w, W = sla.eigh(X, overwrite_a=True, check_finite=False); del X
    S = (W * np.sign(w)) @ W.conj().T; del W
    S *= chir[:, None]; A = S + S.conj().T; del S
    A *= 0.25; A[np.diag_indices_from(A)] += 0.5
    v = sla.eigh(A, overwrite_a=True, check_finite=False, eigvals_only=True)
    return w, v

print(f"## lg_path.py dims={dims} n={nf} dim={n}; 2 sin(pi n/(N1 N2)) = {2*np.sin(np.pi*nf/(N1*N2)):.6f}", flush=True)
pts = [('A', t) for t in [0, -np.pi / 8, -np.pi / 4, -3 * np.pi / 8, -np.pi / 2]] + \
      [('B', r) for r in [np.pi / 2, np.pi / 2 - 1e-3, 1.4, 1.2, 0.9, 0.6, 0.3, 0.0]]
UA, UB = field('A', -np.pi / 2), field('B', np.pi / 2)
print(f"check: max link difference between stage-A endpoint and stage-B start = {max(np.abs(UA[k] - UB[k]).max() for k in UA):.3e}", flush=True)
def expected(r):  # chord of every (1,2)-plaquette on the curve
    return 2 * np.sin(r) * abs(np.sin(np.pi * nf / (N1 * N2)))
sel = [int(a) for a in sys.argv[3].split(',')] if len(sys.argv) > 3 else range(len(pts))
for k in sel:
    st, par = pts[k]
    U = field(st, par); c = maxchord(U)
    w, v = overlap(build(U))
    vv = np.maximum(v, 1e-300)
    ex_ = f" (2 sin r |sin(pi n/(N1N2))| = {expected(par):.6e})" if st == 'B' else ""
    print(f"stage {st} par={par:.6f}: max chord={c:.6e}{ex_} index={-0.5*np.sum(np.sign(w)):+.0f} min|H|={np.abs(w).min():.5f}"
          f" dimker={int(np.sum(v < TOL))} sigma_min={np.sqrt(max(v.min(),0)):.6e} log p0={(0.25*np.sum(np.log(vv)) if np.sum(v < TOL) == 0 else -np.inf):.6f}  [t={time.time()-t0:.1f}s]", flush=True)
