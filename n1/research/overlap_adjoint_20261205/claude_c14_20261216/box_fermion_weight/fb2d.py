# Box-fibre ratio of p_0 = |det D|^{1/2} in the 2D SU(2) adjoint overlap toy (box_fermion_weight.md).
# Kernel: Wilson r=1, mass -1, gamma=(s1,s2), chir=s3, H = chir X, D = (1+chir sign H)/2; spin antiperiodic in direction 2; colour adjoint.
# Background: abelian flux n (U_1 = exp(i a_1 s3), a_1 = -2 pi n x2/N^2; U_2 = exp(i a_2 s3), a_2 = 2 pi n x1/N on x2=N-1), times
#   outside noise exp(i delta g.s), g ~ N(0,I_3) iid on links NOT in the box (seed).
# Box: L x L sites at (x0,x0), box links = links with both endpoints in the box (no wrap). Fibre: U_l = exp(i z_l.s) U_l^0, z_l uniform in |z|<=r.
# usage: python3 fb2d.py N n L r delta seed S [x0]
import os, sys, time
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np, scipy.linalg as sla
t0 = time.time()
N, nf, L = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); r, delta = float(sys.argv[4]), float(sys.argv[5])
seed, S = int(sys.argv[6]), int(sys.argv[7]); x0 = int(sys.argv[8]) if len(sys.argv) > 8 else N // 2 - L // 2
p1 = np.array([[0, 1], [1, 0]], complex); p2 = np.array([[0, -1j], [1j, 0]]); p3 = np.array([[1, 0], [0, -1]], complex)
pauli = [p1, p2, p3]; I2 = np.eye(2, dtype=complex); g = [p1, p2]
def ex(c):
    th = np.linalg.norm(c)
    if th == 0: return I2.copy()
    u = c / th; return np.cos(th) * I2 + 1j * np.sin(th) * (u[0] * p1 + u[1] * p2 + u[2] * p3)
def Ad(A):
    Ai = A.conj().T
    return np.array([[0.5 * np.trace(pauli[a] @ A @ pauli[b] @ Ai) for b in range(3)] for a in range(3)]).real
rng = np.random.default_rng(seed)
V = N * N; bs = 6; n = bs * V
idx = lambda x1, x2: (x1 % N) * N + (x2 % N)
U = {}
for x1 in range(N):
    for x2 in range(N):
        a1 = -2 * np.pi * nf * x2 / N ** 2; a2 = (2 * np.pi * nf * x1 / N if x2 == N - 1 else 0.0)
        U[(x1, x2, 0)] = ex(np.array([0, 0, a1])); U[(x1, x2, 1)] = ex(np.array([0, 0, a2]))
inbox = lambda x1, x2: (x0 <= x1 < x0 + L) and (x0 <= x2 < x0 + L)
box = [(x1, x2, mu) for x1 in range(x0, x0 + L) for x2 in range(x0, x0 + L) for mu in range(2)
       if inbox(x1 + (mu == 0), x2 + (mu == 1))]
for key in U:
    if key not in box and delta > 0: U[key] = ex(delta * rng.standard_normal(3)) @ U[key]
chir = np.tile(np.array([1.0, -1.0]), 3 * V)   # index = colour*2 + spin within site block: kron(R(3x3), spin(2x2))
def hop_blocks(x1, x2, mu, Ul):
    i = idx(x1, x2); y = (x1 + (mu == 0), x2 + (mu == 1)); sg = -1.0 if (mu == 1 and y[1] == N) else 1.0
    j = idx(*y); R = Ad(Ul)
    return i, j, -0.5 * sg * np.kron(R, I2 - g[mu]), -0.5 * sg * np.kron(R.T, I2 + g[mu])
X0 = np.zeros((n, n), complex)
for x1 in range(N):
    for x2 in range(N):
        i = idx(x1, x2); X0[bs * i:bs * i + bs, bs * i:bs * i + bs] += np.eye(bs)
        for mu in range(2):
            if (x1, x2, mu) in box: continue
            i, j, Bf, Bb = hop_blocks(x1, x2, mu, U[(x1, x2, mu)])
            X0[bs * i:bs * i + bs, bs * j:bs * j + bs] += Bf; X0[bs * j:bs * j + bs, bs * i:bs * i + bs] += Bb
def data(zs, want_sv=False):
    X = X0.copy()
    for l, (x1, x2, mu) in enumerate(box):
        i, j, Bf, Bb = hop_blocks(x1, x2, mu, ex(zs[l]) @ U[(x1, x2, mu)])
        X[bs * i:bs * i + bs, bs * j:bs * j + bs] += Bf; X[bs * j:bs * j + bs, bs * i:bs * i + bs] += Bb
    H = chir[:, None] * X; H = 0.5 * (H + H.conj().T)
    w, W = sla.eigh(H, overwrite_a=True, check_finite=False)
    Sg = (W * np.sign(w)) @ W.conj().T
    D = 0.5 * (np.eye(n) + chir[:, None] * Sg)
    s, ld = np.linalg.slogdet(D)
    sv = np.linalg.svd(D, compute_uv=False)[::-1][:24] if want_sv else None
    return np.abs(w).min(), 0.5 * ld.real, sv
M = len(box)
gap, lf0, sv0 = data(np.zeros((M, 3)), True)
print(f"## fb2d N={N} n={nf} L={L} r={r} delta={delta} seed={seed} S={S} x0={x0}; box links M={M}; adjoint plaquette angle 4 pi n/N^2 = {4*np.pi*nf/N**2:.4f}", flush=True)
print(f"z=0: min|H|={gap:.4f}; log f={lf0:.4f}; lowest singular values of D: " + " ".join(f"{x:.2e}" for x in sv0[:16]) + f"  [t={time.time()-t0:.1f}s]", flush=True)
rs = np.random.default_rng(1000 + seed)
if S < 0:   # ray mode: |S| random unit directions in R^{3M}; local exponents d log f / d log s between s = r/4, r/2, r
    for q in range(-S):
        th = rs.standard_normal((M, 3)); th /= np.linalg.norm(th)
        v = [data(s_ * th)[1] for s_ in (r / 4, r / 2, r)]
        _, _, sv = data(r * th, True)
        print(f"ray {q}: log f(r/4,r/2,r) = {v[0]:.4f} {v[1]:.4f} {v[2]:.4f}; exponents {(v[1]-v[0])/np.log(2):.3f} {(v[2]-v[1])/np.log(2):.3f}; "
              f"lowest sv at r: " + " ".join(f"{x:.2e}" for x in sv[:4 * nf + 4:4]) + f"  [t={time.time()-t0:.1f}s]", flush=True)
    sys.exit(0)
lf = []; gmin = 1e9
for s_ in range(S):
    zs = rs.standard_normal((M, 3)); zs /= np.linalg.norm(zs, axis=1)[:, None]; zs *= (r * rs.random(M) ** (1 / 3))[:, None]
    gp, l_, _ = data(zs); lf.append(l_); gmin = min(gmin, gp)
lf = np.array(lf)
def lratio(p):  # log ||f/E f||_p
    a = lf - lf.max()
    return (np.log(np.mean(np.exp(p * a))) / p - np.log(np.mean(np.exp(a))))
print(f"S={S}: min|H| over samples={gmin:.4f}; log f: mean {lf.mean():.4f} sd {lf.std():.4f} min {lf.min():.4f} max {lf.max():.4f}; "
      f"log||rho||_2={lratio(2):.4f} log||rho||_4={lratio(4):.4f} log(max/mean)={lratio(400):.4f}  [t={time.time()-t0:.1f}s]", flush=True)
np.save(f"lf_N{N}_n{nf}_L{L}_r{r}_d{delta}_s{seed}.npy", lf)
