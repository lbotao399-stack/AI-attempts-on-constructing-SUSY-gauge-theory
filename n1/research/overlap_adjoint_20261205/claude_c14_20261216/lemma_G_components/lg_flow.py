# lemma_G_components.md, Section 5 check (Author: Claude Opus 5.5).
# Wilson gradient flow dU_l/dt = -P(U_l Sigma_l) U_l, P(M) = (M - M^+)/2 (SU(2): traceless), Sigma_l = sum of staples,
# S = sum_p (1 - Re tr U_p / 2); Luescher RK3 (Williamson) integrator, step eps.
# Modes:
#   python3 -I -B lg_flow.py 2d N n noise seed eps tmax ncheck
#       2D SU(2), N x N periodic links, start = abelian flux n (bernstein_locality.md Sec. 3.2 restricted to the (1,2) plane)
#       times exp(i noise r.sigma) per link (r ~ N(0,1)^3, seed); tracks max plaquette chord (monotonicity), action,
#       and at ncheck checkpoints the 2D adjoint overlap (Wilson r=1, mass -1, antiperiodic spin in direction 2):
#       index -tr sign H/2, dim ker D, sigma_min(D).
#   python3 -I -B lg_flow.py 4dflux N1,N2,L3,T n noise seed eps tmax [is3|m1]   (4D flux start, seam i sigma_3 (default) or -1; max chord only)
#   python3 -I -B lg_flow.py 4d L amp nmodes seeds eps tmax
#       4D SU(2) on L^4, start U_l = exp(i amp sum_k Re[c_k e^{i p_k.x}] . sigma), nmodes random low momenta, colour vectors random;
#       records the largest increase of max chord over any step (maximum-principle test).
import os, sys, time
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np
import scipy.linalg as sla
t0 = time.time()
p1 = np.array([[0, 1], [1, 0]], complex); p2 = np.array([[0, -1j], [1j, 0]]); p3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2, dtype=complex); pauli = np.array([p1, p2, p3])

def dag(A): return np.conj(np.swapaxes(A, -1, -2))
def mm(A, B): return A @ B

def exp_ah(X):  # exp of traceless antihermitian 2x2 (array)
    a = np.stack([np.real(np.trace(X @ p, axis1=-2, axis2=-1) / 2j) for p in pauli], -1)  # X = i a.sigma
    th = np.linalg.norm(a, axis=-1)
    c = np.cos(th); s = np.where(th > 0, np.sin(th) / np.where(th > 0, th, 1), 1.0)
    return c[..., None, None] * I2 + 1j * s[..., None, None] * np.einsum('...k,kij->...ij', a, pauli)

def ex_vec(a):  # exp(i a.sigma)
    return exp_ah(1j * np.einsum('...k,kij->...ij', a, pauli))

def staples(U, d):
    Sg = np.zeros_like(U)
    for mu in range(d):
        for nu in range(d):
            if nu == mu: continue
            Unu_xpmu = np.roll(U[nu], -1, axis=mu)
            Umu_xpnu = np.roll(U[mu], -1, axis=nu)
            Sg[mu] += Unu_xpmu @ dag(Umu_xpnu) @ dag(U[nu])
            Unu_xpmu_mnu = np.roll(np.roll(U[nu], -1, axis=mu), 1, axis=nu)
            Umu_mnu = np.roll(U[mu], 1, axis=nu); Unu_mnu = np.roll(U[nu], 1, axis=nu)
            Sg[mu] += dag(Unu_xpmu_mnu) @ dag(Umu_mnu) @ Unu_mnu
    return Sg

def Zf(U, d):
    Om = U @ staples(U, d)
    return -(Om - dag(Om)) / 2

def rk3(U, d, eps):
    Z0 = eps * Zf(U, d); W1 = exp_ah(Z0 / 4) @ U
    Z1 = eps * Zf(W1, d); W2 = exp_ah(8 * Z1 / 9 - 17 * Z0 / 36) @ W1
    Z2 = eps * Zf(W2, d); return exp_ah(3 * Z2 / 4 - 8 * Z1 / 9 + 17 * Z0 / 36) @ W2

def plaqs(U, d):
    out = []
    for mu in range(d):
        for nu in range(mu + 1, d):
            out.append(U[mu] @ np.roll(U[nu], -1, axis=mu) @ dag(np.roll(U[mu], -1, axis=nu)) @ dag(U[nu]))
    return np.array(out)

def chords(U, d):  # ||1-U_p|| = sqrt((1-a0)^2+|a|^2), U_p = a0 + i a.sigma, 1-a0 = |a|^2/(1+a0) (no cancellation)
    P = plaqs(U, d); a0 = np.real(np.trace(P, axis1=-2, axis2=-1)) / 2
    a2 = sum(np.real(np.trace(P @ p, axis1=-2, axis2=-1) / 2j) ** 2 for p in pauli)
    return np.sqrt((a2 / (1 + a0)) ** 2 + a2)

def action(U, d):
    P = plaqs(U, d); return float(np.sum(1 - np.real(np.trace(P, axis1=-2, axis2=-1)) / 2))

def Ad(A):
    return np.real(np.einsum('aij,jk,bkl,li->ab', pauli, A, pauli, dag(A))) / 2

def overlap2d(U, N):
    g = [p1, p2]; V = N * N; n = 6 * V; X = np.zeros((n, n), complex)
    idx = lambda x1, x2: (x1 % N) * N + (x2 % N)
    for x1 in range(N):
        for x2 in range(N):
            i = idx(x1, x2); X[6 * i:6 * i + 6, 6 * i:6 * i + 6] += np.eye(6)
            for mu, (y1, y2) in enumerate([(x1 + 1, x2), (x1, x2 + 1)]):
                sg = -1.0 if (mu == 1 and x2 == N - 1) else 1.0
                j = idx(y1, y2); R = Ad(U[mu][x1, x2])
                X[6 * i:6 * i + 6, 6 * j:6 * j + 6] += -0.5 * sg * np.kron(R, np.eye(2) - g[mu])
                X[6 * j:6 * j + 6, 6 * i:6 * i + 6] += -0.5 * sg * np.kron(R.T, np.eye(2) + g[mu])
    chir = np.tile(np.diag(p3).real, 3 * V)
    X *= chir[:, None]; X += X.conj().T; X *= 0.5
    w, W = sla.eigh(X, overwrite_a=True, check_finite=False)
    S = (W * np.sign(w)) @ W.conj().T; del W
    S *= chir[:, None]; A = S + S.conj().T; A *= 0.25; A[np.diag_indices_from(A)] += 0.5
    v = sla.eigh(A, overwrite_a=True, check_finite=False, eigvals_only=True)
    return -0.5 * np.sum(np.sign(w)), np.abs(w).min(), int(np.sum(v < 1e-11)), np.sqrt(max(v.min(), 0))

mode = sys.argv[1]
if mode == "2d":
    N = int(sys.argv[2]); nf = int(sys.argv[3]); noise = float(sys.argv[4]); seed = int(sys.argv[5]); eps = float(sys.argv[6]); tmax = float(sys.argv[7]); ncheck = int(sys.argv[8])
    x1, x2 = np.meshgrid(np.arange(N), np.arange(N), indexing='ij')
    a1 = -2 * np.pi * nf * x2 / N ** 2; a2 = np.where(x2 == N - 1, 2 * np.pi * nf * x1 / N, 0.0)
    U = np.array([ex_vec(np.stack([0 * a1, 0 * a1, a1], -1)), ex_vec(np.stack([0 * a2, 0 * a2, a2], -1))])
    rng = np.random.default_rng(seed)
    U = ex_vec(noise * rng.standard_normal((2, N, N, 3))) @ U
    print(f"## lg_flow.py 2d N={N} n={nf} noise={noise} seed={seed} eps={eps} tmax={tmax}", flush=True)
    nsteps = int(round(tmax / eps)); checks = set(int(round(k * nsteps / max(ncheck, 10))) for k in range(max(ncheck, 10) + 1))
    cprev = chords(U, 2).max(); maxinc = -np.inf; tinc = 0.0
    for st in range(nsteps + 1):
        if st in checks and ncheck == 0:
            print(f"t={st*eps:9.2f} S={action(U,2):.6e} maxchord={chords(U,2).max():.6e}  [t={time.time()-t0:.1f}s]", flush=True)
        elif st in checks:
            ind, mh, dk, smin = overlap2d(U, N)
            print(f"t={st*eps:9.2f} S={action(U,2):.6e} maxchord={chords(U,2).max():.6e} index={ind:+.0f} min|H|={mh:.4f} dimker={dk} sigma_min={smin:.6e}  [t={time.time()-t0:.1f}s]", flush=True)
        if st == nsteps: break
        U = rk3(U, 2, eps); c = chords(U, 2).max()
        if c - cprev > maxinc and cprev > 1e-6: maxinc = c - cprev; tinc = (st + 1) * eps
        cprev = c
    print(f"largest one-step change of max chord while max chord > 1e-6: {maxinc:+.3e} at t={tinc:.2f} (positive = increase)  [t={time.time()-t0:.1f}s]", flush=True)
elif mode == "4dflux":
    dims = tuple(int(a) for a in sys.argv[2].split(',')); nf = int(sys.argv[3]); noise = float(sys.argv[4]); seed = int(sys.argv[5]); eps = float(sys.argv[6]); tmax = float(sys.argv[7])
    N1, N2, L3, T = dims; seamty = sys.argv[8] if len(sys.argv) > 8 else 'is3'
    seam = 1j * p3 if seamty == 'is3' else -I2
    xs = np.array(np.meshgrid(*[np.arange(a) for a in dims], indexing='ij'))
    a1 = -2 * np.pi * nf * xs[1] / (N1 * N2); a2 = np.where(xs[1] == N2 - 1, 2 * np.pi * nf * xs[0] / N1, 0.0); z = 0 * a1
    U = np.array([ex_vec(np.stack([z, z, a1], -1)), ex_vec(np.stack([z, z, a2], -1)), ex_vec(np.stack([z, z, z], -1)),
                  np.where((xs[3] == T - 1)[..., None, None], seam, I2)])
    rng = np.random.default_rng(seed); U = ex_vec(noise * rng.standard_normal((4,) + dims + (3,))) @ U
    print(f"## lg_flow.py 4dflux dims={dims} n={nf} noise={noise} seed={seed} eps={eps} tmax={tmax} seam={seamty}; 2 sin(pi n/(N1N2)) = {2*np.sin(np.pi*nf/(N1*N2)):.6e}, 1/120 = {1/120:.6e}", flush=True)
    nsteps = int(round(tmax / eps)); cprev = chords(U, 4).max(); c0 = cprev; maxinc = -np.inf; tinc = 0.0; cmax = cprev
    for st in range(nsteps + 1):
        if st % (nsteps // 10) == 0:
            print(f"t={st*eps:9.2f} S={action(U,4):.6e} maxchord={chords(U,4).max():.6e}  [t={time.time()-t0:.1f}s]", flush=True)
        if st == nsteps: break
        U = rk3(U, 4, eps); c = chords(U, 4).max(); cmax = max(cmax, c)
        if c - cprev > maxinc and cprev > 1e-6: maxinc = c - cprev; tinc = (st + 1) * eps
        cprev = c
    print(f"max over the flow of max chord = {cmax:.6e} (t=0: {c0:.6e}); largest one-step change while max chord > 1e-6: {maxinc:+.3e} at t={tinc:.2f}  [t={time.time()-t0:.1f}s]", flush=True)
else:
    L = int(sys.argv[2]); amp = float(sys.argv[3]); nmodes = int(sys.argv[4]); seeds = [int(a) for a in sys.argv[5].split(',')]; eps = float(sys.argv[6]); tmax = float(sys.argv[7])
    print(f"## lg_flow.py 4d L={L} amp={amp} nmodes={nmodes} eps={eps} tmax={tmax}", flush=True)
    xs = np.array(np.meshgrid(*[np.arange(L)] * 4, indexing='ij'))
    for seed in seeds:
        rng = np.random.default_rng(seed)
        a = np.zeros((4, L, L, L, L, 3))
        for k in range(nmodes):
            p = rng.integers(-1, 2, size=4) * 2 * np.pi / L
            ph = np.tensordot(p, xs, axes=1)
            for mu in range(4):
                c = rng.standard_normal(3) + 1j * rng.standard_normal(3)
                a[mu] += np.real(c[None, None, None, None, :] * np.exp(1j * ph)[..., None])
        U = ex_vec(amp * a)
        c0 = chords(U, 4).max(); cprev = c0; maxinc = -np.inf; tinc = 0.0; nsteps = int(round(tmax / eps)); ninc = 0
        for st in range(nsteps):
            U = rk3(U, 4, eps); c = chords(U, 4).max()
            if c - cprev > maxinc: maxinc = c - cprev; tinc = (st + 1) * eps
            if c > cprev + 1e-12: ninc += 1
            cprev = c
        print(f"seed={seed}: max chord t=0 {c0:.6e} -> t={tmax} {cprev:.6e}; largest one-step change {maxinc:+.3e} at t={tinc:.2f}; steps with increase > 1e-12: {ninc}/{nsteps}  [t={time.time()-t0:.1f}s]", flush=True)
