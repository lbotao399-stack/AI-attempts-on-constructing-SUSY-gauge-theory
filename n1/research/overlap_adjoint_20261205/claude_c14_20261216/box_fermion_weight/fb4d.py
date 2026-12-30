# 4D SU(2) adjoint overlap, abelian flux environment (conventions of c14/L/flux.py: Wilson r=1, mass -1, antiperiodic spin in direction 4,
# U_1 = exp(i a_1 s3), U_2 = exp(i a_2 s3), a_1 = -2 pi n x2/N^2, a_2 = 2 pi n x1/N on x2=N-1; U_3 = 1; U_4 = i s3 on x4=T-1).
# Box: sites x with b_mu <= x_mu < b_mu + Lb_mu; box links = both endpoints in the box, no wrap. Fibre U_l = exp(i z_l.s) U_l^0.
# usage: python3 fb4d.py N1,N2,N3,T n Lb1,Lb2,Lb3,Lb4 b1,b2,b3,b4 r nrays [dirs]   (dirs: subset of 0123 of link directions in the box; default all)
import os, sys, time, itertools
for k in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import numpy as np, scipy.linalg as sla
t0 = time.time()
dims = tuple(int(a) for a in sys.argv[1].split(',')); nf = int(sys.argv[2])
Lb = tuple(int(a) for a in sys.argv[3].split(',')); b0 = tuple(int(a) for a in sys.argv[4].split(','))
r = float(sys.argv[5]); nr = int(sys.argv[6]); dsel = [int(c) for c in sys.argv[7]] if len(sys.argv) > 7 else [0, 1, 2, 3]
N, N2, L3, T = dims; assert N == N2
p1 = np.array([[0, 1], [1, 0]], complex); p2 = np.array([[0, -1j], [1j, 0]]); p3 = np.array([[1, 0], [0, -1]], complex)
pauli = [p1, p2, p3]; I2 = np.eye(2, dtype=complex); Z2 = np.zeros((2, 2))
gam = [np.block([[Z2, -1j * pauli[k]], [1j * pauli[k], Z2]]) for k in range(3)] + [np.block([[Z2, I2], [I2, Z2]])]
g5 = gam[0] @ gam[1] @ gam[2] @ gam[3]
def ex(c):
    th = np.linalg.norm(c)
    if th == 0: return I2.copy()
    u = c / th; return np.cos(th) * I2 + 1j * np.sin(th) * (u[0] * p1 + u[1] * p2 + u[2] * p3)
def Ad(A):
    Ai = A.conj().T
    return np.array([[0.5 * np.trace(pauli[a] @ A @ pauli[b] @ Ai) for b in range(3)] for a in range(3)]).real
sites = list(itertools.product(*[range(a) for a in dims])); sidx = {s: i for i, s in enumerate(sites)}
V = len(sites); bs = 12; n = bs * V
chir = np.tile(np.diag(g5).real, 3 * V)
U = {}
for s in sites:
    a1 = -2 * np.pi * nf * s[1] / N ** 2; a2 = (2 * np.pi * nf * s[0] / N if s[1] == N - 1 else 0.0)
    U[(s, 0)] = ex(np.array([0, 0, a1])); U[(s, 1)] = ex(np.array([0, 0, a2]))
    U[(s, 2)] = I2.copy(); U[(s, 3)] = 1j * p3 if s[3] == T - 1 else I2.copy()
inb = lambda s: all(b0[m] <= s[m] < b0[m] + Lb[m] for m in range(4))
box = []
for s in sites:
    for mu in dsel:
        t = list(s); t[mu] += 1
        if t[mu] < dims[mu] and inb(s) and inb(tuple(t)): box.append((s, mu))
bset = set(box); M = len(box)
def blocks(s, mu, Ul):
    t = list(s); t[mu] += 1; sg = 1.0
    if t[mu] == dims[mu]:
        t[mu] = 0
        if mu == 3: sg = -1.0
    i, j = sidx[s], sidx[tuple(t)]; R = Ad(Ul)
    return i, j, -sg * np.kron(R, (np.eye(4) - gam[mu]) / 2), -sg * np.kron(R.T, (np.eye(4) + gam[mu]) / 2)
X0 = np.zeros((n, n), complex)
for s in sites:
    i = sidx[s]; X0[bs * i:bs * i + bs, bs * i:bs * i + bs] += 3 * np.eye(bs)
    for mu in range(4):
        if (s, mu) in bset: continue
        i, j, Bf, Bb = blocks(s, mu, U[(s, mu)])
        X0[bs * i:bs * i + bs, bs * j:bs * j + bs] += Bf; X0[bs * j:bs * j + bs, bs * i:bs * i + bs] += Bb
def data(zs, want_sv=False):
    X = X0.copy()
    for l, (s, mu) in enumerate(box):
        i, j, Bf, Bb = blocks(s, mu, ex(zs[l]) @ U[(s, mu)])
        X[bs * i:bs * i + bs, bs * j:bs * j + bs] += Bf; X[bs * j:bs * j + bs, bs * i:bs * i + bs] += Bb
    X *= chir[:, None]; X += X.conj().T; X *= 0.5
    w, W = sla.eigh(X, overwrite_a=True, check_finite=False); del X
    Sg = (W * np.sign(w)) @ W.conj().T; del W
    Sg *= chir[:, None]; Sg *= 0.5; Sg[np.diag_indices_from(Sg)] += 0.5   # D
    sv = sla.svdvals(Sg, overwrite_a=True, check_finite=False)[::-1]
    return np.abs(w).min(), 0.5 * np.sum(np.log(sv)), (sv[:64] if want_sv else None)
print(f"## fb4d dims={dims} n={nf} box Lb={Lb} at {b0} dirs={dsel}: M={M} links; r={r}; dim={n}; 2 sin(pi n/N^2)={2*np.sin(np.pi*nf/N**2):.4f}", flush=True)
gap, lf0, sv0 = data(np.zeros((M, 3)), True)
k0 = int(np.sum(sv0 < 1e-8)) // 4
print(f"z=0: min|H|={gap:.4f}; log f={lf0:.4f}; #sv<1e-8 = {int(np.sum(sv0<1e-8))} (k={k0}); next sv {sv0[4*k0]:.3e}  [t={time.time()-t0:.1f}s]", flush=True)
rs = np.random.default_rng(11)
for q in range(nr):
    th = rs.standard_normal((M, 3)); th /= np.linalg.norm(th)
    v = []; svr = None
    for s_ in (r / 4, r / 2, r):
        gp, l_, sv = data(s_ * th, s_ == r); v.append(l_)
        if sv is not None: svr = sv
    print(f"ray {q}: log f(r/4,r/2,r) = {v[0]:.4f} {v[1]:.4f} {v[2]:.4f}; exponents {(v[1]-v[0])/np.log(2):.3f} {(v[2]-v[1])/np.log(2):.3f}; "
          f"#sv<1e-12 at r: {int(np.sum(svr<1e-12))}; sv[0::4] at r: " + " ".join(f"{x:.2e}" for x in svr[:4 * k0 + 4:4]) + f"  [t={time.time()-t0:.1f}s]", flush=True)
