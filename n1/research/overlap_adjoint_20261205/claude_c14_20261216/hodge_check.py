"""Lattice Hodge identity and Gaussian (linearised) gauge-fixed covariances on the Dirichlet box.
Author: Claude Opus 5.5. Usage: python hodge_check.py   (single thread; deterministic)"""
import time, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.special import ive
from scipy.integrate import quad
from lattice import setup, scalar_ops, lap1_torus
t0 = time.time()
dot = lambda a, b: float(np.sum(np.asarray(a) * np.asarray(b)))

def torus_curl_d(n):
    V = n ** 4
    sites = np.array(np.meshgrid(*[np.arange(n)] * 4, indexing='ij')).reshape(4, -1).T
    idx = lambda x: ((x[:, 0] % n) * n + x[:, 1] % n) * n * n + (x[:, 2] % n) * n + x[:, 3] % n
    E = np.eye(4, dtype=int); s = np.arange(V)
    R, C, Vv = [], [], []; k = 0
    for mu in range(4):
        for nu in range(mu + 1, 4):
            p = k * V + s
            for l, sg in ((4 * s + mu, 1), (4 * idx(sites + E[mu]) + nu, 1), (4 * idx(sites + E[nu]) + mu, -1), (4 * s + nu, -1)):
                R.append(p); C.append(l); Vv.append(sg * np.ones(V))
            k += 1
    curl = sp.csr_matrix((np.concatenate(Vv), (np.concatenate(R), np.concatenate(C))), shape=(6 * V, 4 * V))
    R, C, Vv = [], [], []
    for mu in range(4):
        R += [4 * s + mu, 4 * s + mu]; C += [idx(sites + E[mu]), s]; Vv += [np.ones(V), -np.ones(V)]
    d = sp.csr_matrix((np.concatenate(Vv), (np.concatenate(R), np.concatenate(C))), shape=(4 * V, V))
    return curl, d

print("A. torus Hodge identity  curl^T curl + d d^T = -Delta_1 (integer matrices)")
for n in (3, 4, 5):
    curl, d = torus_curl_d(n)
    Dm = (curl.T @ curl + d @ d.T - lap1_torus(n)).tocoo()
    print(f"  n={n}: max|entry of difference| = {np.abs(Dm.data).max() if Dm.nnz else 0}")

def G4(x):
    x = np.abs(np.asarray(x))
    f = lambda t: np.prod([ive(int(k), 2 * t) for k in x])  # e^{-2t} I_k(2t) per axis
    return quad(f, 0, np.inf, limit=400, epsabs=1e-13)[0]
Gline = {k: G4((k, 0, 0, 0)) for k in range(0, 12)}
def G_seg(m):  # <1_q, G 1_q> for straight segment of m links
    return sum(Gline[abs(i - j)] for i in range(m) for j in range(m))
V1 = {1: 0.5, 2: 1.369312, 3: 2.305193, 4: 3.261484}   # PB section 1.3

print("B. Dirichlet box: M = curl^T curl + d_I d_I^T (gauge at interior vertices), A = P(-Delta)P; defect A - M = P d_bd d_bd^T P")
print("   L  #links  defect=bd-vertex-term  lam_min(M,A)  lam_min(A)   lam_min(curl^T curl|W_axial)")
for L in (2, 3, 4, 5, 6, 7, 8):
    g = setup(L)
    curl, d, Pl, Pv = scalar_ops(g)
    lap = lap1_torus(g['n'])
    A = (Pl @ lap @ Pl.T).tocsc()
    dI = Pl @ d @ Pv.T
    K = (Pl @ curl.T @ curl @ Pl.T).tocsc()
    M = (K + dI @ dI.T).tocsc()
    bd = np.setdiff1d(np.nonzero(g['inbox'])[0], g['ivert'])
    Pb = sp.identity(g['V'], format='csr')[bd]
    dB = Pl @ d @ Pb.T
    res = (A - M - dB @ dB.T).tocoo()
    ok = (np.abs(res.data).max() if res.nnz else 0)
    lmM = sla.eigsh(M, k=1, M=A, sigma=0, which='LM', return_eigenvectors=False)[0]
    lmA = sla.eigsh(A, k=1, sigma=0, which='LM', return_eigenvectors=False)[0]
    # axial gauge in direction 3: tree link (x-e3,3) for each interior vertex x
    lid = g['lid']; E = g['E']; pos = {l: i for i, l in enumerate(g['ilinks'])}
    tree = [pos[lid(g['sites'][v] - E[3], 3)] for v in g['ivert']]
    W = np.setdiff1d(np.arange(len(g['ilinks'])), tree)
    KW = K[W][:, W].tocsc()
    lmW = sla.eigsh(KW, k=1, sigma=0, which='LM', return_eigenvectors=False)[0]
    print(f"  {L:2d} {len(g['ilinks']):6d}   max|res|={ok}   {lmM:.6f}   {lmA:.6f}   {lmW:.3e}")
    if L in (6, 8):
        # covariances of straight segments (direction 0) through the box centre and of the d x d square in plane (0,1)
        c = L // 2; dd = (L - 2) // 2
        luM = sla.splu(M); luA = sla.splu(A); luW = sla.splu(KW)
        # Landau projector Pi onto ker dI^T: Pi s = s - dI (dI^T dI)^{-1} dI^T s
        luL0 = sla.splu((dI.T @ dI).tocsc())
        Pi = lambda s: s - dI @ luL0.solve(dI.T @ s)
        def vec(links):
            v = np.zeros(len(g['ilinks']))
            for l, sg in links: v[pos[l]] += sg
            return v
        print(f"   L={L}: segments q (direction 0, start (c-m/2, c, c, c)): <q,X q>/|q| for X = M^-1, Landau Pi M^-1 Pi, A^-1, axial K_W^-1; G(Z^4)")
        for m in range(1, L - 1):
            x0 = np.array([c - m // 2, c, c, c])
            q = vec([(lid(x0 + i * E[0], 0), 1) for i in range(m)])
            qW = q[W]
            vM = dot(q, luM.solve(q)); vL = dot(Pi(q), luM.solve(Pi(q))); vA = dot(q, luA.solve(q))
            vW = dot(qW, luW.solve(qW))
            print(f"     m={m}: M {vM/m:.4f}  Landau {vL/m:.4f}  A {vA/m:.4f}  axial {vW/m:.4f}  G {G_seg(m)/m:.4f}")
        for dsq in range(1, dd + 1):
            x0 = np.array([c - dsq // 2, c - dsq // 2, c, c])
            Ls = [(lid(x0 + i * E[0], 0), 1) for i in range(dsq)] + [(lid(x0 + dsq * E[0] + i * E[1], 1), 1) for i in range(dsq)] \
               + [(lid(x0 + dsq * E[1] + i * E[0], 0), -1) for i in range(dsq)] + [(lid(x0 + i * E[1], 1), -1) for i in range(dsq)]
            j = vec(Ls); jW = j[W]
            print(f"     square d={dsq}: M {dot(j,luM.solve(j)):.5f}  Landau {dot(Pi(j),luM.solve(Pi(j))):.5f}  axial {dot(jW,luW.solve(jW)):.5f}  A {dot(j,luA.solve(j)):.5f}  V1(Z^4) {V1.get(dsq, float('nan'))}  |d^T j|={np.abs(dI.T@j).max():.1e}")
print("C. large L: lam_min(M,A) = 1/(1+lam_max(dB^T M^-1 dB)) (CG inner solves, rtol 1e-11)")
for L in (8, 10, 12):
    g = setup(L)
    curl, d, Pl, Pv = scalar_ops(g)
    dI = Pl @ d @ Pv.T
    M = (Pl @ curl.T @ curl @ Pl.T + dI @ dI.T).tocsr()
    bd = np.setdiff1d(np.nonzero(g['inbox'])[0], g['ivert'])
    dB = (Pl @ d @ sp.identity(g['V'], format='csr')[bd].T).tocsr()
    dB = dB[:, np.asarray(abs(dB).sum(axis=0)).ravel() > 0]
    def mv(v):
        x, info = sla.cg(M, dB @ v, rtol=1e-11, maxiter=5000)
        assert info == 0
        return dB.T @ x
    Op = sla.LinearOperator((dB.shape[1], dB.shape[1]), matvec=mv, dtype=float)
    lmax = sla.eigsh(Op, k=1, which='LA', return_eigenvectors=False, tol=1e-8, v0=np.ones(dB.shape[1]))[0]
    print(f"  L={L}: #bd vertices used {dB.shape[1]}, lam_max(B,M) = {lmax:.6f}, lam_min(M,A) = {1/(1+lmax):.6f}")
print(f"G(0)={Gline[0]:.10f}, G(e1)={Gline[1]:.10f}, G(0)-G(e1)={Gline[0]-Gline[1]:.10f} (=1/8)")
print(f"time {time.time()-t0:.1f}s")
