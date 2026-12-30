"""lam_Landau(L) = inf over a in ker d_I^T (interior Landau slice, Dirichlet box) of |curl a|^2 / <a,(-Delta_D) a>,
computed as lam_min(K + kappa d_I d_I^T, A) for kappa = 1, 10, 100, 1000 (monotone in kappa).
Author: Claude Opus 5.5. Usage: python landau_ratio.py"""
import time, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from lattice import setup, scalar_ops, lap1_torus
t0 = time.time()
for L in (2, 3, 4, 5, 6, 7, 8):
    g = setup(L)
    curl, d, Pl, Pv = scalar_ops(g)
    A = (Pl @ lap1_torus(g['n']) @ Pl.T).tocsc()
    dI = Pl @ d @ Pv.T
    K = (Pl @ curl.T @ curl @ Pl.T).tocsc()
    out = []
    for kap in (1, 10, 100, 1000):
        Mk = (K + kap * dI @ dI.T).tocsc()
        out.append(sla.eigsh(Mk, k=1, M=A, sigma=0, which='LM', return_eigenvectors=False)[0])
    print(f"L={L}: lam_min(K+kappa dd^T, A), kappa=1,10,100,1000: " + "  ".join(f"{v:.6f}" for v in out))
print(f"time {time.time()-t0:.1f}s")
