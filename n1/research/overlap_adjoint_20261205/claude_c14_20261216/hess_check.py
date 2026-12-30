"""(a) finite-difference check of the exact Hessian formula; (b) crude bound Hess >= cos(th_max)|alpha|^2 - 18 sin(th_max)|xi|^2.
Author: Claude Opus 5.5. Usage: python hess_check.py"""
import time, numpy as np
from su2hess import Box, expm_su2
t0 = time.time()
rng = np.random.default_rng(7)
phi = lambda t: 1 - np.cos(t); dphi = np.sin; d2phi = np.cos
for L, eps in ((2, 0.3), (2, 1.0), (3, 0.2)):
    B = Box(L)
    U = {l: expm_su2(eps * rng.normal(size=3)) for l in range(4 * B.g['V'])}   # all links random (incl. boundary)
    H, Dc, ths = B.hessian(U, dphi, d2phi)
    errs = []
    for trial in range(4):
        xi = rng.normal(size=(B.nl, 3))
        def S(t):
            V = dict(U)
            for l, i in B.pos.items(): V[l] = expm_su2(t * xi[i]) @ U[l]
            return B.action(V, phi)
        h = 1e-3
        fd = (S(h) - 2 * S(0) + S(-h)) / h ** 2
        ex = xi.ravel() @ (H @ xi.ravel())
        errs.append(abs(fd - ex) / abs(ex))
    # crude bound check on random directions
    tm = ths.max(); worst = np.inf
    for trial in range(200):
        xi = rng.normal(size=3 * B.nl)
        lhs = xi @ (H @ xi); rhs = np.cos(tm) * np.sum((Dc @ xi) ** 2) - 18 * np.sin(tm) * np.sum(xi ** 2)
        worst = min(worst, lhs - rhs)
    print(f"L={L} eps={eps}: #links {B.nl}, theta_max={tm:.3f}; rel. err FD vs formula: {max(errs):.1e}; min(Hess - crude bound) over 200 xi = {worst:.3e} (>=0)")
print(f"time {time.time()-t0:.1f}s")
