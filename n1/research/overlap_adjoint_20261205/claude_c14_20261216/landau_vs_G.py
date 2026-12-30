"""sigma_L^2(L) := sup_s <s, C_Landau s> / <s, G s>, C_Landau = Landau-slice covariance on the Dirichlet box
(precision |curl a|^2 on ker d_I^T, interior links), G = Z^4 Green function restricted to interior links (delta_{mu nu}).
Also the same sup over s supported on links at distance >= r from the boundary. Dense; L <= 6 (memory < 1 GB).
Author: Claude Opus 5.5. Usage: python landau_vs_G.py"""
import time, itertools, numpy as np, scipy.linalg as sl
from scipy.special import ive
from scipy.integrate import quad
from lattice import setup, scalar_ops
t0 = time.time()
cache = {}
def G4(x):
    k = tuple(sorted(abs(int(v)) for v in x))
    if k not in cache:
        cache[k] = quad(lambda t: np.prod([ive(m, 2 * t) for m in k]), 0, np.inf, limit=500, epsabs=1e-14)[0]
    return cache[k]
for L in (2, 3, 4, 5, 6):
    g = setup(L)
    curl, d, Pl, Pv = scalar_ops(g)
    dI = (Pl @ d @ Pv.T).toarray()
    K = (Pl @ curl.T @ curl @ Pl.T).toarray()
    n = K.shape[0]
    # Landau covariance: Pi (K|ker)^-1 Pi via K + d d^T on ker (block diagonal): C = Pi (K + dI dI^T)^-1 Pi
    Mm = K + dI @ dI.T
    Q, _ = np.linalg.qr(dI)                   # range of dI
    Pi = np.eye(n) - Q @ Q.T
    C = Pi @ np.linalg.solve(Mm, Pi)
    links = g['ilinks']; xs = g['sites'][links // 4]; mus = links % 4
    Gm = np.zeros((n, n))
    for i in range(n):
        same = mus == mus[i]
        for j in np.nonzero(same)[0]:
            Gm[i, j] = G4(xs[i] - xs[j])
    ev = sl.eigh(C, Gm, eigvals_only=True)
    # distance of link to boundary: min over coords of min(x, L - x) for both endpoints
    ends = np.minimum(xs, L - xs).min(axis=1)
    out = [f"all: {ev[-1]:.4f}"]
    for r in (1, 2):
        sel = np.nonzero(ends >= r)[0]
        if len(sel) < 2: continue
        # restrict to x_mu-endpoint too
        e2 = xs[sel].copy(); e2[np.arange(len(sel)), mus[sel]] += 1
        sel = sel[np.minimum(e2, L - e2).min(axis=1) >= r]
        if len(sel) < 1: continue
        evr = sl.eigh(C[np.ix_(sel, sel)], Gm[np.ix_(sel, sel)], eigvals_only=True)
        out.append(f"dist>={r} ({len(sel)} links): {evr[-1]:.4f}")
    print(f"L={L} n={n}: sup <s,C s>/<s,G s>  " + "   ".join(out))
print(f"time {time.time()-t0:.1f}s")
