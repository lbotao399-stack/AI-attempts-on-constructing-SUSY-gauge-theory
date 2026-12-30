"""Axial (direction 3) gauge on the Dirichlet box side L: lam_W = lam_min(curl^T curl |_W), g_1 = max_e (K_W^-1)_ee,
g_Q = max over dyadic subpaths q of the d x d square C (plane (0,1), centred, d = (L-2)/2) of <1_q,K_W^-1 1_q>/|q|,
<j,K_W^-1 j> for C; |W|, #P; then beta_0(L) of Corollary 4.3 (gaussian_domination_gauge.md).
Author: Claude Opus 5.5. Usage: python axial_consts.py"""
import time, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
from lattice import setup, scalar_ops
t0 = time.time()
V1 = {1: 0.5, 2: 1.369312, 3: 2.305193}
def dyadic(n):
    out = []
    def rec(a, b):
        out.append((a, b))
        if b - a > 1:
            m = a + (b - a + 1) // 2
            rec(a, m); rec(m, b)
    rec(0, n); return out
res = {}
for L in (4, 6, 8):
    g = setup(L); curl, d, Pl, Pv = scalar_ops(g)
    K = (Pl @ curl.T @ curl @ Pl.T).tocsc()
    lid, E = g['lid'], g['E']; pos = {l: i for i, l in enumerate(g['ilinks'])}
    tree = [pos[lid(g['sites'][v] - E[3], 3)] for v in g['ivert']]
    W = np.setdiff1d(np.arange(len(g['ilinks'])), tree); wpos = {w: i for i, w in enumerate(W)}
    KW = K[W][:, W].tocsc()
    lam = sla.eigsh(KW, k=1, sigma=0, which='LM', return_eigenvectors=False)[0]
    lu = sla.splu(KW); n = len(W); diag = np.empty(n)
    for s in range(0, n, 400):
        I = np.zeros((n, min(400, n - s))); I[np.arange(s, s + I.shape[1]), np.arange(I.shape[1])] = 1
        X = lu.solve(I); diag[s:s + I.shape[1]] = X[np.arange(s, s + I.shape[1]), np.arange(I.shape[1])]
    dd = (L - 2) // 2; c = L // 2; x0 = np.array([c - dd // 2, c - dd // 2, c, c])
    loop = [(lid(x0 + i * E[0], 0), 1) for i in range(dd)] + [(lid(x0 + dd * E[0] + i * E[1], 1), 1) for i in range(dd)] \
         + [(lid(x0 + dd * E[1] + (dd - 1 - i) * E[0], 0), -1) for i in range(dd)] + [(lid(x0 + (dd - 1 - i) * E[1], 1), -1) for i in range(dd)]
    def vec(seg):
        v = np.zeros(n)
        for l, sg in seg: v[wpos[pos[l]]] += sg
        return v
    gq = 0.0; worst = None
    for (a, b) in dyadic(4 * dd):
        v = vec(loop[a:b]); val = float(np.sum(v * lu.solve(v)))
        if b - a < 4 * dd and val / (b - a) > gq: gq, worst = val / (b - a), (a, b)
    jv = vec(loop); vC = float(np.sum(jv * lu.solve(jv)))
    nP = len(g['plaqs'])
    res[L] = (lam, diag.max(), gq, n, nP, dd)
    print(f"L={L} d={dd}: |W|={n}, #P={nP}, lam_W={lam:.6f}, g_1=max diag={diag.max():.4f}, g_Q={gq:.4f} at q={worst}, <j,K_W^-1 j>={vC:.5f} (V1={V1[dd]})")

print("Corollary 4.3 constants (Wilson weight; c = 1/2, eps = 0.1, C_r = 1/3 [N]):")
c, eps, Cr = 0.5, 0.1, 1/3
def Efun(eta):
    j = (np.exp(2 * eta) - 1 - 2 * eta) / (2 * eta)
    d1 = 8 * eta * (1 + j) + j
    return 24 * (1 / eps - 1) * np.cos(4 * eta) * d1 ** 2 + 18 * np.sin(4 * eta) * (1 + j) ** 2 + 12 * np.sin(4 * eta) * Cr * eta
for L, (lam, g1, gq, nW, nP, dd) in res.items():
    lo, hi = 1e-9, 0.2
    for it in range(200):
        mid = (lo + hi) / 2
        if np.cos(4 * mid) * (1 - eps) - Efun(mid) / lam >= c: lo = mid
        else: hi = mid
    eta = lo
    # (b): 6|W| exp(-c beta eta^2/(6 g1)) <= 1/2
    beta_b = 6 * g1 * np.log(12 * nW) / (c * eta ** 2)
    # (c): nP exp(-beta(1-cos t) + |W|[1 + 1.5 log(8 beta nP/|W|) + log(3 pi/4) + 0.01]) <= d/beta^2, t = 2 eta/L^2  (w == 1;
    #      |a_e| <= (L^2/2) theta_max: direction-3 top links, loop through the side face; ladder L-1 otherwise)
    t = 2 * eta / L ** 2
    f = lambda b: -b * (1 - np.cos(t)) + nW * (1 + 1.5 * np.log(8 * b * nP / nW) + np.log(3 * np.pi / 4) + 0.01) + np.log(nP) - np.log(dd / b ** 2)
    blo, bhi = 1.0, 1e30
    for it in range(400):
        bm = np.sqrt(blo * bhi)
        if f(bm) <= 0: bhi = bm
        else: blo = bm
    print(f"  L={L} (d={dd}): eta_max={eta:.4e}, beta_(b)={beta_b:.3e}, beta_(c)={bhi:.3e}, beta_0=max={max(beta_b, bhi):.3e}; kappa factor g_Q={gq:.4f}")
print(f"time {time.time()-t0:.1f}s")
