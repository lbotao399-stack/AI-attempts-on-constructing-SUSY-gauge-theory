# (a) exact flat formula N sigma_min(theta) vs brute force over the full momentum grid (N=8,12,16) and vs a dense
#     overlap on 4x4x4x2 (flat links); (b) monotonicity of v along coordinate rays in w<0 (grid scan);
# (c) gauge invariance of the dense spectrum (random links, random gauge transformation).
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fa_common import v_of, Nsig_flat, dense_overlap, TT, T3, expm_herm, sites

t0 = time.time()
rng = np.random.default_rng(20261216)
print("(a1) brute force over all momenta and colours")
worst = 0.0
for N in (8, 12, 16):
    m = np.arange(N)
    for trial in range(40):
        th = rng.uniform(-np.pi, np.pi, 4) if trial % 2 else rng.uniform(0, np.pi/2, 4)
        if trial == 0: th = np.array([np.pi/2, 0, 0, 0]) + 1e-3*rng.uniform(size=4)
        best = np.inf
        for q in (-1, 0, 1):
            p0 = ((2*m + 1)*np.pi + 2*q*th[0])/N
            ps = [(2*np.pi*m + 2*q*th[j])/N for j in (1, 2, 3)]
            P = np.stack(np.meshgrid(p0, *ps, indexing='ij'), -1).reshape(-1, 4)
            best = min(best, v_of(P).min())
        ex = N*np.sqrt(best); fo = Nsig_flat(th, N)
        worst = max(worst, abs(ex - fo))
    print("   N=%2d  40 thetas  max|N sig_brute - N sig_formula| = %.2e" % (N, worst))

print("(a2) dense overlap 4x4x4x2 (L_0=4 antiperiodic), flat links exp(i (2 th_mu/L_mu) T^3)")
L = (4, 4, 4, 2); N = np.array(L, float); Vn = 128
for th in ([0.5, 0.3, 0.2, 0.1], [1.2, 0.0, 0.0, 0.0], [np.pi/2, 0.0, 0.0, 0.0], [0.3, 1.1, 0.4, 0.9]):
    th = np.array(th)
    links = [np.repeat(expm_herm(2*th[mu]/N[mu]*T3).real[None], Vn, 0) for mu in range(4)]
    D, hgap = dense_overlap(L, links)
    sv = np.sqrt(np.clip(np.linalg.eigvalsh(0.5*(D + D.conj().T)), 0, None)); del D
    print("   th=(%.3f,%.3f,%.3f,%.3f)  L0 sig_dense=%.12f  formula=%.12f  |H_W|min=%.3f" % (tuple(th) + (N[0]*sv[0], Nsig_flat(th, N), hgap)))

print("(b) monotonicity: v nondecreasing in |p_mu| along coordinate rays inside {w<0}, grid 41^4 on [0,pi/2]^4")
g = np.linspace(0, np.pi/2, 41)
P = np.stack(np.meshgrid(g, g, g, g, indexing='ij'), -1)
vv = v_of(P); w = (1 - np.cos(P)).sum(-1) - 1
bad = 0
for mu in range(4):
    dv = np.diff(vv, axis=mu)
    sl = [slice(None)]*4; sl[mu] = slice(1, None)
    inside = w[tuple(sl)] < 0
    bad += int((dv[inside] < -1e-15).sum())
print("   decreasing steps inside w<0: %d" % bad)

print("(c) gauge invariance, dense 4x4x4x2, random links (D*D = Re D used)")
links = []
for mu in range(4):
    A = rng.normal(size=(Vn, 3))*0.4
    links.append(np.array([expm_herm(np.einsum('a,abc->bc', a, TT)).real for a in A]))
D, _ = dense_overlap(L, links)
ev1 = np.linalg.eigvalsh(0.5*(D + D.conj().T)); del D
G = np.array([expm_herm(np.einsum('a,abc->bc', a, TT)).real for a in rng.normal(size=(Vn, 3))])
idx = sites(L)
links2 = []
for mu in range(4):
    e = np.zeros(4, int); e[mu] = 1
    y = (idx + e) % np.array(L)
    j = np.ravel_multi_index(tuple(y.T), L)
    links2.append(np.einsum('xab,xbc,xdc->xad', G, links[mu], G[j]))
D2, _ = dense_overlap(L, links2)
ev2 = np.linalg.eigvalsh(0.5*(D2 + D2.conj().T)); del D2
print("   max|spec(D*D)(U) - spec(D*D)(U^g)| = %.2e ;  lowest 8 v: %s" % (np.abs(ev1 - ev2).max(), " ".join("%.6f" % x for x in ev1[:8])))
print("[time %.1fs]" % (time.time() - t0))
