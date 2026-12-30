# Production: first-order sqrt(lam)||dA||_op for Gaussian Landau fields, coarse M^4, block c.  Claude Opus 5.5.
# frames: 'root' = Landau frame at block roots; 'mean' = block-mean transport phase removed;
#         'opt'  = (dense only) least-squares coarse frame on top of 'mean' (first order: dA - i[Om, A0]).
# usage: python3 s3_run.py M c nsamp seed [lanczos_steps] [frames]
import sys, time, numpy as np
from lin4d import Lat, lanczos_top
M, c, ns, seed = map(int, sys.argv[1:5]); ksteps = int(sys.argv[5]) if len(sys.argv) > 5 else 24
FRAMES = tuple(sys.argv[6].split(',')) if len(sys.argv) > 6 else ('root', 'mean')
LAM = 236193.3
t00 = time.time()
L = Lat(M, c); N = L.N; x = L.x; nc = 4*M**4
Y0 = L.Y0_dense(); A0 = np.linalg.inv(np.eye(nc) + 1j*x*Y0); A0h = A0.conj().T
sv0 = np.sort(np.linalg.svd(A0, compute_uv=False))
print("M=%d c=%d N=%d x=%.4f: sigma_min(A0)=%.6e sigma_max=%.6e ; quad nodes %d" % (M, c, N, x, sv0[0], sv0[-1], len(L.tq)), flush=True)
rng = np.random.default_rng(seed)
# frame basis for least squares: E_X = i[P_X, A0]
if nc <= 256:
    Es = []
    for X in range(M**4):
        P = np.zeros(nc); P[4*X:4*X+4] = 1
        Es.append(1j*(P[:, None]*A0 - A0*P[None, :]))
    Gm = np.array([[np.vdot(E1, E2).real for E2 in Es] for E1 in Es])
for s in range(ns):
    a = L.landau_field(rng)
    out = []; keep = {}
    for fr in FRAMES:
        ap = L.tree_gauge(a, fr)
        if nc <= 256:
            dY = np.zeros((nc, nc), complex)
            for j in range(nc):
                v = np.zeros(nc, complex); v[j] = 1; dY[:, j] = L.dY(ap, v)
            dY = 0.5*(dY + dY.conj().T)
            dA = -1j*x*A0 @ dY @ A0
            out.append("%s %.4f" % (fr, np.linalg.norm(dA, 2))); keep[fr] = dA
            if fr == 'mean':
                bvec = np.array([np.vdot(E, dA).real for E in Es])
                om = np.linalg.lstsq(Gm, bvec, rcond=1e-10)[0]
                dAo = dA - sum(o*E for o, E in zip(om, Es))
                out.append("opt %.4f (HS %.3f->%.3f)" % (np.linalg.norm(dAo, 2), np.linalg.norm(dA), np.linalg.norm(dAo)))
                sv1 = np.sort(np.linalg.svd(A0 + dA/np.sqrt(LAM), compute_uv=False))
                out.append("frame-free LB %.4f" % (np.abs(sv1 - sv0).max()*np.sqrt(LAM)))
        else:
            def B(v):
                w = A0 @ v; w = L.dY(ap, w); w = -1j*x*(A0 @ w)
                z = A0h @ w; z = L.dY(ap, z); z = 1j*x*(A0h @ z)
                return z
            est = lanczos_top(B, nc, ksteps, np.random.default_rng(seed + 1000 + s))
            out.append("%s %.4f/%.4f/%.4f(steps %d/%d/%d)" % (fr, np.sqrt(est[-9]), np.sqrt(est[-5]), np.sqrt(est[-1]), ksteps - 8, ksteps - 4, ksteps))
    if 'root' in keep and 'none' in keep:
        out.append("transport part ||dA_root-dA_none|| %.4f" % np.linalg.norm(keep['root'] - keep['none'], 2))
    print("  s=%d sqrt(lam)||dA||op: %s | sup|a|=%.3f [%.0fs]" % (s, " ; ".join(out), np.abs(a).max(), time.time() - t00), flush=True)
print("time %.1f s" % (time.time() - t00))
