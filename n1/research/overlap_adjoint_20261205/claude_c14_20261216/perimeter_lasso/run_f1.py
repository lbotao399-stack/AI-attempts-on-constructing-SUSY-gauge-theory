# F_1(ell,mu) = ell^{-4} sum_y V_1(C_y): per-loop Gaussian energy of the lasso loops (method A).
import numpy as np, sys, time
sys.path.insert(0, '.')
from lasso import *
kind = sys.argv[1]; ells = [int(a) for a in sys.argv[2].split(',')]; nmax = int(sys.argv[3])
rng = np.random.default_rng(20261216)
print('# kind ell mu ny  mean(V1)  sem  mean(V1)/ell  max(V1)/ell  mean|C|  mean(V1/|C|)  V1(y=ell-1)/ell')
for ell in ells:
    j = int(round(np.log(ell)/np.log(3))) if kind == 'hier' else None
    if ell**4 <= nmax:
        y = np.indices([ell]*4).reshape(4, -1).T
    else:
        y = rng.integers(0, ell, size=(nmax, 4))
    y = np.vstack([y, np.full((1, 4), ell-1)])
    for mu in range(4):
        t0 = time.time()
        runs = runs_hier(y, j) if kind == 'hier' else runs_canon(y)
        segs = lasso_segments(y, mu, ell, runs)
        vals = []
        for b in range(0, y.shape[0], 1000):
            sb = [(a, s[b:b+1000], L[b:b+1000], g) for (a, s, L, g) in segs]
            v, _, _ = energy_segments(sb, Tmax=400.0*ell*ell, n=160)
            vals.append(v)
        v = np.concatenate(vals); vw = v[-1]; v = v[:-1]
        # loop length after cancellation of overlapping opposite links = |C| = 2*sum_{nu!=mu} y_nu + 2*ell - ... ; use L1 of current
        perim = 2*(y[:-1].sum(1) - y[:-1, mu]) + 2*ell
        print('%s %3d %d %6d %10.5f %8.5f %8.5f %8.5f %9.3f %8.5f %8.5f  [%.1fs]' % (kind, ell, mu, v.size, v.mean(), v.std()/np.sqrt(v.size),
              v.mean()/ell, v.max()/ell, perim.mean(), (v/perim).mean(), vw/ell, time.time()-t0), flush=True)
