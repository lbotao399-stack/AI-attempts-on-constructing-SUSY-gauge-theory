# F_2(ell,mu) = <Jbar, G Jbar>, Jbar = ell^{-4} sum_y j_y (block-averaged lasso current), method B.
import numpy as np, sys, time
sys.path.insert(0, '.')
from lasso import *
kind = sys.argv[1]; ells = [int(a) for a in sys.argv[2].split(',')]; mus = [int(a) for a in sys.argv[3].split(',')]
n = int(sys.argv[4]) if len(sys.argv) > 4 else 96
print('# kind ell mu  F2  F2/ell  tail  |Jbar|_2^2  maxdiv  [n=%d]' % n)
for ell in ells:
    j = int(round(np.log(ell)/np.log(3))) if kind == 'hier' else None
    for mu in mus:
        t0 = time.time()
        J = avg_current(ell, mu, kind, j)
        dv = divergence(J)
        F, body, tail, f0 = energy_field(J, Tmax=400.0*ell*ell, n=n)
        print('%s %3d %d %11.6f %9.6f %.2e %10.6f %.1e  [%.1fs]' % (kind, ell, mu, F, F/ell, tail, f0, dv, time.time()-t0), flush=True)
