# Validate oneloop4d.py first-order W against dense finite differences (Claude Opus 5.5). Usage: python3 check_fo.py M c
import sys, time
import numpy as np
import warnings
warnings.filterwarnings("ignore", message=".*encountered in matmul")  # spurious Accelerate FP flags
from lib import Lat
t0 = time.time()
M, c = map(int, sys.argv[1:3]); N = M*c
dat = np.load('dump_M%d_c%d.npz' % (M, c)); phit = dat['phit']; Fc = dat['Fc']
lat = Lat((N,)*4, 1)
Imh = lambda Z: (Z - Z.conj().T)/2j
def YK(eps):
    U = [np.exp(1j*eps*phit[mu].ravel()).reshape(-1, 1, 1) for mu in range(4)]
    D, _ = lat.overlap(U); Q, Ub, C = lat.blockQ(U, c); Db, _ = C.overlap(Ub)
    Y = Q @ Imh(np.linalg.inv(D)) @ Q.conj().T; K = Imh(np.linalg.inv(Db))
    return Fc @ Y @ Fc.conj().T, Fc @ K @ Fc.conj().T
for eps in (1e-3, 1e-4):
    Yp, Kp = YK(eps); Ym, Km = YK(-eps)
    dY = (Yp - Ym)/(2*eps); dK = (Kp - Km)/(2*eps)
    print('eps=%.0e  ||dY_fd - dY||/||dY|| = %.2e   ||dK_fd - dK||/||dK|| = %.2e' %
          (eps, np.linalg.norm(dY - dat['dY'], 2)/np.linalg.norm(dat['dY'], 2), np.linalg.norm(dK - dat['dK'], 2)/np.linalg.norm(dat['dK'], 2)))
print('[time %.1f s]' % (time.time() - t0))
