# Validate H_tensor (heat-kernel) against brute-force momentum sums at small N.
import numpy as np, time
from lib import H_tensor

def brute(N, th, kstar0, shift0):
    k = np.arange(N)
    kk = np.meshgrid(k, k, k, k, indexing='ij')
    thp = np.array(th) + np.array([shift0, 0, 0, 0])
    lam = sum(4*np.sin((np.pi*kk[mu] + thp[mu])/N)**2 for mu in range(4))
    ks = [kstar0 % N, 0, 0, 0]
    lam[tuple(ks)] = 1.0
    lam0 = sum(4*np.sin(np.pi*kk[mu]/N)**2 for mu in range(4))
    lam0[0, 0, 0, 0] = 1.0
    return np.log(lam).sum() - np.log(lam0).sum()

nodes = np.array([0.0, 0.37, 1.1, np.pi/2])
for N in (8, 12, 16):
    for (ks, sh, name) in ((0, 0.0, "P"), (-1, np.pi/2, "A")):
        t0 = time.time()
        H = H_tensor(nodes, N, ks, sh)
        err = 0.0
        for idx in [(0, 0, 0, 0), (1, 2, 0, 3), (3, 3, 3, 3), (2, 1, 1, 0), (3, 0, 0, 0), (0, 3, 2, 1)]:
            th = nodes[list(idx)]
            b = brute(N, th, ks, sh)
            err = max(err, abs(H[idx] - b))
            print("N=%2d %s th=(%.3f,%.3f,%.3f,%.3f)  heat=%.12f  brute=%.12f" % ((N, name) + tuple(th) + (H[idx], b)))
        print("N=%2d %s  max|diff| = %.2e   (%.1fs)" % (N, name, err, time.time()-t0))
