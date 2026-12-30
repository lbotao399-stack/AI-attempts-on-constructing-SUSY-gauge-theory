# One-loop lattice log-determinants on the fundamental cube [0,pi/2]^4 (Chebyshev-Lobatto tensor grid).
#  H_P(th) = sum_{k!=0} log lam_k(th) - sum_{k!=0} log lam_k(0)                  (charged gauge+ghost: weight e^{-2 H_P})
#  H_A(th) = sum_{k!=k*} log lam_k(th+pi/2 e0) - sum_{k!=0} log lam_k(0), k*=(-1,0,0,0)  (antiperiodic scalar, massless gluino)
import numpy as np, time, sys
from lib import H_tensor, cheb_nodes, tensor_eval

rng = np.random.default_rng(7)
Ptest = rng.uniform(0, np.pi/2, size=(200, 4))
for N in (96, 288, 864, 2592):
    t0 = time.time()
    out = {}
    for n in (15, 19):
        xn = cheb_nodes(n)
        HP = H_tensor(xn, N, 0, 0.0)
        HA = H_tensor(xn, N, -1, np.pi/2)
        out[n] = (xn, HP, HA)
    xn15, HP15, HA15 = out[15]; xn19, HP19, HA19 = out[19]
    eP = np.abs(tensor_eval(HP15, xn15, Ptest) - tensor_eval(HP19, xn19, Ptest)).max()
    eA = np.abs(tensor_eval(HA15, xn15, Ptest) - tensor_eval(HA19, xn19, Ptest)).max()
    np.savez("H_N%d.npz" % N, xn=xn19, HP=HP19, HA=HA19)
    pts = np.array([[0, 0, 0, 0], [np.pi/4, 0, 0, 0], [np.pi/2, 0, 0, 0], [0, np.pi/2, 0, 0],
                    [np.pi/2]*4, [np.pi/4, np.pi/4, np.pi/4, np.pi/4], [np.pi/3, 0.2, 0.7, 1.3]])
    vP = tensor_eval(HP19, xn19, pts); vA = tensor_eval(HA19, xn19, pts)
    print("N=%5d  interp 15 vs 19: max|dH_P|=%.1e max|dH_A|=%.1e   (%.1fs)" % (N, eP, eA, time.time()-t0))
    for p, a, b in zip(pts, vP, vA):
        print("   th=(%.4f,%.4f,%.4f,%.4f)  H_P=%+.10f  H_A=%+.10f" % (tuple(p) + (a, b)))
    sys.stdout.flush()
