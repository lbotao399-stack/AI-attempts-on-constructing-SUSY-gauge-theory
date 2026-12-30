# functions of s1_flat.py (Claude Opus 5.5)
import numpy as np
from common import u_block_t, sigma_of_u
def smin_t(theta0, c):
    """sigma_min(A_flat(theta0,0,0,0)) over q in {0,+1,-1}, all K0, spatial K=0 (temporal aliases only)."""
    N = 32*c; x = 2.0/(c+1)
    K0 = (2*np.arange(32)+1)*np.pi/N
    best = 1.0
    for q in (0, 1, -1):
        for k in K0:
            s = sigma_of_u(u_block_t(np.array([k + 2*q*theta0/N, 0, 0, 0]), c), x)
            best = min(best, s)
    return best

def gh(h): return h/(h + 96*np.pi)

