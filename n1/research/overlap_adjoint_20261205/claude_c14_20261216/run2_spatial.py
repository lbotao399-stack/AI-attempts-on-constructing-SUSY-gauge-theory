# #606 comparator (spatial links = 1) versus flat field with spatial holonomy theta_1.
import numpy as np
from flat_terminal import u_field, coeffs
N, b = 96, 3; x = 2.0/(b+1)
_, u0n = u_field(N, b, (0.0, 0.0, 0.0, 0.0), 0); s0n = coeffs(u0n, x)[2].ravel()
def lists(th):
    out = {}
    for q in (1, -1):
        _, u = u_field(N, b, th, q); out[q] = coeffs(u, x)
    return out
print("threshold for (5) of #607: p g_h^2/16 <= (1/97)^2/16 = %.3e" % ((1/97)**2/16))
for th0 in (0.0, np.pi/8):
    H = lists((th0, 0.0, 0.0, 0.0))
    for th1 in (1e-3, 1e-2, 1e-1, 0.5, np.pi/2):
        U = lists((th0, th1, 0.0, 0.0))
        lit = {q: 4*(((U[q][0]-H[q][0])**2).sum() + ((U[q][1]-H[q][1])**2).sum()) for q in (1, -1)}
        sU = np.sort(np.concatenate([s0n, U[1][2].ravel(), U[-1][2].ravel()]))
        sH = np.sort(np.concatenate([s0n, H[1][2].ravel(), H[-1][2].ravel()]))
        mir = 4*((sU-sH)**2).sum()
        print("theta0=%.4f theta1=%.4g  literal HS^2: q=+1 %.6e q=-1 %.6e total %.6e   Mirsky^2 %.6e"
              % (th0, th1, lit[1], lit[-1], lit[1]+lit[-1], mir))
