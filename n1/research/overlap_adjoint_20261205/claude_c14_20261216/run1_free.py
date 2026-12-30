import time, numpy as np
from flat_terminal import u_field, coeffs
N, b = 96, 3; x = 2.0/(b+1)
t = time.time()
a, u = u_field(N, b, (0.0, 0.0, 0.0, 0.0), 1)
c0, cv, sig = coeffs(u, x)
print("b=3 N=96 identity links: max|a-1| =", float(np.abs(a-1).max()))
print("sigma_min(A_free) =", float(sig.min()), " 1/97 =", 1/97, " x*max|u| =", float(x*np.sqrt((u**2).sum(0)).max()))
print("log(p_c/p_0)_free = sum over 3 colors, K of log(1+x^2|u|^2) =", float(3*np.log(1+x*x*(u**2).sum(0)).sum()))
a, u = u_field(N, b, (np.pi/4, 0.0, 0.0, 0.0), 1)
c0, cv, sig = coeffs(u, x)
print("theta0=pi/4 (Delta=pi/2), charge+1: sigma_min =", float(sig.min()), " 1/193 =", 1/193, " max|a-1| =", float(np.abs(a-1).max()))

