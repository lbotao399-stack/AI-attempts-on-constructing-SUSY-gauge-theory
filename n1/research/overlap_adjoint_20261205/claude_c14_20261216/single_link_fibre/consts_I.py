# Constants of single_link_fibre.md: Theorem A (Remez on the fibre), Prop E (Carleman bound), Prop T (polynomial truncation).
import numpy as np
from scipy.integrate import quad
RF = 2 * np.arcsin(1 / 120); tRF = np.tan(RF); j0 = np.cos(RF) ** 4; g = 2 ** -0.5
zeta0 = 0.5 * np.log(1 + g)
print(f"R_F=2asin(1/120)={RF:.7f} tan R_F={tRF:.7f} j0=cos^4 R_F={j0:.6f} g=2^-1/2 zeta0={zeta0:.6f}")
print(f"kappa0 max: kappa0*tanR_F <= tanh(zeta0) -> kappa0 <= {np.tanh(zeta0)/tRF:.4f}")
for k0 in [3, 4, 6, 8, 15]:
    x = k0 * tRF; eps = 2 * x / (1 - x)
    line = f"kappa0={k0:2d}: x=kappa0 tanR_F={x:.6f} artanh x={np.arctanh(x):.6f} eps*=2x/(1-x)={eps:.5f}"
    if eps < g:
        J = quad(lambda t: 1.0 / (np.sqrt(g * g + t * t) - eps) ** 2, -np.inf, np.inf, limit=400)[0]
        c1 = 3 * eps * g / (g - eps); c2 = eps ** 2 * J / (16 * np.pi)
        line += f"  J={J:.5f} c1={c1:.5f} c2={c2:.6f}"
    print(line)
    for sF in [1.0, 226.2]:
        best = None
        for kap in np.arange(2.0, k0 - 0.49, 0.25):
            h = (k0 / kap + 1) / (k0 / kap - 1)
            a1 = h + np.log(48 * sF * k0 * (1 - 1 / kap) / j0) / np.log(kap)
            if best is None or a1 < best[1]: best = (kap, a1, h)
        if best: print(f"    s_F={sF:7.1f}: min_kappa a1 = {best[1]:.4f} at kappa={best[0]:.2f} (h={best[2]:.4f}); a0=log(8 s_F)={np.log(8*sF):.4f}")
    xi0 = (2 * k0 + 1) + np.sqrt((2 * k0 + 1) ** 2 + 1)
    if x < 1: print(f"    Prop T: xi0={xi0:.4f}; B_theta <= d*[2 log xi0 + log((1+tan^2R_F)/(1-x^2))] = d*{2*np.log(xi0)+np.log((1+tRF**2)/(1-x**2)):.4f}")
# Jensen lower bound factor and round-fibre s_F
print(f"Jensen: zero of order q on a ray at gnomonic distance <= rho: B_theta >= q*log(kappa0); log 6={np.log(6):.4f}, log 15={np.log(15):.4f}")
print(f"round fibre s_F = (4pi/3) * R^3 sup p^w = (4pi/3)*54.0 = {4*np.pi/3*54.0:.1f}")
