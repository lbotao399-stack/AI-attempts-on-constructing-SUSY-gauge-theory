"""Collar constants (small-angle Euclidean approximation, relative error O(240^-2)):
 F(x) = exp(-1/(1-240^2 |x|^2)), w(u) = int F(x)F(x-u) d^3x (radial), ratio w(u)/w(0) at 240|u| = 1.5 (||1-V|| = 3/480);
 Haar ball ratio h = [Haar(B(r/2)) - Haar(B(r/4))]/Haar(B(r)), r = 1/120, B(rho) = {||1-U||_op < rho}."""
import numpy as np
from scipy.integrate import quad, dblquad
G = lambda y: np.exp(-1/(1-y*y)) if y < 1 else 0.0
def w(v):  # in units y = 240 x, v = 240 u
    f = lambda c, r: r*r*G(r)*G(np.sqrt(max(r*r+v*v-2*r*v*c, 0)))
    return 2*np.pi*dblquad(f, 0, 1, -1, 1, epsabs=1e-14)[0]
w0 = w(0.0)
for v in (0.5, 1.0, 1.5, 1.9):
    print(f"240|u|={v}: w/w(1) = {w(v)/w0:.4e}")
print(f"Gaussian approx exp(-kappa u^2), kappa=236193/2: at 240|u|=1.5 -> {np.exp(-118096.6*(1.5/240)**2):.4e}")
haar = lambda rho: (2/np.pi)*quad(lambda t: np.sin(t)**2, 0, 2*np.arcsin(rho/2))[0]
r = 1/120
h = (haar(r/2)-haar(r/4))/haar(r)
print(f"h = {h:.6f} (7/64 = {7/64:.6f})")
q = (w(1.5)/w0)**6*h
print(f"c_* = (w_min/w(1))^6 h = {q:.4e}, log(1/c_*) = {np.log(1/q):.2f}")
print(f"Wilson (no collar): Haar(||1-U||>=1) = {1-haar(1.0):.6f}")
