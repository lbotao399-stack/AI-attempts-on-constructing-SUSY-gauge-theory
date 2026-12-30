"""Collar w (Euclidean small-angle model of gauge_weight.md, as collar_consts.py: relative error O(240^-2)):
F(y) = exp(-1/(1-y^2)) (y<1), w_E(v) = int_{R^3} F(|y|)F(|y-v e|) d^3y = (2 pi / v) int_0^1 r F(r) int_{|r-v|}^{min(r+v,1)} s F(s) ds dr,
v = 240 * chord, chord = 2 sin(theta/2). Phi_w(v) = -log(w_E(v)/w_E(0)).
Author: Claude Opus 5.5. Usage: python collar_w.py"""
import numpy as np
from scipy.integrate import quad
F = lambda y: np.exp(-1.0 / (1.0 - y * y)) if y < 1 else 0.0
def wE(v):
    if v < 1e-9:
        return 4 * np.pi * quad(lambda r: r * r * F(r) ** 2, 0, 1, epsabs=0, epsrel=1e-13, limit=400)[0]
    inner = lambda r: quad(lambda s: s * F(s), abs(r - v), min(r + v, 1.0), epsabs=0, epsrel=1e-13, limit=400)[0] if abs(r - v) < 1 else 0.0
    lo = max(0.0, v - 1.0)
    return 2 * np.pi / v * quad(lambda r: r * F(r) * inner(r), lo, 1.0, epsabs=0, epsrel=1e-12, limit=400, points=[min(v, 1.0)] if v < 1 else None)[0]
W0 = wE(0.0)
def Phi(v): return -np.log(wE(v) / W0)
def dPhi(v, h=2e-3):
    return (Phi(v + h) - Phi(abs(v - h))) / (2 * h)   # Phi even
def d2Phi(v, h=2e-3):
    return (Phi(v + h) - 2 * Phi(v) + Phi(abs(v - h))) / h ** 2
if __name__ == '__main__':
    print(f"w_E(0) = {W0:.10e}")
    k2 = d2Phi(0.0, 1e-2)
    print(f"Phi_w''(0) (v units) = {k2:.6f};  kappa_w (theta units, Phi ~ kappa theta^2) = 240^2 Phi''(0)/2 = {240**2*k2/2:.1f}  [oneloop.out: 118096.7]")
    print("   v     w/w(0)       Phi'(v)     Phi''(v)    Phi'/v      Phi'/(v Phi''(0))  min(Phi'',Phi'/v)>0")
    for v in (0.1, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.7, 1.8, 1.9, 1.95):
        p1, p2 = dPhi(v), d2Phi(v)
        print(f"  {v:4.2f}  {np.exp(-Phi(v)):.4e}  {p1:11.4f}  {p2:11.4f}  {p1/v:9.4f}   {p1/(v*k2):9.4f}          {min(p2, p1/v) > 0}")
