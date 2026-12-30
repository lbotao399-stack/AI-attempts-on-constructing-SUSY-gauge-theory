"""One-loop (Feynman gauge) lattice Wilson-loop sums for d x d squares, 4D.
G(x) = int d^4k/(2pi)^4 e^{ikx}/khat^2, khat^2 = sum 4 sin^2(k/2) = int_0^inf prod_mu ive(x_mu,2t) dt.
V1(d) = <j, Delta^{-1} j> = 4*S_self(d) - 4*S_opp(d),
S_self = sum_{a,b<d} G((a-b)e1), S_opp = sum_{a,b<d} G((a-b)e1 + d e2).
1 - <1/2 Tr W> = (g^2 C_F/2) V1 = (3/(2 beta)) V1 + O(beta^-2)  (SU(2), g^2 = 4/beta).
Also: torus 8^4 version (k != 0), and collar shift beta_eff - beta.
"""
import numpy as np
from scipy.special import ive
from scipy.integrate import quad
from functools import lru_cache

def G_int(x, dim=4):
    x = tuple(abs(int(v)) for v in x) + (0,) * (dim - len(x))
    f = lambda t: np.prod([ive(xi, 2 * t) for xi in x])
    # split integral for accuracy
    s = 0.0
    edges = [0, 1, 10, 100, 1000, 1e4, 1e5, np.inf]
    for a, b in zip(edges[:-1], edges[1:]):
        v, e = quad(f, a, b, limit=400, epsabs=1e-14, epsrel=1e-12)
        s += v
    return s

@lru_cache(maxsize=None)
def G4(n, m):
    return G_int((n, m, 0, 0), 4)

def V1(d):
    S_self = sum((d - abs(n)) * G4(n, 0) for n in range(-(d - 1), d))
    S_opp = sum((d - abs(n)) * G4(n, d) for n in range(-(d - 1), d))
    return 4 * S_self - 4 * S_opp, S_self, S_opp

def V1_torus(d, N=8):
    k = 2 * np.pi * np.arange(N) / N
    K1, K2, K3, K4 = np.meshgrid(k, k, k, k, indexing='ij')
    kh2 = 4 * (np.sin(K1 / 2) ** 2 + np.sin(K2 / 2) ** 2 + np.sin(K3 / 2) ** 2 + np.sin(K4 / 2) ** 2)
    chi = lambda q: np.sum([np.exp(1j * q * a) for a in range(d)], axis=0)
    j1 = chi(K1) * (1 - np.exp(1j * d * K2))
    j2 = chi(K2) * (1 - np.exp(1j * d * K1))
    num = np.abs(j1) ** 2 + np.abs(j2) ** 2
    mask = kh2 > 1e-12
    return np.sum(num[mask] / kh2[mask]) / N ** 4

if __name__ == '__main__':
    # G3(0) with analytic large-t tail (ive(0,x) ~ (2 pi x)^(-1/2)(1+1/(8x)+9/(128x^2)))
    f3 = lambda t: ive(0, 2 * t) ** 3
    T = 2e4
    G3_0 = sum(quad(f3, a, b, limit=500, epsabs=1e-15, epsrel=1e-13)[0]
               for a, b in zip([0, 1, 10, 100, 1000, 5000], [1, 10, 100, 1000, 5000, T]))
    G3_0 += quad(lambda t: ((4 * np.pi * t) ** -0.5 * (1 + 1 / (16 * t) + 9 / (512 * t * t))) ** 3, T, np.inf, epsabs=1e-16)[0]
    print(f"G3(0) = {G3_0:.10f}   (Watson/2 = 0.2527310098)")
    print(f"G4(0) = {G4(0,0):.10f}, G4(e1) = {G4(1,0):.10f}, G4(0)-G4(e1) = {G4(0,0)-G4(1,0):.10f} (exact 1/8)")
    # line sum check
    ls = G4(0, 0) + 2 * sum(G4(n, 0) for n in range(1, 400))
    tail = 2 * sum(1 / (4 * np.pi ** 2 * n ** 2) for n in range(400, 200000))
    print(f"sum_n G4(n e1) (|n|<400) + continuum tail = {ls+tail:.8f}  vs G3(0)")
    print()
    print(" d   V1(d)       S_self      S_opp      4G3(0)d-(2/pi^2)ln d   resid c(d)   V1/d    V1_torus8  (3/2)V1")
    for d in list(range(1, 17)) + [24, 32, 48, 64]:
        v, ss, so = V1(d)
        lead = 4 * G3_0 * d - (2 / np.pi ** 2) * np.log(d)
        vt = V1_torus(d) if d <= 4 else float('nan')
        print(f"{d:3d} {v:11.6f} {ss:11.6f} {so:10.6f} {lead:14.6f} {v-lead:12.6f} {v/d:8.5f} {vt:10.6f} {1.5*v:9.5f}")
    # continuum constant check for opposite sides: (pi/2 - ln2)/(4 pi^2) per ordered pair-> S_opp -> (pi/2-ln 2)/(4 pi^2)
    print(f"continuum S_opp limit (pi/2-ln2)/(4pi^2) = {(np.pi/2-np.log(2))/(4*np.pi**2):.6f}")
    # collar shift: beta_eff - beta = 240^2 * (1/3) int |grad g|^2 / int g^2, g(y)=exp(-1/(1-|y|^2)) on unit ball (R^3)
    g = lambda r: np.exp(-1 / (1 - r * r)) if r < 1 else 0.0
    gp = lambda r: g(r) * (-2 * r / (1 - r * r) ** 2) if r < 1 else 0.0
    num = quad(lambda r: gp(r) ** 2 * r * r, 0, 1, limit=400)[0]
    den = quad(lambda r: g(r) ** 2 * r * r, 0, 1, limit=400)[0]
    print(f"collar: beta_eff - beta = 240^2*(1/3)*{num/den:.6f} = {240**2*num/den/3:.1f}")
