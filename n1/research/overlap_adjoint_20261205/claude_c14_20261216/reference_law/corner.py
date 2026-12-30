# Exact constant-mode quartic model in the corner |Z| < Rc (lambda-scaled, X = lambda^{-1/4} Z, Z real 3x4):
#   density e^{-2 e_2(Z Z^T)} d^12 Z ;  d^12 Z = 4 pi^6 Delta(x,y,z) dx dy dz (ordered) x (uniform frames)
#   temporal Polyakov angle of the constant link: theta_0 = |X_0| = lambda^{-1/4} |Z e_0|,
#   |Z e_0|^2 = x v1^2 + y v2^2 + z v3^2, (v1^2..v4^2) ~ Dirichlet(1/2,1/2,1/2,1/2)  (right O(4) invariance).
# Output: total M_Z(Rc), and with the smooth radial cutoff chi(|Z|) (=1 on [0,R1], C^infty step to 0 at R2=Rc)
# the chi-weighted mass and the chi-weighted histogram of zeta0 = |Z e_0|.
import numpy as np
from numpy.polynomial.legendre import leggauss

Rc = 8.0; R1 = 4.0; R2 = Rc*Rc; C = 4*np.pi**6
def chi(R):
    x = np.clip((Rc - R)/(Rc - R1), 0, 1)
    with np.errstate(divide='ignore', over='ignore'):
        a = np.where(x > 0, np.exp(-1/np.maximum(x, 1e-300)), 0.0); b = np.where(x < 1, np.exp(-1/np.maximum(1 - x, 1e-300)), 0.0)
    return a/(a + b)
def gl(a, b, n):
    x, w = leggauss(n)
    return (a + b)/2 + (b - a)/2*x, (b - a)/2*w
def panels(edges, n):
    X, W = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        x, w = gl(a, b, n); X.append(x); W.append(w)
    return np.concatenate(X), np.concatenate(W)

xs, wx = panels([0, 0.25, 1, 2, 4, 8, 12, 16, 24, 32, 40, 48, 56, 64], 20)
nodes = []; weights = []
for x, ax in zip(xs, wx):
    vmax = min(x*x, x*(R2 - x))
    if vmax <= 0: continue
    vstar = x*(R2 - x)/2
    ve = sorted(set([0] + [e for e in (0.25, 1.0, 3.0, 8.0, vstar) if 0 < e < vmax] + [vmax]))
    vs, wv = panels(ve, 12)
    for v, av in zip(vs, wv):
        wmax = min(v, x*(R2 - x) - v)
        if wmax <= 0: continue
        we = [0] + [e for e in (0.25, 1.0, 3.0) if e < wmax] + [wmax]
        ws, ww = panels(we, 10)
        f = (1 - v/x**2)*(1 - ws/x**2)*(v - ws)*np.exp(-2*(v + ws + v*ws/x**2))/x
        nodes.append(np.stack([np.full_like(ws, x), np.full_like(ws, v/x), ws/x], 1))
        weights.append(C*ax*av*ww*f)
P = np.concatenate(nodes); Wt = np.concatenate(weights)
MZ = Wt.sum()
Rn = np.sqrt(P.sum(1)); Wchi = Wt*chi(Rn)
print("M_Z(4) on same nodes = %.6f (504.596170) ; M_Z(8) = %.6f (838.119897)" % (Wt[Rn <= 4].sum(), MZ))
print("chi-weighted mass Mchi = %.6f ; (pi^6/2)(log 4 + c_chi) + B_Z check: c_chi = %.6f" % (Wchi.sum(), (Wchi.sum() + 161.434389)/(np.pi**6/2) - np.log(4)))
print("quadrature nodes %d ;  M_Z(%.1f) = %.6f   (consts.py: M_Z(8) = 838.119897)" % (len(Wt), Rc, MZ))
rng = np.random.default_rng(20261216)
K = 256
g = rng.standard_normal((K, 4))**2
D = g/g.sum(1, keepdims=True)                           # Dirichlet(1/2,...)
edges = np.linspace(0, Rc, 16001)
hist = np.zeros(len(edges) - 1)
for s in range(0, len(Wt), 4000):
    p = P[s:s+4000]; w = Wchi[s:s+4000]
    q = p[:, 0:1]*D[None, :, 0] + p[:, 1:2]*D[None, :, 1] + p[:, 2:3]*D[None, :, 2]
    z = np.sqrt(q)
    hist += np.histogram(z.ravel(), bins=edges, weights=np.repeat(w/K, K))[0]
print("histogram mass %.6f ; mean zeta0 = %.6f ; P(zeta0 < 1) = %.6f" %
      (hist.sum(), (hist*(edges[1:] + edges[:-1])/2).sum()/hist.sum(), hist[edges[1:] <= 1].sum()/hist.sum()))
np.savez("corner.npz", edges=edges, hist=hist, MZ=MZ, Mchi=Wchi.sum(), Rc=Rc, R1=R1)
