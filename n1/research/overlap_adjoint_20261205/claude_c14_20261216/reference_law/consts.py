# Constants for the corrected reference law nu.
#  (a) collar stiffness kappa_w:  -log w(U) = -log w(1) + kappa_w (2 - Tr U) + O((2-Tr U)^2)
#      w = f*f on SU(2), f(U) = exp[-1/(1-240^2(2-Tr U))]   (gauge_weight.md section 1)
#      Euclidean (exponential-chart) evaluation: kappa_w = int|grad F|^2 / (6 int F^2), F(v) = f(e^{i v.sigma})
#  (b) SU(2) commutator identity  1/2 Tr(U V U^-1 V^-1) = 1 - 2 sin^2 a sin^2 b |n x m|^2
#  (c) 3x4 singular-value measure constant C (d^12 Z = C Delta(x) dx dy dz, ordered) and the finite part B_Z of
#      M_Z(R) = int_{|Z|<R} exp(-2 e_2(Z Z^T)) d^12 Z = (pi^6/2) log R + B_Z + o(1)
#  (d) phi(s) = s g(s), g(s) = int_0^1 exp(-s(1-t^2)) dt = D(sqrt s)/sqrt s  (Dawson D)
#  (e) G3_N(0) = N^-3 sum_{k_s != 0} 1/sum_j 4 sin^2(k_j/2)
import numpy as np
from scipy import integrate, special
np.set_printoptions(precision=12)

# (a)
def F(s):
    return np.where(s < 1, np.exp(-1.0/np.clip(1 - s*s, 1e-300, None)), 0.0)
def dF(s):
    return np.where(s < 1, F(s)*(-2*s/np.clip(1 - s*s, 1e-300, None)**2), 0.0)
num = integrate.quad(lambda s: dF(s)**2*s*s, 0, 1, limit=400, epsabs=0, epsrel=1e-13)[0]
den = integrate.quad(lambda s: F(s)**2*s*s, 0, 1, limit=400, epsabs=0, epsrel=1e-13)[0]
Rrat = num/den
kappa_w = 240.0**2*Rrat/6.0
print("(a) R = int F'^2 s^2 / int F^2 s^2 = %.10f" % Rrat)
print("    kappa_w = 240^2 R/6 = %.4f ;  2 kappa_w = %.4f  (Hess_{S^3}(-log w)(1) = 2 kappa_w; repo lower bound 57597)" % (kappa_w, 2*kappa_w))
# direct check on SU(2): w(U) for U = exp(i u sigma_3) by Haar integral in exponential chart, rotational reduction
def w_of(u):
    # w(u) = int F(|v|) F(|v-u e3|) (sin|v|/|v|)^2 d^3v / (2 pi^2), |v| in units of rad; F argument 240*chord
    # chord: 2 - Tr V = 2 - 2 cos|v| ; f = exp(-1/(1-240^2 (2-2cos|v|)))
    def fr(r):
        e = 240.0**2*(2 - 2*np.cos(r))
        return np.where(e < 1, np.exp(-1.0/np.clip(1 - e, 1e-300, None)), 0.0)
    rmax = 2*np.arcsin(1/480.0)
    def inner(r):
        # angle integral over cos t of fr(|v - u e3|) ; |v-u e3| is not the SU(2) distance of V^-1 U exactly;
        # use exact SU(2): Tr(U^-1 V) = 2(cos u cos r + sin u sin r cos t)
        ct = np.linspace(-1, 1, 4001)
        tr = 2*(np.cos(u)*np.cos(r) + np.sin(u)*np.sin(r)*ct)
        e = 240.0**2*(2 - tr)
        val = np.where(e < 1, np.exp(-1.0/np.clip(1 - e, 1e-300, None)), 0.0)
        return np.trapezoid(val, ct)*2*np.pi
    rr = np.linspace(0, rmax, 4001)
    vals = np.array([fr(r)*inner(r)*np.sin(r)**2 for r in rr])
    return np.trapezoid(vals, rr)/(2*np.pi**2)
w0 = w_of(0.0)
for u in (2e-4, 4e-4, 8e-4):
    wu = w_of(u)
    eps = 2 - 2*np.cos(u)
    print("    exact SU(2) quadrature: u=%.1e  -log(w(u)/w(1))/(2-Tr U) = %.4f" % (u, -np.log(wu/w0)/eps))

# (b)
rng = np.random.default_rng(1)
sig = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]], complex)]
def su2(a, n):
    return np.cos(a)*np.eye(2) + 1j*np.sin(a)*sum(n[i]*sig[i] for i in range(3))
err = 0.0
for _ in range(200):
    a, b = rng.uniform(0, np.pi, 2); n = rng.normal(size=3); n /= np.linalg.norm(n); m = rng.normal(size=3); m /= np.linalg.norm(m)
    U, V = su2(a, n), su2(b, m)
    lhs = 0.5*np.trace(U@V@np.linalg.inv(U)@np.linalg.inv(V)).real
    rhs = 1 - 2*np.sin(a)**2*np.sin(b)**2*np.linalg.norm(np.cross(n, m))**2
    err = max(err, abs(lhs - rhs))
print("(b) max |1/2 Tr[U,V]_grp - (1 - 2 sin^2a sin^2b |n x m|^2)| over 200 samples = %.2e" % err)

# (c) ordered x>y>z>0 : int Delta e^{-(x+y+z)} = 1/4 (Selberg, gamma=1/2, a=1, n=3 gives 3/2 unordered)
val = integrate.tplquad(lambda z, y, x: (x-y)*(x-z)*(y-z)*np.exp(-(x+y+z)), 0, 60, 0, lambda x: x, 0, lambda x, y: y,
                        epsabs=1e-12, epsrel=1e-10)[0]
Cmeas = np.pi**6/val
print("(c) int_ordered Delta e^{-sum} = %.12f (1/4) ;  C = pi^6/that = %.6f ; 4 pi^6 = %.6f" % (val, Cmeas, 4*np.pi**6))
# M_Z(R) via x = largest; inner variables v = x y, w = x z (as in holonomy_tube_terminal_hierarchy.md):
# Delta dx dy dz = x^-1 (1-v/x^2)(1-w/x^2)(v-w) dv dw dx,  e_2 = v + w + v w / x^2 ; region w<v<x^2, x+(v+w)/x <= R^2
def MZ(R):
    R2 = R*R
    def inner_x(x):
        if x <= 0: return 0.0
        vmax = min(x*x, x*(R2 - x))
        if vmax <= 0: return 0.0
        def fv(v):
            wmax = min(v, x*(R2 - x) - v)
            if wmax <= 0: return 0.0
            return integrate.quad(lambda w: (1-v/x**2)*(1-w/x**2)*(v-w)*np.exp(-2*(v+w+v*w/x**2)), 0, wmax,
                                  epsabs=1e-14, epsrel=1e-11, limit=200)[0]
        brk = [b for b in (1.0, 4.0, 16.0) if b < vmax]
        return integrate.quad(fv, 0, vmax, points=brk or None, epsabs=1e-14, epsrel=1e-10, limit=200)[0]/x
    # x ranges over [x_min, R2]; x is the largest Gram eigenvalue: x >= (x+y+z)/3 ; the integrand constraint handles it
    pts = [p for p in (0.5, 1, 2, 4, 8, 16, 64) if p < R2]
    return Cmeas*integrate.quad(inner_x, 0, R2, points=pts, epsabs=1e-12, epsrel=1e-9, limit=400)[0]
print("    M_Z(R) - (pi^6/2) log R :")
for R in (4.0, 8.0, 16.0, 32.0, 64.0):
    m = MZ(R)
    print("      R=%5.1f  M_Z=%.6f  B_Z(R)=%.6f" % (R, m, m - np.pi**6/2*np.log(R)))

# (d)
xs = np.linspace(1e-6, 20, 2000001)
phi = xs*special.dawsn(xs)        # = s g(s) at s = x^2
i = phi.argmax()
print("(d) phi(s)=s g(s)=sqrt(s) D(sqrt s): max %.10f at s=%.6f ; phi(inf)=1/2" % (phi[i], xs[i]**2))

# (e)
for N in (24, 48, 96, 192):
    k = 2*np.pi*np.arange(N)/N
    l1 = 4*np.sin(k/2)**2
    L = l1[:, None, None] + l1[None, :, None] + l1[None, None, :]
    L[0, 0, 0] = np.inf
    print("(e) N=%3d  G3_N(0) = %.8f" % (N, (1.0/L).sum()/N**3))
