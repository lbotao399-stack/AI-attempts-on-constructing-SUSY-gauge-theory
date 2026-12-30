# (i) rigorous star bounds at small lambda (lambda_min = lambda), N=96, top law; (ii) lambda -> 0 (Haar-type) limit;
# (iii) rigorous bound for the perimeter-smeared law nu_sigma over a sigma grid; (iv) Z~(lambda) decomposition;
# (v) N at which the unsmeared law violates the (5a) budget through the one-loop perimeter factor alone.
import numpy as np
from integ2 import marginals, th0_nodes, ths_nodes
from lib import interp_matrix
from nu_funcs import f_of, fsig, an, E_G, G3, a0, h, H
kw2 = 236193.3192
print("(i) star bounds at fixed lambda (N=96, top): E_nu f >= X_low/(X_low+Y_up)")
for lam in (1.0, 10.0, 100.0, 1e3, 1e4):
    t0, w0, mG, mlo, mup, mups = marginals(96, "top", lam, lam, [(np.pi-H)/2, (np.pi-h)/2], 8, 6)
    fv = f_of(t0); X = (w0*mlo*fv).sum(); Y = (w0*mup*(1 - fv)).sum()
    print("   lam=%8.1f  X=%.5e  Y=%.5e  lower bound %.4f" % (lam, X, Y, X/(X + Y)))
# (ii) lambda -> 0: density prod_mu a_mu B
d = np.load("H_N96.npz"); xn, HP = d["xn"], d["HP"]; N = 96
t0, w0 = th0_nodes([(np.pi-H)/2, (np.pi-h)/2]); ts, ws = ths_nodes()
Ms = interp_matrix(xn, ts); M0 = interp_matrix(xn, t0)
as_ = N**2*np.sin(ts/N)**2; W3 = np.einsum('i,j,k->ijk', ws*as_, ws*as_, ws*as_)
m0 = np.array([N**2*np.sin(th/N)**2*(W3*np.exp(-2*np.einsum('ia,jb,kc,abc->ijk', Ms, Ms, Ms, np.tensordot(M0[i], HP, axes=(0, 0)), optimize=True))).sum()
               for i, th in enumerate(t0)])
fv = f_of(t0)
print("(ii) lambda->0 (n_mu uniform, density prod a_mu B): E f = %.6f ;  pure Haar^4 (B=1): E f = %.6f"
      % ((w0*m0*fv).sum()/(w0*m0).sum(), (w0*fv*N**2*np.sin(t0/N)**2).sum()/(w0*N**2*np.sin(t0/N)**2).sum()))
# (iii) rigorous smeared bounds
for N in (96, 2592):
    dd = np.load("marg_N%d.npz" % N); key = "top_%.6e" % kw2
    t0, w0, mlo, mup = dd[key + "_t0"], dd[key + "_w0"], dd[key + "_mlo"], dd[key + "_mup"]
    out = []
    for s in (0.0, 0.01, 0.03, 0.1, 0.2, 0.3, 0.5, 0.8, 1.2, 2.0, 4.0):
        g = fsig(t0, s); X = (w0*mlo*g).sum(); Y = (w0*mup*(1 - g)).sum(); out.append(X/(X + Y))
    print("(iii) N=%d rigorous lower bounds for E_{nu_sigma} f, sigma=0,.01,.03,.1,.2,.3,.5,.8,1.2,2,4:" % N, " ".join("%.4f" % v for v in out))
# (iv) Z~(lambda) = (pi^2/32) log lambda + z_N ; Y_G = Z~ (1 - E f)
for N in (96, 2592):
    dd = np.load("marg_N%d.npz" % N); key = "top_%.6e" % kw2
    Ef, Z = E_G(dd, key, kw2, f_of)
    print("(iv) N=%d  Z~=%.6f  z_N = Z~-(pi^2/32)log(2kappa_w) = %.6f   Y_G = Z~(1-E f) = %.6f" % (N, Z, Z - np.pi**2/32*np.log(kw2), Z*(1 - Ef)))
# (v) unsmeared nu: one-loop perimeter factor alone gives Delta_n = 2|c_n|(1-exp(-2 n^2 s_N^2))
dd = np.load("marg_N2592.npz"); key = "top_%.6e" % kw2
cn = np.array([E_G(dd, key, kw2, lambda t, n=n: np.cos(2*n*t))[0] for n in range(1, 48)])
p = 0.842114; K0 = 47
for Nn in (2592, 1e4, 3e4, 1e5, 3e5, 1e6):
    s2 = Nn*0.252731/kw2
    lhs = 0.5*sum(abs(an(n))*2*abs(cn[n-1])*(1 - np.exp(-2*n*n*s2)) for n in range(1, K0 + 1))
    print("(v) N=%.0e  sigma_N^2=%.4e  (1/2) sum_{n<=47} |a_n| 2|c_n|(1-e^{-2n^2 s^2}) = %.4f   vs p/8 = %.4f" % (Nn, s2, lhs, p/8))
