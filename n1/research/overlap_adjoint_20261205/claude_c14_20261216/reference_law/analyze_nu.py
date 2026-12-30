# Expectations under nu_{lambda,N} from the saved marginals (run_nu.py) and the exact corner (corner.py).
import numpy as np
from nu_funcs import f_of, an, G3, fsig, E_G, a0, h, H, zc, hist
kw2 = 236193.3192; LMIN = 57597.0
print("benchmark h=pi/3, H=pi/2 ; g_h = h/(h+96 pi) = %.6f ; a0/2 = 1-(H+h)/(2pi) = %.6f" % (h/(h + 96*np.pi), a0/2))
rows = {}
for N in (96, 288, 864, 2592):
    d = np.load("marg_N%d.npz" % N)
    for variant in ("top", "massless"):
        key = "%s_%.6e" % (variant, kw2); lam = kw2
        Ef, Z = E_G(d, key, lam, f_of)
        EH, _ = E_G(d, key, lam, lambda t: (np.abs(np.pi - 2*np.mod(t, np.pi)) >= H).astype(float))
        Ec, _ = E_G(d, key, lam, lambda t: (t <= 8*lam**-0.25).astype(float))
        Eres, _ = E_G(d, key, lam, lambda t: (np.abs(np.pi - 2*np.mod(t, np.pi)) < h).astype(float))
        t0, w0, mlo, mup, mups = d[key + "_t0"], d[key + "_w0"], d[key + "_mlo"], d[key + "_mup"], d[key + "_mups"]
        fv = f_of(t0)
        X = (w0*mlo*fv).sum(); Ys = (w0*mups*(1 - fv)).sum(); Y = (w0*mup*(1 - fv)).sum()
        sN = np.sqrt(N*G3(N)/lam)
        Efs, _ = E_G(d, key, lam, lambda t: fsig(t, sN))
        sigs = [0.003, 0.01, 0.03, 0.1, 0.2, 0.3, 0.5, 0.8, 1.2, 2.0]
        Eall = [E_G(d, key, lam, lambda t, s=s: fsig(t, s))[0] for s in sigs]
        Xs = (w0*mlo*fsig(t0, sN)).sum(); Yss = (w0*mup*(1 - fsig(t0, sN))).sum()
        rows[(N, variant)] = (Ef, Efs, X/(X + Ys))
        print("N=%5d %-8s Z~=%.6f  E_nu f=%.6f  nu(E_H)=%.6f  nu(Delta<h)=%.6f  nu(|X|<8 lam^-1/4)=%.4f | rig: X=%.4f Y*=%.4f p_rig(unif lam>=%d)=%.4f  p_rig(lam)=%.4f"
              % (N, variant, Z, Ef, EH, Eres, Ec, X, Ys, LMIN, X/(X + Ys), X/(X + Y)))
        print("        smearing sigma_N=sqrt(N G3/lam)=%.5f: E_nu_sig f=%.6f  rig(lam)=%.4f ;  E f_sig for sig in %s:" % (sN, Efs, Xs/(Xs + Yss), sigs))
        print("        " + " ".join("%.4f" % e for e in Eall) + "   min=%.6f  (sig->inf limit a0/2=%.6f)" % (min(Eall), a0/2))
# lambda dependence (top, N=96)
d = np.load("marg_N96.npz")
print("lambda dependence, top, N=96:")
for lam in (LMIN, kw2, 1e7, 1e10):
    key = "top_%.6e" % lam
    Ef, Z = E_G(d, key, lam, f_of)
    print("   lam=%.4e  Z~=%.6f  E_nu f=%.6f  1-E f=%.6f  (1-E f)*log(lam)=%.4f" % (lam, Z, Ef, 1 - Ef, (1 - Ef)*np.log(lam)))
# adjoint Polyakov moments (top law, N=96 and N=2592), one loop + exact corner, with and without one-loop perimeter smearing
for N in (96, 2592):
    d = np.load("marg_N%d.npz" % N); key = "top_%.6e" % kw2
    sN = np.sqrt(N*G3(N)/kw2)
    cn = np.array([E_G(d, key, kw2, lambda t, n=n: np.cos(2*n*t))[0] for n in range(1, 61)])
    print("N=%d  E_nu Tr_adj P^n = 1+2c_n (unsmeared), n=1..60 (every 5th shown) and smeared factor exp(-2 n^2 sigma_N^2):" % N)
    for n in (1, 2, 3, 5, 10, 15, 20, 30, 40, 50, 60):
        print("   n=%2d  c_n=%+.6f  1+2c_n=%.6f   smeared 1+2c_n e^{-2n^2 s^2}=%.6f" % (n, cn[n-1], 1 + 2*cn[n-1], 1 + 2*cn[n-1]*np.exp(-2*n*n*sN**2)))
    # Fourier check: E f = a0/2 + sum a_n (-1)^n c_n + tail
    Ef = E_G(d, key, kw2, f_of)[0]
    ser = a0/2 + sum(an(n)*(-1)**n*cn[n-1] for n in range(1, 61))
    print("   Fourier check: a0/2 + sum_{n<=60} a_n(-1)^n c_n = %.6f  vs E f = %.6f  (tail bound 4/(pi(H-h)60) = %.4f)" % (ser, Ef, 4/(np.pi*(H-h)*60)))
# (5a) tolerances
for label, p in (("one-loop p (min over N, top)", min(rows[(N, "top")][0] for N in (96, 288, 864, 2592))),
                 ("smeared one-loop p (min over N, top)", min(rows[(N, "top")][1] for N in (96, 288, 864, 2592))),
                 ("rigorous p_rig (min over N, top)", min(rows[(N, "top")][2] for N in (96, 288, 864, 2592))),
                 ("sigma->inf floor a0/2", a0/2)):
    K0 = int(np.ceil(64/(np.pi*(H - h)*p)))
    S = sum(abs(an(n)) for n in range(1, K0 + 1))
    print("(5a) %-38s p=%.6f  K0=ceil(64/(pi(H-h)p))=%d  sum_{n<=K0}|a_n|=%.6f  uniform tolerance Delta_n <= p/(4 sum|a_n|) = %.6f"
          % (label, p, K0, S, p/(4*S)))
