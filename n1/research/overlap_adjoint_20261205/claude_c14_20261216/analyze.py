import numpy as np
from scipy.stats import chi2
V1inf = np.array([0.500000, 1.369312, 2.305193, 3.261484])
V1tor = np.array([0.499878, 1.367113, 2.292041, 3.210234])
d = np.arange(1, 5)
lam = np.array([0.5, 1, 2, 3, 4, 6, 8])
for beta in (4, 8, 16):
    s = np.load(f"mc_beta{beta}_series.npy")          # (nmeas, 4): site/plane averaged 1-W per config
    W = 1 - s.mean(axis=0)
    nb = 20; bs = s[: (len(s)//nb)*nb].reshape(nb, -1, 4).mean(axis=1)
    E = -beta * np.log(1 - bs)                         # per bin
    e = -beta * np.log(W); ee = E.std(axis=0, ddof=1) / np.sqrt(nb)
    print(f"beta={beta}: -beta log<W>  =", " ".join(f"{x:.4f}({y:.4f})" for x, y in zip(e, ee)))
    print(f"   ratio to 1.5*V1(inf) =", " ".join(f"{x:.4f}" for x in e/(1.5*V1inf)),
          "  to 1.5*V1(torus8) =", " ".join(f"{x:.4f}" for x in e/(1.5*V1tor)))
    print(f"   beta(1-W) =", " ".join(f"{x:.4f}" for x in beta*(1-W)), "  one-loop 1.5 V1 =", " ".join(f"{x:.4f}" for x in 1.5*V1inf))
    # one-parameter fits: perimeter form A*V1 vs area form B*d^2 (weighted LSQ)
    w = 1/ee**2
    for name, f in (("A*V1(d)", V1inf), ("B*d^2", d**2.0), ("B*d", d*1.0)):
        a = (w*f*e).sum()/(w*f*f).sum(); chi = (w*(e-a*f)**2).sum()
        print(f"   fit {name:8s}: coef={a:.4f}  max rel dev={np.max(np.abs(e-a*f)/e):.3f}")
    # three-param fit a d + b ln d + c on d=1..4 (exact solve least squares)
    M = np.stack([d, np.log(d), np.ones(4)], 1); co = np.linalg.lstsq(M, e, rcond=None)[0]
    print(f"   fit a d + b ln d + c: a={co[0]:.4f} b={co[1]:.4f} c={co[2]:.4f}  (one-loop: a=1.5164 b=-0.3040 c=-0.746)")
    print(f"   ratio e(4)/e(1) = {e[3]/e[0]:.3f}  (one-loop perimeter {V1inf[3]/V1inf[0]:.3f}, area 16)")
# chi^2_3 tail model for X: X = (m/3) chi2_3, m = <X>
print("chi2_3 model tails P(X>lam) using MC mean <X> (beta=16):")
for dd, m in zip(d, [0.7600, 1.0071, 1.0838, 1.0979]):
    print(f"  d={dd}", " ".join(f"{chi2.sf(3*l/m, 3):.3e}" for l in lam))
