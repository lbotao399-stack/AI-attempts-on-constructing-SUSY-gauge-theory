# Charged-gluino factor of the top law at a flat abelian connection, exact lattice sums, N = 32c, c = 3.
#  log Pf(C L_c)|_charged = LA + LT ,
#  LA(th) = sum_{fine antiperiodic p} 2 log A(p + 2th/N),  A = (R+w)/(2R)       (massless overlap, Wilson kernel mass -1)
#  LT(th) = sum_{coarse K} 2 log(1 + x^2 |u(K + 2th/N)|^2),  u = sum_aliases |B|^2 s/(R+w),  x = 2/(c+1)
#  (clause3_normalization.md section 2-3 conventions: D^{-1} = 1 - i gamma.s/(R+w), p_c/p_0 = prod_{q,K}(1+x^2|u|^2))
import numpy as np, time, sys
from lib import H_tensor

c = 3; N = 32*c; nc = 32; x = 2.0/(c + 1)

def dir_arr(Kv, shift):
    kap = Kv[:, None] + 2*np.pi*np.arange(c)[None, :]/c + shift          # (nc, c)
    sh = np.sin(kap/2)
    with np.errstate(divide='ignore', invalid='ignore'):
        B2 = np.where(np.abs(sh) < 1e-300, 1.0, (np.sin(c*kap/2)/(c*sh))**2)
    return np.sin(kap), 1 - np.cos(kap), B2

def charged(th):
    K0 = (2*np.arange(nc) + 1)*np.pi/N
    Ks = 2*np.pi*np.arange(nc)/N
    d = [dir_arr(K0, 2*th[0]/N)] + [dir_arr(Ks, 2*th[j]/N) for j in (1, 2, 3)]
    s1, b1, f1 = [a[:, :, None, None, None, None] for a in d[1]]
    s2, b2, f2 = [a[None, None, :, :, None, None] for a in d[2]]
    s3, b3, f3 = [a[None, None, None, None, :, :] for a in d[3]]
    ssp = s1**2 + s2**2 + s3**2; bsp = b1 + b2 + b3; fsp = f1*f2*f3
    s0, b0, f0 = d[0]
    LA = 0.0; LT = 0.0
    for i in range(nc):
        u = np.zeros((4, nc, nc, nc))
        for m0 in range(c):
            w = bsp + b0[i, m0] - 1.0
            s2t = ssp + s0[i, m0]**2
            R = np.sqrt(w*w + s2t)
            Rpw = np.where(w > 0, R + w, s2t/(R - w))          # R + w, stable
            LA += 2*np.log(Rpw/(2*R)).sum()
            g = 1.0/Rpw
            wt = fsp*f0[i, m0]*g
            u[0] += (wt*s0[i, m0]).sum(axis=(1, 3, 5))
            u[1] += (wt*s1).sum(axis=(1, 3, 5))
            u[2] += (wt*s2).sum(axis=(1, 3, 5))
            u[3] += (wt*s3).sum(axis=(1, 3, 5))
        LT += 2*np.log1p(x*x*(u**2).sum(0)).sum()
    return LA, LT

ths = [(0, 0, 0, 0), (np.pi/4, 0, 0, 0), (np.pi/2 - 0.01, 0, 0, 0), (np.pi/2 - 0.1, 0, 0, 0),
       (0, np.pi/2, 0, 0), (np.pi/3, 0.2, 0.7, 1.3), (np.pi/2 - 0.01, np.pi/2, np.pi/2, np.pi/2)]
# scalar antiperiodic comparison: 2[log lam_{k*}(th') + H_A(th)]
xn = np.array(sorted(set([0.0, np.pi/4, np.pi/2 - 0.01, np.pi/2 - 0.1, np.pi/2, np.pi/3, 0.2, 0.7, 1.3])))
HA = H_tensor(xn, N, -1, np.pi/2)
def scal(th):
    idx = tuple(int(np.argmin(np.abs(xn - v))) for v in th)
    lam = 4*np.sin((th[0] - np.pi/2)/N)**2 + sum(4*np.sin(th[j]/N)**2 for j in (1, 2, 3))
    return 2*(np.log(lam) + HA[idx])
ref = None
print("c=%d N=%d x=%.4f" % (c, N, x))
for th in ths:
    t0 = time.time()
    LA, LT = charged(np.array(th, float))
    sc = scal(th)
    if ref is None:
        ref = (LA, LT, sc)
    dA, dT, dS = LA - ref[0], LT - ref[1], sc - ref[2]
    print("th=(%.4f,%.4f,%.4f,%.4f)  LA-LA0=%+.9f  LT-LT0=%+.9f  (LA+LT)-(.)0=%+.3e  scalar 2[log lam*+H_A]-(.)0=%+.9f  LA-scalar=%+.3e  (%.0fs)"
          % (tuple(th) + (dA, dT, dA + dT, dS, dA - dS, time.time() - t0)))
    sys.stdout.flush()
