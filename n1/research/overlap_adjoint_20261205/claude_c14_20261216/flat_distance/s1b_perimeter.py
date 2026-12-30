# Static (k_0=0) neutral fluctuation phi(x_s) of the temporal holonomy, one loop: cov(phi) = (N/lam) (1/N^3) sum_{p_s != 0} e^{ip.x}/phat^2.
# Separable evaluation: 1/phat^2 = int_0^inf e^{-t phat^2} dt.  Claude Opus 5.5.
#  G3(N)   = (1/N^3) sum_{p!=0} 1/phat^2                       (sigma_N^2 = N G3/lam, reference_law.md section 5)
#  Sblk    = (1/N^3) sum_{p!=0} |B3(p)|^2/phat^2               (block mean over c^3 spatial sites, root = base point)
#  Sdiff   = (1/N^3) sum_{p!=0} |1-B3(p)|^2/phat^2             (base point minus block mean)
import numpy as np
LAM = 236193.3
def sums(N, c):
    p = 2*np.pi*np.arange(N)/N; ph2 = 4*np.sin(p/2)**2
    num = np.exp(1j*p*c) - 1.0; den = np.exp(1j*p) - 1.0
    B = np.where(np.abs(den) > 0, num/np.where(np.abs(den) > 0, den, 1.0), c)/c   # (1/c) sum_{r<c} e^{ipr}
    vs = np.arange(-24.0, np.log(50.0*N*N), 0.05); ts = np.exp(vs); wts = 0.05*ts
    G = Sb = Sre = 0.0
    for t, w in zip(ts, wts):
        e = np.exp(-t*ph2)/N
        F1 = e.sum(); FB2 = (np.abs(B)**2*e).sum(); FB = (B*e).sum()
        G += w*(F1**3 - 1.0/N**3)
        Sb += w*(FB2**3 - 1.0/N**3)
        Sre += w*((FB**3).real - 1.0/N**3)
    return G, Sb, G - 2*Sre + Sb
print("N    c    G3(N)      N*Sblk      Sdiff      sigma_N    sd(phi_blk)  sd(phi(x_b)-blk)   [lam=%.1f]" % LAM)
for c in (3, 9, 27, 81, 243, 729, 2187):
    N = 32*c
    G, Sb, Sd = sums(N, c)
    print("%-6d %-4d %.6f  %.6f  %.6f  %.5f  %.6f  %.5f" % (N, c, G, N*Sb, Sd, np.sqrt(N*G/LAM), np.sqrt(N*Sb/LAM), np.sqrt(N*Sd/LAM)))
# brute-force check N=24, c=3
N, c = 24, 3
p = 2*np.pi*np.arange(N)/N
P = np.meshgrid(p, p, p, indexing='ij'); ph2 = sum(4*np.sin(q/2)**2 for q in P)
B3 = np.prod([np.exp(1j*np.multiply.outer(q, np.arange(c))).sum(-1)/c for q in P], axis=0)
m = ph2 > 0
bf = ((1/ph2[m]).sum()/N**3, (np.abs(B3[m])**2/ph2[m]).sum()/N**3, (np.abs(1 - B3[m])**2/ph2[m]).sum()/N**3)
print("check N=24 c=3: separable", tuple(round(v, 10) for v in sums(N, c)), " brute", tuple(round(v, 10) for v in bf))
