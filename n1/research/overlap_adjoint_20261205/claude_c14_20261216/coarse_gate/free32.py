# Free 4D symbols on the terminal 32^4 lattice (Claude Opus 5.5).
# Y0(P) = -gamma.B(P), B = sum_m |q(p_m)|^2 sin p_m/(S+a); Kbo0(P) = -gamma.k(P); R0(P) = -gamma.(B/c - k).
# Usage: python3 free32.py c [subset]
import sys, time
import numpy as np
t0 = time.time()
c = int(sys.argv[1]); subset = len(sys.argv) > 2
Mb = 32; x = 2.0/(c + 1); s = x*c


def kvec(p):  # p: (4, ...) -> sin p/(S+a)
    sn = np.sin(p); a = (1 - np.cos(p)).sum(0) - 1.0; b = (sn*sn).sum(0); S = np.sqrt(a*a + b)
    with np.errstate(divide='ignore', invalid='ignore'):
        Spa = np.where(a > 0, S + a, b/(S - a))
    return sn/Spa


def qsq(p):
    sh = np.sin(p/2); out = np.ones_like(p); nz = np.abs(sh) > 1e-14
    out[nz] = (np.sin(c*p[nz]/2)/(c*sh[nz]))**2
    return out


# reduced coarse momenta: P0 = (2k+1)pi/32 (k<16), spatial 2 pi n/32, 0<=n1<=n2<=n3<=16
P0 = (2*np.arange(16) + 1)*np.pi/Mb
sp = [(a, b, cc) for a in range(17) for b in range(a, 17) for cc in range(b, 17)]
if subset:
    P0 = P0[[0, 1, 2, 4, 7, 11, 15]]
    sp = [t for t in sp if all(v in (0, 1, 2, 4, 5, 6, 7, 8, 12, 16) for v in t)]
Ps = np.array([[p0, 2*np.pi*t[0]/Mb, 2*np.pi*t[1]/Mb, 2*np.pi*t[2]/Mb] for p0 in P0 for t in sp]).T   # (4, nP)
nP = Ps.shape[1]
m = 2*np.pi*np.arange(c)
B = np.zeros((4, nP)); W = np.zeros(nP)
m123 = np.array(np.meshgrid(m, m, m, indexing='ij')).reshape(3, -1)
for i in range(nP):
    P = Ps[:, i]
    for m0 in m:
        p = np.vstack([np.full(m123.shape[1], (P[0] + m0)/c), (P[1:, None] + m123)/c])
        w = qsq(p).prod(0)
        B[:, i] += (w*kvec(p)).sum(1); W[i] += w.sum()
k = kvec(Ps)
R = np.sqrt(((B/c - k)**2).sum(0))
Bn = np.sqrt((B**2).sum(0)); kn = np.sqrt((k**2).sum(0))
al = 1/(1 + x*x*Bn**2) - 1/(1 + s*s*kn**2)
be = x*B/(1 + x*x*Bn**2) - s*k/(1 + s*s*kn**2)
dAA = np.sqrt(al**2 + (be**2).sum(0))
i = np.argmax(R)
print('c=%d grid=%s nP=%d  max|sum|q|^2-1|=%.1e' % (c, 'subset' if subset else 'full-reduced', nP, np.abs(W - 1).max()))
print('||R0|| = max_P |B/c-k| = %.6f at P/(pi/32) = %s' % (R[i], np.round(Ps[:, i]/(np.pi/Mb), 3)))
print('smin(A0) = %.6f  smin(Abar0) = %.6f  x||Y0|| = %.4f  s||Kbo0|| = %.4f  max_P||A0-Abar0|| = %.6f' %
      (1/np.sqrt(1 + x*x*Bn.max()**2), 1/np.sqrt(1 + s*s*kn.max()**2), x*Bn.max(), s*kn.max(), dAA.max()))
j = np.argmin(np.abs(Ps[0] - np.pi/Mb) + np.abs(Ps[1:]).sum(0))
print('lowest mode P=(pi/32,0,0,0): |B/c|=%.6f |k|=%.6f |B/c-k|=%.6f' % (Bn[j]/c, kn[j], R[j]))
print('[time %.1f s]' % (time.time() - t0))
