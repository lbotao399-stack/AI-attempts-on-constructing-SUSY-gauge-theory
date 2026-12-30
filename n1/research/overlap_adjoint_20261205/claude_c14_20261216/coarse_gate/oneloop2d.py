# Task 3 supplement (Claude Opus 5.5): 2D U(1) charge-1, exact dense overlap, Landau Gaussian field
# phi = (2/sqrt(lam)) a, cov(a) = P_T/|kappa|^2, k != 0; root (= Landau) frame; differences to the free
# point scaled by sqrt(lam) (lam = 1e6: first order dominates).  Usage: python3 oneloop2d.py M c nsamp seed
import sys, time
import numpy as np
import warnings
warnings.filterwarnings("ignore", message=".*encountered in matmul")
from lib import Lat, opn, smin

t0 = time.time()
M, c, nsamp, seed = map(int, sys.argv[1:5]); N = M*c; lam = 1e6
x = 2.0/(c + 1); s = x*c
rng = np.random.default_rng(seed)
lat = Lat((N, N), 1)
Imh = lambda Z: (Z - Z.conj().T)/2j
k = 2*np.pi*np.arange(N)/N
KK = np.meshgrid(k, k, indexing='ij')
kap = np.stack([np.exp(1j*q) - 1 for q in KK]); k2 = (np.abs(kap)**2).sum(0); k2[0, 0] = 1.0


def landau():
    xi = rng.standard_normal((2, N, N)); xh = np.fft.fftn(xi, axes=(1, 2))
    proj = xh - kap*(np.einsum('m...,m...->...', kap.conj(), xh)/k2)[None]
    ah = proj/np.sqrt(k2)[None]; ah[:, 0, 0] = 0
    return np.real(np.fft.ifftn(ah, axes=(1, 2)))


def ops(phi):
    U = [np.exp(1j*phi[mu].ravel()).reshape(-1, 1, 1) for mu in range(2)]
    D, _ = lat.overlap(U); Q, Ub, C = lat.blockQ(U, c); Db, gb = C.overlap(Ub)
    Y = Q @ Imh(np.linalg.inv(D)) @ Q.conj().T; K = Imh(np.linalg.inv(Db))
    I = np.eye(Y.shape[0])
    return Y, K, np.linalg.inv(I + 1j*x*Y), np.linalg.inv(I + 1j*s*K), gb


Y0, K0, A0, Ab0, _ = ops(np.zeros((2, N, N)))
R0 = Y0/c - K0
print('M=%d c=%d N=%d free: x||Y0||=%.5f s||Kbo0||=%.5f ||R0||=%.5f smin(A0)=%.5f smin(Abar0)=%.5f' %
      (M, c, N, x*opn(Y0), s*opn(K0), opn(R0), smin(A0), smin(Ab0)))
rows = []
sq = np.sqrt(lam)
for smp in range(nsamp):
    phi = 2.0*landau()/sq
    Y, K, A, Ab, gb = ops(phi)
    R = Y/c - K
    row = dict(xdY=sq*x*opn(Y - Y0), sdK=sq*s*opn(K - K0), sdR=sq*s*opn(R - R0), dA=sq*opn(A - A0),
               dAmAb=sq*opn((A - Ab) - (A0 - Ab0)), rms_phi=sq*np.sqrt(np.mean(phi**2)))
    rows.append(row)
    print('sample %d: ' % smp + ' '.join('%s=%.4f' % (kk, v) for kk, v in row.items()) + ' gap|Hbar|=%.3f' % gb)
print('mean: ' + ' '.join('%s=%.4f' % (kk, np.mean([r[kk] for r in rows])) for kk in rows[0]))
print('[time %.1f s]' % (time.time() - t0))
