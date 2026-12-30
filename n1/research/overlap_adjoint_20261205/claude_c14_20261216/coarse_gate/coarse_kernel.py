# Coarse-kernel example (Claude Opus 5.5): 2D U(1) field of id_check.py u1_2d, amp=0.1 (same rng stream).
import numpy as np
import warnings
warnings.filterwarnings("ignore", message=".*encountered in matmul")
from lib import Lat, u1_field
rng = np.random.default_rng(11)
lat = Lat((18, 18), 1)
U = u1_field(lat, rng, 0.1, 3.0)
def plaq_angles(L, Uf):
    out = []
    for s in range(L.V):
        x = L.coords[s]
        a = L.idx(x + [1, 0]); b = L.idx(x + [0, 1])
        out.append(np.angle(Uf[0][s, 0, 0]*Uf[1][a, 0, 0]*np.conj(Uf[0][b, 0, 0])*np.conj(Uf[1][s, 0, 0])))
    return np.array(out)
def index(L, Uf):
    D, gap = L.overlap(Uf); w, v = np.linalg.eig(D); k = np.abs(w) < 1e-8
    ch = np.real(np.einsum('ik,ij,jk->k', v[:, k].conj(), L.G5(), v[:, k])) if k.any() else np.zeros(0)
    return int(k.sum()), int(np.round(ch.sum())), gap
pf = plaq_angles(lat, U)
print('fine: sum plaquette angles/2pi = %.6f  max|angle| = %.4f  (dimker, index, gap|H|) = %s' % (pf.sum()/(2*np.pi), np.abs(pf).max(), index(lat, U)))
cur, Uc = lat, U
for l in (3, 3):
    Q, Uc, cur = cur.blockQ(Uc, l)
    pc = plaq_angles(cur, Uc)
    print('blocked x%d: sum angles/2pi = %.6f  max|angle| = %.4f  angles/pi = %s  (dimker, index, gap|Hbar|) = %s' %
          (cur.L[0] and lat.L[0]//cur.L[0], pc.sum()/(2*np.pi), np.abs(pc).max(),
           np.round(pc/np.pi, 3) if cur.V <= 4 else '-', index(cur, Uc)))
