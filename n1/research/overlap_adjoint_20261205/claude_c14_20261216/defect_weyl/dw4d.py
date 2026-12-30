# 4D U(1) charge-1 toy for defect_weyl.md (sharpness of the second-order threshold; identity and operator inequality in d=4)
# H = g5 (D_W - 1), D_W - 1 = 3 - sum_mu [P^-_mu T_mu + P^+_mu T_mu^*], D = (1 + g5 sgnH)/2, sgn0 := +1; seam sign in direction 3.
# usage: dw4d.py L m12 m34 amp seed   (constant flux m12 quanta in plane 01, m34 in plane 23; + iid link angles uniform(-amp,amp))
import sys, numpy as np, itertools, functools
print = functools.partial(print, flush=True)
L, m12, m34 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); amp = float(sys.argv[4]); seed = int(sys.argv[5])
rng = np.random.default_rng(seed); d = 4; V = L ** 4; n = 4
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]], complex); s3 = np.diag([1., -1.]).astype(complex); I2 = np.eye(2)
g = [np.kron(s1, s) for s in (s1, s2, s3)] + [np.kron(s2, I2)]; g5 = np.kron(s3, I2)
Xc = np.array(np.meshgrid(*[np.arange(L)] * 4, indexing='ij'))
A = np.zeros((4,) + (L,) * 4)
for (a, b), m in (((0, 1), m12), ((2, 3), m34)):
    bb = 2 * np.pi * m / L ** 2
    A[a] += -bb * Xc[b]; A[b] += np.where(Xc[b] == L - 1, bb * L * Xc[a], 0.0)
A += rng.uniform(-amp, amp, A.shape)
U = np.exp(1j * A)
idx = np.ravel_multi_index(tuple(Xc.reshape(4, -1)), (L,) * 4)
def T(mu):
    M = np.zeros((V, V), complex); Y = Xc.copy(); Y[mu] = (Y[mu] + 1) % L
    j = np.ravel_multi_index(tuple(Y.reshape(4, -1)), (L,) * 4); ph = U[mu].ravel().copy()
    if mu == 3: ph = ph * np.where(Xc[3].ravel() == L - 1, -1.0, 1.0)
    M[idx, j] = ph; return M
Ts = [T(mu) for mu in range(4)]
H0 = 3 * np.eye(V * n, dtype=complex); Lap = np.zeros((V * n, V * n), complex); I4 = np.eye(4)
for mu in range(4):
    H0 -= np.kron(Ts[mu], (I4 - g[mu]) / 2) + np.kron(Ts[mu].conj().T, (I4 + g[mu]) / 2)
    Lap += np.kron(np.eye(V) - (Ts[mu] + Ts[mu].conj().T) / 2, I4)
del Ts
Ch = np.kron(np.eye(V), g5); H = Ch @ H0; H = (H + H.conj().T) / 2; del H0
e, v = np.linalg.eigh(H); sg = np.where(e >= 0, 1.0, -1.0)
D = 0.5 * (np.eye(V * n) + Ch @ ((v * sg) @ v.conj().T)); S = (v * np.abs(e)) @ v.conj().T
idres = np.abs(Lap - (2 * D @ S @ D.conj().T + np.eye(V * n) - (S + Ch @ S @ Ch) / 2)).max()
w = np.zeros((L,) * 4); om_max = 0
for a, b in itertools.combinations(range(4), 2):
    P = U[a] * np.roll(U[b], -1, a) * np.conj(np.roll(U[a], -1, b)) * np.conj(U[b]); om = np.abs(1 - P); om_max = max(om_max, om.max())
    w += om + np.roll(om, 1, a) + np.roll(om, 1, b) + np.roll(np.roll(om, 1, a), 1, b)
wv = np.repeat(w.ravel(), n)
hjl = np.linalg.eigvalsh(S @ S - np.eye(V * n) + 3 * np.diag(wv)).min()
DD = D.conj().T @ D; ed = np.clip(np.linalg.eigvalsh((DD + DD.conj().T) / 2), 0, None)
kap = 3 * w.max() + 1e-9  # no defects at this threshold
R = 14 * DD + 3 * w.max() * np.eye(V * n) - Lap  # operator form with Y empty: L <= 14 D*D + 3 max w  (G <= 3 max w)
opm = np.linalg.eigvalsh((R + R.conj().T) / 2).min()
ind = int(round(np.trace(Ch @ (np.eye(V * n) - D)).real))
eL = np.linalg.eigvalsh(Lap)
print('L=%d m12=%d m34=%d amp=%g seed=%d: |S|=%.4f (<=7)  max plaquette chord=%.4f  w in [%.4f, %.4f]  index=%d (m12*m34=%d)  dim ker D=%d' % (
    L, m12, m34, amp, seed, np.abs(e).max(), om_max, w.min(), w.max(), ind, m12 * m34, int((ed < 1e-10).sum())))
print('identity residual %.2e; lambda_min(S^2-1+3W)=%.4f; lambda_min(14D*D + 3 max w - L)=%.4f' % (idres, hjl, opm))
for s in [0.0, 0.05, 0.1, 0.2, 0.3]:
    ks = int((ed <= s * s + 1e-10).sum()); nl = int((eL <= 14 * s * s + 3 * w.max() + 1e-12).sum())
    print('  s=%.2f k_s=%d  N_L(14 s^2 + 3 max w)=%d  [bound with Y empty]' % (s, ks, nl))
