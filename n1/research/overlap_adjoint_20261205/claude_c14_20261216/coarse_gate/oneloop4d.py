# Task 3 (Claude Opus 5.5): first-order (one-loop Gaussian) size of the coarse-overlap remainder
#   R = Y/c - Im D(Ubar)^{-1},  Y = Q Im(D^{-1}) Q*,  in the U(1) Cartan model, 4D, N = M c.
# Field: Landau Gaussian a_mu, cov P_T/|kappa|^2 (lambda = 1 units), k != 0; adjoint charge-1 phase phi = 2 a.
# Tree gauge (direction-ordered tree, alpha = 0 at roots): Q = Q_0 plain average, Ubar = last axis link.
# First order of D via exact Daleckii-Krein kernel 1/(S_p+S_q), separated by eigendecomposition of the
# Cauchy matrix on the distinct values of S (rank cut 1e-15).  All reported norms are sqrt(lambda) x first order.
# Usage: python3 oneloop4d.py M c nsamp seed [dump]
import sys, time
import numpy as np
import warnings
warnings.filterwarnings("ignore", message=".*encountered in matmul")  # spurious Accelerate FP flags
from lib import gammas

t0 = time.time()
M, c, nsamp, seed = map(int, sys.argv[1:5]); dump = len(sys.argv) > 5
N = M*c; V = N**4; d = 4
g, g5 = gammas(4); I4 = np.eye(4)
AX = (0, 1, 2, 3)
x = 2.0/(c + 1); s = x*c
rng = np.random.default_rng(seed)

# ---------- fine free symbols on twisted grid ----------
nn = np.arange(N)
pk = [2*np.pi*nn/N + (np.pi/N if mu == 0 else 0.0) for mu in range(4)]
P = np.meshgrid(*pk, indexing='ij')
sinp = np.stack([np.sin(q) for q in P]); a = sum(1 - np.cos(q) for q in P) - 1.0
b = (sinp**2).sum(0); S = np.sqrt(a*a + b)
Spa = np.where(a > 0, S + a, b/(S - a))
gs = np.einsum('mij,m...->...ij', np.array(g), sinp)                  # gamma.sin p
Hhat = np.einsum('ij,...jk->...ik', g5, a[..., None, None]*I4 + 1j*gs)/S[..., None, None]
D0inv = I4 - 1j*gs/Spa[..., None, None]
K0 = -gs/Spa[..., None, None]                                         # Im D0^{-1}
zf = np.ones((N,)*4, complex)
for mu in range(4):
    ph = sum(np.exp(-1j*P[mu]*k) for k in range(c))/c
    zf = zf*ph
# |zf|^2 = prod sin^2(c p/2)/(c^2 sin^2(p/2)); zf = c^{-4} sum_a e^{-ipa}

# coarse index of each fine momentum: n = K + m M  -> K = n mod M
Kidx = np.ravel_multi_index(np.meshgrid(*[nn % M]*4, indexing='ij'), (M,)*4)
nC = M**4; ncol = 4*nC

# ---------- coarse free symbols ----------
nm = np.arange(M)
Pc = np.meshgrid(*[2*np.pi*nm/M + (np.pi/M if mu == 0 else 0.0) for mu in range(4)], indexing='ij')
sinP = np.stack([np.sin(q) for q in Pc]).reshape(4, -1); aC = (sum(1 - np.cos(q) for q in Pc) - 1.0).ravel()
bC = (sinP**2).sum(0); SC = np.sqrt(aC**2 + bC); SpaC = np.where(aC > 0, SC + aC, bC/(SC - aC))
gsC = np.einsum('mij,mk->kij', np.array(g), sinP)
Kbo0_blocks = -gsC/SpaC[:, None, None]
Y0_blocks = np.zeros((nC, 4, 4), complex)
np.add.at(Y0_blocks, Kidx.ravel(), (np.abs(zf)**2)[..., None, None].reshape(-1, 1, 1)*K0.reshape(-1, 4, 4))


def blockdiag(blocks):
    out = np.zeros((ncol, ncol), complex)
    for k in range(nC):
        out[4*k:4*k+4, 4*k:4*k+4] = blocks[k]
    return out


Y0 = blockdiag(Y0_blocks); Kbo0 = blockdiag(Kbo0_blocks); Ic = np.eye(ncol)
R0 = Y0/c - Kbo0
A0 = np.linalg.inv(Ic + 1j*x*Y0); Ab0 = np.linalg.inv(Ic + 1j*s*Kbo0)
nrm = lambda A: np.linalg.norm(A, 2)
smin = lambda A: np.linalg.svd(A, compute_uv=False).min()
print('M=%d c=%d N=%d x=%.6f s=%.6f' % (M, c, N, x, s))
print('free: x||Y0||=%.6f s||Kbo0||=%.6f ||R0||=%.6f smin(A0)=%.6f smin(Abar0)=%.6f ||A0-Abar0||=%.6f' %
      (x*nrm(Y0), s*nrm(Kbo0), nrm(R0), smin(A0), smin(Ab0), nrm(A0 - Ab0)))

# ---------- separable kernel 1/(S_p+S_q) ----------
Su, inv_u = np.unique(np.round(S.ravel(), 12), return_inverse=True)
Cm = 1.0/(Su[:, None] + Su[None, :])
lam, phi = np.linalg.eigh(Cm)
keep = lam > 1e-15*lam.max(); lam, phi = lam[keep], phi[:, keep]
err = np.abs((phi*lam) @ phi.T - Cm).max()
Phi = [phi[inv_u, r].reshape((N,)*4) for r in range(len(lam))]
print('kernel: %d distinct S in [%.4f,%.4f], rank %d, max err %.1e' % (len(Su), Su.min(), Su.max(), len(lam), err))

# ---------- momentum-sparse columns -> position ----------
tw = np.exp(1j*np.pi*np.arange(N)/N)[:, None, None, None]


def to_pos(Gp):
    """Gp: (N,N,N,N,4,4) per-momentum matrix; column (K,s) = Gp[...,:,s] restricted to aliases of K.
       returns array (ncol, N,N,N,N,4) of position-space vectors."""
    out = np.zeros((ncol, N, N, N, N, 4), complex)
    for K in range(nC):
        mask = (Kidx == K)
        for sp in range(4):
            v = np.where(mask[..., None], Gp[..., :, sp], 0)
            out[4*K + sp] = tw[..., None]*np.sqrt(V)*np.fft.ifftn(v, axes=AX)
    return out


Pm = [0.5*(I4 - g[mu]) for mu in range(4)]; Pp = [0.5*(I4 + g[mu]) for mu in range(4)]


def g5dX(phi, R):
    """gamma5 dX R, R: (n,N,N,N,N,4)"""
    out = np.zeros_like(R)
    for mu in range(4):
        sg = np.ones(N); sg[N-1] = -1.0 if mu == 0 else 1.0
        sgs = sg.reshape([N if k == mu else 1 for k in range(4)])
        Rf = np.roll(R, -1, axis=1+mu)*sgs[None, ..., None]                      # sigma(x) R(x+mu)
        out += np.einsum('ij,n...j->n...i', -0.5j*(I4 - g[mu]), phi[mu][None, ..., None]*Rf)
        ph_b = np.roll(phi[mu]*sgs, 1, axis=mu)                                  # phi(x-mu) sigma(x-mu)
        Rb = np.roll(R, 1, axis=1+mu)
        out += np.einsum('ij,n...j->n...i', 0.5j*(I4 + g[mu]), ph_b[None, ..., None]*Rb)
    return np.einsum('ij,n...j->n...i', g5, out)


def first_order_W(phi):
    """W = Q0 D0^{-1} dD D0^{-1} Q0* in coarse momentum basis (ncol x ncol)."""
    W = np.zeros((ncol, ncol), complex)
    Rbase = D0inv*zf[..., None, None]
    Lbase = np.einsum('ij,...kj->...ik', g5, D0inv.conj())*zf[..., None, None]   # gamma5 D0^{-dagger} z
    for r in range(len(lam)):
        Rr = Rbase*Phi[r][..., None, None]; Lr = Lbase*Phi[r][..., None, None]
        HR = np.einsum('...ij,...jk->...ik', Hhat, Rr); HL = np.einsum('...ij,...jk->...ik', Hhat, Lr)
        for (Lm, Rm, sg) in ((Lr, Rr, 1.0), (HL, HR, -1.0)):
            Rx = to_pos(Rm); Lx = to_pos(Lm)
            T = g5dX(phi, Rx)
            W += 0.5*lam[r]*sg*(Lx.reshape(ncol, -1).conj() @ T.reshape(ncol, -1).T)
    return W


# ---------- field ----------
kk = [2*np.pi*nn/N]*4
KK = np.meshgrid(*kk, indexing='ij')
kap = np.stack([np.exp(1j*q) - 1 for q in KK]); k2 = (np.abs(kap)**2).sum(0); k2[0, 0, 0, 0] = 1.0


def landau(rng):
    xi = rng.standard_normal((4,) + (N,)*4)
    xh = np.fft.fftn(xi, axes=(1, 2, 3, 4))
    proj = xh - kap*(np.einsum('m...,m...->...', kap.conj(), xh)/k2)[None]
    ah = proj/np.sqrt(k2)[None]; ah[:, 0, 0, 0, 0] = 0
    return np.real(np.fft.ifftn(ah, axes=(1, 2, 3, 4)))


def tree_gauge(phi):
    alpha = np.zeros((N,)*4)
    offs = np.array(np.unravel_index(np.arange(c**4), (c,)*4)).T
    roots = np.array(np.unravel_index(np.arange(nC), (M,)*4)).T*c
    for r in roots:
        for o in offs:
            cur = r.copy(); acc = 0.0
            for mu in range(4):
                for _ in range(o[mu]):
                    acc += phi[mu][tuple(cur % N)]; cur[mu] += 1
            alpha[tuple((r + o) % N)] = acc
    phit = np.stack([phi[mu] + alpha - np.roll(alpha, -1, axis=mu) for mu in range(4)])
    return phit, alpha


# ---------- coarse dense first order ----------
def coarse_ops():
    Vc = nC; dimc = 4*Vc
    crd = np.array(np.unravel_index(np.arange(Vc), (M,)*4)).T
    def hopmat(link):  # dense X with link phases (first order handled by caller)
        X = np.zeros((dimc, dimc), complex)
        for sidx in range(Vc):
            X[4*sidx:4*sidx+4, 4*sidx:4*sidx+4] += 3*I4
            for mu in range(4):
                y = crd[sidx].copy(); y[mu] += 1; sg = -1.0 if (mu == 0 and y[0] == M) else 1.0
                t = np.ravel_multi_index(tuple(y % M), (M,)*4)
                X[4*sidx:4*sidx+4, 4*t:4*t+4] += -sg*Pm[mu]*link[mu][sidx]
                X[4*t:4*t+4, 4*sidx:4*sidx+4] += -sg*Pp[mu]*np.conj(link[mu][sidx])
        return X
    G5c = np.kron(np.eye(Vc), g5)
    X0 = hopmat([np.ones(Vc)]*4)
    H0 = G5c @ X0; H0 = 0.5*(H0 + H0.conj().T)
    w, U = np.linalg.eigh(H0)
    sg = np.sign(w)
    Fk = np.where(sg[:, None] != sg[None, :], 2.0/(np.abs(w)[:, None] + np.abs(w)[None, :]), 0.0)
    D0c = 0.5*(np.eye(dimc) + G5c @ (U*sg) @ U.conj().T)
    D0ci = np.linalg.inv(D0c)
    # Fourier: F[(K,s),(X,s)] = e^{-iPX}/M^2
    Pv = np.stack([q.ravel() for q in Pc], 1)
    F = np.kron(np.exp(-1j*Pv @ crd.T)/M**2, I4)
    def dX(phib):  # first-order: link -> i phib
        X = np.zeros((dimc, dimc), complex)
        for sidx in range(Vc):
            for mu in range(4):
                y = crd[sidx].copy(); y[mu] += 1; sgn = -1.0 if (mu == 0 and y[0] == M) else 1.0
                t = np.ravel_multi_index(tuple(y % M), (M,)*4)
                X[4*sidx:4*sidx+4, 4*t:4*t+4] += -sgn*Pm[mu]*(1j*phib[mu][sidx])
                X[4*t:4*t+4, 4*sidx:4*sidx+4] += -sgn*Pp[mu]*(-1j*phib[mu][sidx])
        return X
    def dKbo(phib):
        dH = G5c @ dX(phib)
        dsg = U @ (Fk*(U.conj().T @ dH @ U)) @ U.conj().T
        dD = 0.5*G5c @ dsg
        Z = -D0ci @ dD @ D0ci
        return F @ ((Z - Z.conj().T)/2j) @ F.conj().T
    return dKbo, F, D0c


dKbo_fn, Fc, D0c = coarse_ops()
Kchk = Fc @ ((np.linalg.inv(D0c) - np.linalg.inv(D0c).conj().T)/2j) @ Fc.conj().T
print('check coarse free Kbo (dense vs symbol): %.1e' % nrm(Kchk - Kbo0))
Imh = lambda Z: (Z - Z.conj().T)/2j
crdc = np.array(np.unravel_index(np.arange(nC), (M,)*4)).T

rows = []
for smp in range(nsamp):
    phi = 2.0*landau(rng)
    phit, alpha = tree_gauge(phi)
    phib = [phit[mu][tuple((c*crdc + (c - 1)*np.eye(4, dtype=int)[mu]).T)] for mu in range(4)]
    W = first_order_W(phit)
    dY = -Imh(W)
    dK = dKbo_fn(phib)
    dR = dY/c - dK
    dA = -1j*x*A0 @ dY @ A0
    dAb = -1j*s*Ab0 @ dK @ Ab0
    # mean frame: beta = - block mean of alpha at roots
    amean = np.array([alpha[tuple((c*crdc[k][:, None] + np.array(np.unravel_index(np.arange(c**4), (c,)*4))) % N)].mean()
                      for k in range(nC)])
    Bm = Fc @ np.kron(np.diag(-amean), I4) @ Fc.conj().T
    dA_m = dA + 1j*(Bm @ A0 - A0 @ Bm); dAb_m = dAb + 1j*(Bm @ Ab0 - Ab0 @ Bm)
    dR_m = dR + 1j*(Bm @ R0 - R0 @ Bm)
    row = dict(xdY=x*nrm(dY), sdK=s*nrm(dK), sdR=s*nrm(dR), sdR_mean=s*nrm(dR_m), dA=nrm(dA), dA_mean=nrm(dA_m),
               dAb=nrm(dAb), dAmAb=nrm(dA - dAb), dAmAb_mean=nrm(dA_m - dAb_m),
               herm=nrm(dR - dR.conj().T), rms_phit=np.sqrt(np.mean(phit**2)), rms_phib=np.sqrt(np.mean(np.array(phib)**2)))
    rows.append(row)
    print('sample %d: ' % smp + ' '.join('%s=%.4f' % (k, v) for k, v in row.items() if k != 'herm') + ' herm=%.1e' % row['herm'])
    if dump and smp == 0:
        np.savez('dump_M%d_c%d.npz' % (M, c), phit=phit, dY=dY, dK=dK, Fc=Fc)
keys = [k for k in rows[0] if k != 'herm']
print('mean: ' + ' '.join('%s=%.4f' % (k, np.mean([r[k] for r in rows])) for k in keys))
print('[time %.1f s]' % (time.time() - t0))
