# 4D first-order (linear-response) terminal quadratic for a U(1) charge-1 fermion (adjoint q=+1 component),
# free antiperiodic background, Gaussian Landau-gauge link field a = 2 v^3 (cov 4 P_T/(lam p^2)).  Claude Opus 5.5.
# chi-representation: psi(x) = e^{i pi x_0/N} chi(x), chi periodic; temporal hops carry e^{+-i pi/N}.
import numpy as np
np.seterr(all="ignore")   # Accelerate matmul emits spurious FP warnings; finiteness asserted where used
s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.array([[1, 0], [0, -1]], complex)
I2 = np.eye(2); Z2 = np.zeros((2, 2))
def _ch(s): return np.block([[Z2, -1j*s], [1j*s, Z2]])
G = [np.block([[Z2, I2], [I2, Z2]]).astype(complex), _ch(s1), _ch(s2), _ch(s3)]
G5 = G[0] @ G[1] @ G[2] @ G[3]
I4 = np.eye(4)
AX = (0, 1, 2, 3)

class Lat:
    def __init__(self, M, c, nodes_h=0.6, v0=-9.0, v1=2.8):
        self.M, self.c = M, c; self.N = N = M*c
        self.x = 2.0/(c+1); self.alpha = 2.0/(c-1) if c > 1 else np.inf
        k = 2*np.pi*np.fft.fftfreq(N)
        kap = np.meshgrid(k + np.pi/N, k, k, k, indexing='ij')
        s = np.stack([np.sin(q) for q in kap]); w = sum(1 - np.cos(q) for q in kap) - 1.0
        s2 = (s*s).sum(0); R = np.sqrt(w*w + s2)
        g = np.where(w > 0, 1.0/(R + w), (R - w)/s2)
        self.R = R
        gs = sum(s[mu][..., None, None]*G[mu] for mu in range(4))
        self.Dinv = I4 - 1j*g[..., None, None]*gs          # D0^{-1}
        self.Dinvh = I4 + 1j*g[..., None, None]*gs         # D0^{-*}
        self.ImDinv = -g[..., None, None]*gs               # Im D0^{-1}
        DW = w[..., None, None]*I4 + 1j*gs
        self.Ht = np.einsum('ij,...jk->...ik', G5, DW)/R[..., None, None]   # sgn(H0)
        vs = np.arange(v0, v1 + 1e-12, nodes_h)
        t0 = np.exp(v0 - nodes_h/2)                                         # tail int_0^{t0}: midpoint node
        self.tq = np.concatenate([[t0/2], np.exp(vs)]); self.wq = np.concatenate([[t0], nodes_h*np.exp(vs)])
        self.ph = [np.exp(1j*np.pi/N), 1.0, 1.0, 1.0]
        r0 = np.arange(c)
        self.qph = np.exp(1j*np.pi*r0/N)                                    # temporal in-block phase
    # ---------- block maps (chi-rep) ----------
    def Q(self, f):        # f: (N,N,N,N,4) -> (M,M,M,M,4)
        M, c = self.M, self.c
        F = f.reshape(M, c, M, c, M, c, M, c, 4)*self.qph[None, :, None, None, None, None, None, None, None]
        return F.sum(axis=(1, 3, 5, 7))/c**2
    def Qh(self, v):       # (M^4,4) -> fine
        M, c = self.M, self.c
        F = np.broadcast_to(v[:, None, :, None, :, None, :, None, :], (M, c, M, c, M, c, M, c, 4))
        F = F*np.conj(self.qph)[None, :, None, None, None, None, None, None, None]
        return F.reshape(self.N, self.N, self.N, self.N, 4)/c**2
    # ---------- momentum helpers ----------
    @staticmethod
    def mul(Mat, f): return np.einsum('...ij,...j->...i', Mat, f)
    def fft(self, f): return np.fft.fftn(f, axes=AX)
    def ifft(self, f): return np.fft.ifftn(f, axes=AX)
    # ---------- field ----------
    def landau_field(self, rng):
        N = self.N
        xi = rng.standard_normal((4, N, N, N, N))
        xt = np.fft.fftn(xi, axes=(1, 2, 3, 4))
        p = 2*np.pi*np.fft.fftfreq(N)
        P = np.meshgrid(p, p, p, p, indexing='ij')
        u = np.stack([1 - np.exp(-1j*q) for q in P]); p2 = (np.abs(u)**2).sum(0)
        p2s = np.where(p2 > 0, p2, 1.0)
        proj = xt - np.conj(u)*((u*xt).sum(0)/p2s)          # P_T = 1 - d (d^+ d)^{-1} d^+, real operator
        at = 2.0*proj/np.sqrt(p2s)
        at[:, 0, 0, 0, 0] = 0.0
        a = np.fft.ifftn(at, axes=(1, 2, 3, 4))
        assert np.abs(a.imag).max() < 1e-10
        return a.real            # lam = 1 units; physical field = a/sqrt(lam)
    def tree_gauge(self, a, frame='root'):
        """a'_mu(x) = a_mu(x) + om(x) - om(x+mu), om = path sum root->x, path order 0,1,2,3 (direction-ordered tree).
        frame='none': return a unchanged (= D-part only: Landau field in D, transport of Q ignored)."""
        M, c, N = self.M, self.c, self.N
        if frame == 'none': return a.copy()
        A = [a[mu].reshape(M, c, M, c, M, c, M, c) for mu in range(4)]
        om = np.zeros((M, c, M, c, M, c, M, c))
        # leg 0 at r1=r2=r3=0
        l0 = np.concatenate([np.zeros((M, 1, M, M, M)), np.cumsum(A[0][:, :, :, 0, :, 0, :, 0], axis=1)[:, :-1]], axis=1)   # (M,c,M,M,M)
        # leg 1 at (r0, t, 0, 0)
        l1 = np.concatenate([np.zeros((M, c, M, 1, M, M)), np.cumsum(A[1][:, :, :, :, :, 0, :, 0], axis=3)[:, :, :, :-1]], axis=3)  # (M,c,M,c,M,M)
        l2 = np.concatenate([np.zeros((M, c, M, c, M, 1, M)), np.cumsum(A[2][:, :, :, :, :, :, :, 0], axis=5)[:, :, :, :, :, :-1]], axis=5)  # (M,c,M,c,M,c,M)
        l3 = np.concatenate([np.zeros((M, c, M, c, M, c, M, 1)), np.cumsum(A[3], axis=7)[..., :-1]], axis=7)
        om = (l0[:, :, :, None, :, None, :, None] + l1[:, :, :, :, :, None, :, None]
              + l2[:, :, :, :, :, :, :, None] + l3)
        om = om.reshape(N, N, N, N)
        if frame == 'mean':      # coarse frame: remove the block mean of om (constant per block -> Q covariant)
            Om = om.reshape(M, c, M, c, M, c, M, c).mean(axis=(1, 3, 5, 7))
            om = om - np.broadcast_to(Om[:, None, :, None, :, None, :, None], (M, c, M, c, M, c, M, c)).reshape(N, N, N, N)
        ap = np.stack([a[mu] + om - np.roll(om, -1, axis=mu) for mu in range(4)])
        return ap
    # ---------- perturbation ----------
    def dDW(self, ap, f):
        """first-order Wilson variation, charge +1, links e^{i ap}; f fine (chi-rep)"""
        out = np.zeros_like(f)
        for mu in range(4):
            fp = np.roll(f, -1, axis=mu)*self.ph[mu]
            out += -0.5*self.mul(I4 - G[mu], (1j*ap[mu])[..., None]*fp)
            am = np.roll(ap[mu], 1, axis=mu)
            fm = np.roll(f, 1, axis=mu)*np.conj(self.ph[mu])
            out += -0.5*self.mul(I4 + G[mu], (-1j*am)[..., None]*fm)
        return out
    def dH(self, ap, f): return self.mul(G5, self.dDW(ap, f))
    def dsgn_hat(self, ap, fh):
        """momentum-space in/out: d sgn(H)[dH] fh = int_0^inf dt e^{-tR}(dH - Ht dH Ht) e^{-tR} fh"""
        acc = np.zeros_like(fh)
        for t, wq in zip(self.tq, self.wq):
            E = np.exp(-t*self.R)[..., None]
            g1 = E*fh; g2 = self.mul(self.Ht, g1)
            h1 = self.fft(self.dH(ap, self.ifft(g1))); h2 = self.fft(self.dH(ap, self.ifft(g2)))
            acc += wq*E*(h1 - self.mul(self.Ht, h2))
        return acc
    # ---------- coarse operators ----------
    def Y0_dense(self):
        M = self.M; n = 4*M**4
        Y = np.zeros((n, n), complex)
        for j in range(n):
            v = np.zeros(n, complex); v[j] = 1.0
            f = self.fft(self.Qh(v.reshape(M, M, M, M, 4)))
            Y[:, j] = self.Q(self.ifft(self.mul(self.ImDinv, f))).reshape(-1)
        return 0.5*(Y + Y.conj().T)
    def T1(self, ap, v):   # Q D0^{-1} dD D0^{-1} Q^* v
        M = self.M
        f = self.mul(self.Dinv, self.fft(self.Qh(v.reshape(M, M, M, M, 4))))
        f = 0.5*self.mul(G5, self.dsgn_hat(ap, f))
        return self.Q(self.ifft(self.mul(self.Dinv, f))).reshape(-1)
    def T1h(self, ap, v):  # Q D0^{-*} dD^* D0^{-*} Q^* v,  dD^* = dsgn g5 /2
        M = self.M
        f = self.mul(self.Dinvh, self.fft(self.Qh(v.reshape(M, M, M, M, 4))))
        f = 0.5*self.dsgn_hat(ap, self.mul(G5, f))
        return self.Q(self.ifft(self.mul(self.Dinvh, f))).reshape(-1)
    def dY(self, ap, v): return -(self.T1(ap, v) - self.T1h(ap, v))/(2j)

def lanczos_top(matvec, n, k, rng):
    """largest eigenvalue of Hermitian PSD operator by Lanczos with full reorthogonalization; returns list per step"""
    q = rng.standard_normal(n) + 1j*rng.standard_normal(n); q /= np.linalg.norm(q)
    Qs = [q]; al = []; be = []; est = []
    for j in range(k):
        w = matvec(Qs[-1])
        a = np.vdot(Qs[-1], w).real; al.append(a)
        for qq in Qs: w = w - np.vdot(qq, w)*qq
        for qq in Qs: w = w - np.vdot(qq, w)*qq
        b = np.linalg.norm(w)
        T = np.diag(al) + np.diag(be, 1) + np.diag(be, -1)
        est.append(np.linalg.eigvalsh(T).max())
        if b < 1e-14: break
        be.append(b); Qs.append(w/b)
    return est
