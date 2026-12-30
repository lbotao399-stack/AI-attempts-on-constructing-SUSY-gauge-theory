# R3 free-field lattice sums for the lasso loops C_y of lemma_Z_mean.md §2.5-2.6.
# Feynman kernel on Z^4: G(x) = int_0^inf prod_nu ive(x_nu, 2t) dt  (ive = e^{-x} I_n(x)).
# <j,Gj> for closed currents; method A: straight segments (cumulative Bessel sums), method B: dense fields (tensor contraction).
import numpy as np
from scipy.special import ive
from numpy.polynomial.legendre import leggauss

def tgrid(Tmax, n=200, t0=1e-6):
    x, w = leggauss(n)
    a, b = np.log(t0), np.log(Tmax)
    u = 0.5*(b-a)*x + 0.5*(b+a)
    t = np.exp(u)
    return t, 0.5*(b-a)*w*t, t0          # int f dt ~ sum wt f(t) + t0 f(0)

class Tab:
    def __init__(self, K, t):
        self.K = K
        k = np.arange(-K, K+1)
        self.I = ive(np.abs(k)[:, None], 2*t[None, :])          # (2K+1, nt)
        P = np.cumsum(self.I, axis=0)
        self.PP = np.cumsum(P, axis=0)
    def pp(self, k):                                           # PP[k], k int array, index offset K
        return self.PP[k + self.K]
    def lsum(self, c, L1, L2):
        # sum_{n<L1, m<L2} I[c+n-m]  (vectorised over arrays c, L1, L2)
        a = self.pp(c+L1-1) - self.pp(c-1) - self.pp(c+L1-1-L2) + self.pp(c-1-L2)
        return a
    def tr(self, d):
        return self.I[np.abs(d) + self.K]

def seg_energy(segs, tab, wt, t0):
    """segs: list of (axis, start[ny,4] int array, length[ny], sign) ; returns <j,Gj> per y (ny,), and dipole tail ingredients."""
    ny = segs[0][1].shape[0]
    tot = np.zeros((ny, wt.size))
    for i, (ai, si, Li, gi) in enumerate(segs):
        for k, (ak, sk, Lk, gk) in enumerate(segs):
            if ak != ai or k < i:
                continue
            d = si - sk
            f = tab.lsum(d[:, ai], Li, Lk)
            for nu in range(4):
                if nu != ai:
                    f = f * tab.tr(d[:, nu])
            tot += (gi*gk*(1 if k == i else 2)) * f
    return tot

def dipole(segs):
    ny = segs[0][1].shape[0]
    D = np.zeros((ny, 4, 4))
    for (a, s, L, g) in segs:
        for r in range(4):
            if r == a:
                D[:, r, a] += g*(L*s[:, r] + 0.5*L*L)
            else:
                D[:, r, a] += g*L*s[:, r]
    return D

def energy_segments(segs, Tmax, n=200):
    t, wt, t0 = tgrid(Tmax, n)
    K = 0
    for (a, s, L, g) in segs:
        K = max(K, int(np.abs(s).max()) + int(np.max(L)) + 2)
    tab = Tab(2*K + 2, np.concatenate([t, [0.0]]))
    # f(0): ive(n,0) = delta_n0
    tot = seg_energy(segs, tab, None if False else np.zeros(t.size+1), t0)
    body = tot[:, :-1] @ wt + t0*tot[:, -1]
    D = dipole(segs)
    tail = (D**2).sum(axis=(1, 2))/(64*np.pi**2*Tmax**2)
    return body + tail, body, tail

# ---------- geometry ----------
def runs_canon(y):
    """y: (ny,4) -> list of (axis, length array) for c_y = e_1^{y_1}...e_4^{y_4}"""
    return [(nu, y[:, nu]) for nu in range(4)]

def runs_hier(y, j):
    out = []
    for s in range(j-1, -1, -1):
        dig = (y // 3**s) % 3
        for nu in range(4):
            out.append((nu, dig[:, nu]*3**s))
    return out

def lasso_segments(y, mu, ell, runs):
    """closed loop r -> (path) -> y -> (straight ell along mu) -> y' -> (translated path reversed) -> r' -> (root line reversed) -> r"""
    ny = y.shape[0]
    segs = []
    pos = np.zeros((ny, 4), dtype=np.int64)
    for (nu, L) in runs:
        segs.append((nu, pos.copy(), L.astype(np.int64), +1))
        pos[:, nu] += L
    assert np.all(pos == y)
    segs.append((mu, y.astype(np.int64).copy(), np.full(ny, ell, dtype=np.int64), +1))
    sh = np.zeros(4, dtype=np.int64); sh[mu] = ell
    for (a, s, L, g) in list(segs[:-1]):
        segs.append((a, s + sh, L, -1))
    segs.append((mu, np.zeros((ny, 4), dtype=np.int64), np.full(ny, ell, dtype=np.int64), -1))
    return segs

def square_segments(d):
    z = np.zeros((1, 4), dtype=np.int64)
    e = lambda v: np.array([v], dtype=np.int64)
    L = np.full(1, d, dtype=np.int64)
    return [(0, z.copy(), L, +1), (1, z + e([d, 0, 0, 0]), L, +1),
            (0, z + e([0, d, 0, 0]), L, -1), (1, z.copy(), L, -1)]

# ---------- method B: dense averaged current ----------
def avg_current(ell, mu, kind, j=None):
    """Jbar_nu(z) on box with extent 2ell along mu, ell otherwise; returns list of 4 arrays."""
    shp = [ell]*4; shp[mu] = 2*ell
    phi = [np.zeros([ell]*4) for _ in range(4)]
    if kind == 'canon':
        for nu in range(4):
            k = np.arange(ell)
            prof = (ell - 1 - k)/float(ell)**(nu+1)        # (ell-1-k) ell^{3-nu} / ell^4
            idx = [slice(None)]*4
            for r in range(nu+1, 4):
                idx[r] = 0
            sub = phi[nu][tuple(idx)]                       # dims 0..nu free
            shape = [1]*sub.ndim; shape[nu] = ell
            sub += prof.reshape(shape)
    else:
        g = np.indices([ell]*4).reshape(4, -1).T           # all y
        pos = np.zeros_like(g)
        for (nu, L) in runs_hier(g, j):
            for m in range(int(L.max()) if L.size else 0):
                msk = L > m
                p = pos[msk].copy(); p[:, nu] += m
                flat = np.ravel_multi_index(p.T, [ell]*4)
                phi[nu] += np.bincount(flat, minlength=ell**4).reshape([ell]*4)
            pos[:, nu] += L
        for nu in range(4):
            phi[nu] /= float(ell)**4
    J = [np.zeros(shp) for _ in range(4)]
    for nu in range(4):
        sl = [slice(0, ell)]*4
        J[nu][tuple(sl)] += phi[nu]
        sl2 = [slice(0, ell)]*4; sl2[mu] = slice(ell, 2*ell)
        J[nu][tuple(sl2)] -= phi[nu]
    zmu = np.arange(2*ell)
    cnt = np.minimum(zmu, ell-1) - np.maximum(0, zmu-ell+1) + 1
    cnt[2*ell-1] = 0
    shape = [1]*4; shape[mu] = 2*ell
    S = (cnt/float(ell)**4).reshape(shape) * np.ones(shp)
    J[mu] += S
    idx = [0]*4; idx[mu] = slice(0, ell)
    J[mu][tuple(idx)] -= 1.0
    return J

def divergence(J):
    """(div J)(z) = sum_nu [J_nu(z - e_nu) - J_nu(z)] on padded box"""
    shp = [s+2 for s in J[0].shape]
    div = np.zeros(shp)
    for nu in range(4):
        Jp = np.zeros(shp); Jp[1:-1, 1:-1, 1:-1, 1:-1] = J[nu]
        div -= Jp
        div += np.roll(Jp, 1, axis=nu)
    return np.abs(div).max()

def energy_field(J, Tmax, n=96):
    t, wt, t0 = tgrid(Tmax, n, t0=1e-5)
    shp = J[0].shape
    vals = np.zeros(t.size)
    for it, tt in enumerate(t):
        M = []
        for r in range(4):
            a = np.arange(shp[r])
            M.append(ive(np.abs(a[:, None]-a[None, :]), 2*tt))
        s = 0.0
        for nu in range(4):
            X = J[nu]
            for r in range(4):
                X = np.moveaxis(np.tensordot(M[r], X, axes=([1], [r])), 0, r)
            s += float((X*J[nu]).sum())
        vals[it] = s
    f0 = sum(float((x*x).sum()) for x in J)
    body = vals @ wt + t0*f0
    D = np.zeros((4, 4))
    grids = np.indices(shp)
    for nu in range(4):
        for r in range(4):
            D[r, nu] = ((grids[r] + (0.5 if r == nu else 0.0))*J[nu]).sum()
    tail = (D**2).sum()/(64*np.pi**2*Tmax**2)
    return body + tail, body, tail, f0
