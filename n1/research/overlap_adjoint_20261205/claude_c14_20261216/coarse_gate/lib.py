# Dense lattice toolkit (Claude Opus 5.5).  Overlap with Wilson kernel X = D_W - 1 (r = 1),
# D = (1 + gamma5 sgn(gamma5 X))/2, time direction 0 antiperiodic (sign on wrap hops).
# Gauge group: U(1) charge-1 (nc = 1) or SU(2) adjoint (nc = 3, real orthogonal links).
# Block map Q: direction-ordered tree transport to the root l*X, coefficient l^(-d/2).
import numpy as np
import warnings
warnings.filterwarnings("ignore", message=".*encountered in matmul")  # spurious Accelerate FP flags
from scipy.linalg import expm


def gammas(d):
    s1 = np.array([[0, 1], [1, 0]], complex); s2 = np.array([[0, -1j], [1j, 0]]); s3 = np.diag([1., -1.]).astype(complex)
    if d == 2:
        return [s1, s2], s3
    Z = np.zeros((2, 2), complex); I2 = np.eye(2)
    g = [np.block([[Z, I2], [I2, Z]])] + [np.block([[Z, -1j*s], [1j*s, Z]]) for s in (s1, s2, s3)]
    g5 = g[0] @ g[1] @ g[2] @ g[3]
    return g, g5


class Lat:
    def __init__(self, L, nc):
        self.L = tuple(L); self.d = len(L); self.nc = nc
        self.V = int(np.prod(L)); self.g, self.g5 = gammas(self.d); self.ns = self.g5.shape[0]
        self.dim = self.V*self.ns*self.nc
        self.coords = np.array(np.unravel_index(np.arange(self.V), self.L)).T

    def idx(self, x):
        return int(np.ravel_multi_index(tuple(np.mod(x, self.L)), self.L))

    def hop(self, x, mu):
        y = np.array(x); y[mu] += 1
        sgn = -1.0 if (mu == 0 and y[0] == self.L[0]) else 1.0
        return self.idx(y), sgn

    def X(self, U):
        """Wilson kernel X = D_W - 1; U[mu][site] (nc x nc)."""
        ns, nc, d = self.ns, self.nc, self.d
        B = ns*nc
        Xm = np.zeros((self.dim, self.dim), complex)
        I = np.eye(ns)
        for s in range(self.V):
            x = self.coords[s]
            Xm[s*B:(s+1)*B, s*B:(s+1)*B] += (d - 1)*np.eye(B)
            for mu in range(d):
                t, sg = self.hop(x, mu)
                Pm = 0.5*(I - self.g[mu]); Pp = 0.5*(I + self.g[mu])
                Xm[s*B:(s+1)*B, t*B:(t+1)*B] += -sg*np.kron(Pm, U[mu][s])
                Xm[t*B:(t+1)*B, s*B:(s+1)*B] += -sg*np.kron(Pp, U[mu][s].conj().T)
        return Xm

    def G5(self):
        return np.kron(np.eye(self.V), np.kron(self.g5, np.eye(self.nc)))

    def overlap(self, U):
        G5 = self.G5(); H = G5 @ self.X(U); H = 0.5*(H + H.conj().T)
        w, v = np.linalg.eigh(H)
        sg = (v*np.sign(w)) @ v.conj().T
        return 0.5*(np.eye(self.dim) + G5 @ sg), np.abs(w).min()

    def tree_path(self, l, a):
        """direction-ordered path from root to root+a: list of (offset, mu)."""
        path = []; cur = np.zeros(self.d, int)
        for mu in range(self.d):
            for _ in range(a[mu]):
                path.append((cur.copy(), mu)); cur[mu] += 1
        return path

    def blockQ(self, U, l):
        """Q: fine -> coarse (L/l), and blocked field Ubar."""
        Lc = tuple(n//l for n in self.L); C = Lat(Lc, self.nc)
        B = self.ns*self.nc; Q = np.zeros((C.dim, self.dim), complex)
        coef = l**(-self.d/2.0)
        offs = np.array(np.unravel_index(np.arange(l**self.d), (l,)*self.d)).T
        for S in range(C.V):
            r = l*C.coords[S]
            for a in offs:
                T = np.eye(self.nc, dtype=complex)
                for (o, mu) in self.tree_path(l, a):
                    T = T @ U[mu][self.idx(r + o)]
                s = self.idx(r + a)
                Q[S*B:(S+1)*B, s*B:(s+1)*B] = coef*np.kron(np.eye(self.ns), T)
        Ub = []
        for mu in range(self.d):
            arr = np.zeros((C.V, self.nc, self.nc), complex)
            for S in range(C.V):
                r = l*C.coords[S]; T = np.eye(self.nc, dtype=complex)
                for k in range(l):
                    y = r.copy(); y[mu] += k; T = T @ U[mu][self.idx(y)]
                arr[S] = T
            Ub.append(arr)
        return Q, Ub, C

    def gauge(self, U, g):
        out = []
        for mu in range(self.d):
            arr = np.zeros_like(U[mu])
            for s in range(self.V):
                t = self.idx(self.coords[s] + np.eye(self.d, dtype=int)[mu])
                arr[s] = g[s] @ U[mu][s] @ g[t].conj().T
            out.append(arr)
        return out

SO3 = [np.array([[0, 0, 0], [0, 0, -1], [0, 1, 0]], float), np.array([[0, 0, 1], [0, 0, 0], [-1, 0, 0]], float),
       np.array([[0, -1, 0], [1, 0, 0], [0, 0, 0]], float)]


def smooth_noise(rng, L, xi):
    """periodic Gaussian-filtered white noise, unit rms."""
    w = rng.standard_normal(L)
    k = np.meshgrid(*[2*np.pi*np.fft.fftfreq(n) for n in L], indexing='ij')
    filt = np.exp(-0.5*xi**2*sum(4*np.sin(kk/2)**2 for kk in k))
    f = np.real(np.fft.ifftn(np.fft.fftn(w)*filt))
    return f/np.sqrt(np.mean(f*f))


def u1_field(lat, rng, amp, xi, charge=0, gauge_rand=True):
    """U(1) links: smooth angles amp*noise, optional constant-flux charge, random gauge."""
    L = lat.L; ang = [amp*smooth_noise(rng, L, xi).ravel() for _ in range(lat.d)]
    if charge:
        assert lat.d == 2
        N0, N1 = L; x0 = lat.coords[:, 0]; x1 = lat.coords[:, 1]
        ang[1] = ang[1] - 2*np.pi*charge*x0/(N0*N1)
        ang[0] = ang[0] + np.where(x0 == N0 - 1, 2*np.pi*charge*x1/N1, 0.0)
    U = [np.exp(1j*a).reshape(-1, 1, 1) for a in ang]
    if gauge_rand:
        g = np.exp(1j*rng.uniform(0, 2*np.pi, lat.V)).reshape(-1, 1, 1)
        U = lat.gauge(U, g)
    return U


def su2adj_field(lat, rng, amp, xi, gauge_rand=True):
    U = []
    for mu in range(lat.d):
        comps = [amp*smooth_noise(rng, lat.L, xi).ravel() for _ in range(3)]
        U.append(np.array([expm(sum(comps[b][s]*SO3[b] for b in range(3))) for s in range(lat.V)]).astype(complex))
    if gauge_rand:
        g = np.array([expm(sum(rng.standard_normal()*2*SO3[b] for b in range(3))) for _ in range(lat.V)]).astype(complex)
        U = lat.gauge(U, g)
    return U


def site_gauge_matrix(lat, g):
    B = lat.ns*lat.nc; G = np.zeros((lat.dim, lat.dim), complex)
    for s in range(lat.V):
        G[s*B:(s+1)*B, s*B:(s+1)*B] = np.kron(np.eye(lat.ns), g[s])
    return G


def opn(A):
    return np.linalg.norm(A, 2)


def smin(A):
    return np.linalg.svd(A, compute_uv=False).min()
