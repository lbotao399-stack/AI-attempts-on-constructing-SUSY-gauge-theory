"""Independent adjoint SU(2) overlap + transported block source (reviewer code).
Axis 0 = time (antiperiodic fermions). Index = site*12 + colour*4 + spin."""
import itertools
import numpy as np

S1 = np.array([[0, 1], [1, 0]], complex)
S2 = np.array([[0, -1j], [1j, 0]], complex)
S3 = np.array([[1, 0], [0, -1]], complex)
SIG = (S1, S2, S3)
Z2 = np.zeros((2, 2), complex)
I2 = np.eye(2, dtype=complex)
# gamma_0 (time) and spatial gammas, chiral basis
G = [np.block([[Z2, I2], [I2, Z2]])] + [np.block([[Z2, -1j * s], [1j * s, Z2]]) for s in SIG]
G5 = np.diag([1, 1, -1, -1]).astype(complex)


def su2(v):
    v = np.asarray(v, float)
    r = np.linalg.norm(v)
    if r == 0:
        return I2.copy()
    n = sum(v[i] * SIG[i] for i in range(3)) / r
    return np.cos(r) * I2 + 1j * np.sin(r) * n


def adj(u):
    return np.array([[0.5 * np.trace(SIG[a] @ u @ SIG[b] @ u.conj().T).real for b in range(3)] for a in range(3)])


class Lat:
    def __init__(self, ext):
        self.ext = tuple(ext)
        self.sites = list(itertools.product(*[range(e) for e in ext]))
        self.idx = {s: i for i, s in enumerate(self.sites)}
        self.V = len(self.sites)
        self.dim = 12 * self.V

    def shift(self, s, mu, k=1):
        t = list(s)
        t[mu] += k
        sign = 1.0
        if t[mu] >= self.ext[mu] or t[mu] < 0:
            if mu == 0:
                sign = (-1.0) ** (t[mu] // self.ext[mu])
            t[mu] %= self.ext[mu]
        return tuple(t), sign

    def flat(self, theta):
        return {(s, mu): su2((0, 0, theta[mu] / self.ext[mu])) for s in self.sites for mu in range(4)}

    def wilson(self, U):
        W = np.zeros((self.dim, self.dim), complex)
        for s in self.sites:
            i = self.idx[s]
            W[12 * i:12 * i + 12, 12 * i:12 * i + 12] += 3.0 * np.eye(12)
            for mu in range(4):
                t, sg = self.shift(s, mu)
                j = self.idx[t]
                R = adj(U[(s, mu)])
                W[12 * i:12 * i + 12, 12 * j:12 * j + 12] += -0.5 * sg * np.kron(R, np.eye(4) - G[mu])
                W[12 * j:12 * j + 12, 12 * i:12 * i + 12] += -0.5 * sg * np.kron(R.T, np.eye(4) + G[mu])
        return W

    def overlap(self, U, gapmin=0.05):
        g5 = np.kron(np.eye(3 * self.V), G5)
        H = g5 @ self.wilson(U)
        H = (H + H.conj().T) / 2
        w, v = np.linalg.eigh(H)
        assert np.min(np.abs(w)) > gapmin, np.min(np.abs(w))
        sgn = (v * np.sign(w)) @ v.conj().T
        return 0.5 * (np.eye(self.dim) + g5 @ sgn)

    def source(self, U, c, origin=(0, 0, 0, 0)):
        """Tree-transported block average, block side c, root at origin + c X,
        axial tree (axis order 0,1,2,3). Seam signs from antiperiodic time."""
        cext = [e // c for e in self.ext]
        blocks = list(itertools.product(*[range(e) for e in cext]))
        Q = np.zeros((12 * len(blocks), self.dim), complex)
        for bi, X in enumerate(blocks):
            root = tuple(origin[m] + c * X[m] for m in range(4))
            for d in itertools.product(range(c), repeat=4):
                # walk root -> root+d along axes 0..3; W = transport y->root
                W = np.eye(3)
                cur = tuple(r % e for r, e in zip(root, self.ext))
                sign = 1.0
                if root[0] >= self.ext[0]:
                    sign *= -1.0
                for mu in range(4):
                    for _ in range(d[mu]):
                        W = W @ adj(U[(cur, mu)])
                        cur, sg = self.shift(cur, mu)
                        sign *= sg
                j = self.idx[cur]
                Q[12 * bi:12 * bi + 12, 12 * j:12 * j + 12] += sign * np.kron(W, np.eye(4)) / c ** 2
        return Q


def mark(lat, U, c, x, a=1.0, origin=(0, 0, 0, 0), D=None):
    if D is None:
        D = lat.overlap(U)
    Q = lat.source(U, c, origin)
    Di = np.linalg.inv(D)
    Y = Q @ ((Di - Di.conj().T) / 2j) @ Q.conj().T
    y = np.linalg.eigvalsh((Y + Y.conj().T) / 2)
    t = a * x * y
    return float(np.sum(t * t / (1 + t * t)) / 4)


def translate(lat, U, s):
    """(T_s U)_{x,mu} = U_{x-s,mu} (gauge links periodic)."""
    out = {}
    for xs in lat.sites:
        src = tuple((xs[m] - s[m]) % lat.ext[m] for m in range(4))
        for mu in range(4):
            out[(xs, mu)] = U[(src, mu)]
    return out


def perturb(U, B, eps):
    return {k: su2(eps * B[k]) @ U[k] for k in U}
