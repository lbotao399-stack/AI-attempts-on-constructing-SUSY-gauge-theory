"""Full N=2 hypermultiplets. Component data for overlap.py and hyper_classical.md.

All generators are real skew matrices on W or on the adjoint. J acts as i on
the input unitary representation regarded as real. One chiral complex vector
phi is (varphi, Phi) with an adjoint and the complexification of W.
"""
from dataclasses import dataclass
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.linalg import block_diag

model = run_path(str(Path(__file__).with_name("extended_model.py")))
cl, op = model["cl"], model["op"]


@dataclass
class FullHyper:
    adj: np.ndarray
    t: np.ndarray
    J: np.ndarray

    def __post_init__(self):
        self.d, self.h = len(self.adj), len(self.J)
        self.n = self.d+self.h
        if self.adj.shape != (self.d,)*3 or self.t.shape != (self.d, self.h, self.h):
            raise ValueError("color generator dimensions")
        if (self.J.shape != (self.h, self.h)
                or not np.allclose(self.J@self.J, -np.eye(self.h))
                or not np.allclose(self.t@self.J, self.J@self.t)):
            raise ValueError("incompatible complex structure")
        for x in (self.t, self.adj, self.J):
            if not np.isrealobj(x) or not np.allclose(x+x.swapaxes(-1, -2), 0):
                raise ValueError("expected real skew generators")
        self.generators = np.zeros((self.d, self.n, self.n))
        self.generators[:, :self.d, :self.d] = self.adj
        self.generators[:, self.d:, self.d:] = self.t
        # Hessian on Phi divided by g, per unit adjoint scalar.
        self.cubic = -1j*np.sqrt(2)*self.t@self.J

    @classmethod
    def unitary(cls, adj, rho):
        """rho is the complex anti-Hermitian derivative of a representation."""
        return cls(adj, op["realify"](rho), op["realify"](1j*np.eye(rho.shape[-1])))

    @classmethod
    def sqcd(cls, colors, flavors, unitary=False):
        """SU(N) or U(N) with defining pairs, metric -2 Re tr_fund."""
        if colors < 1 or flavors < 1 or (colors < 2 and not unitary):
            raise ValueError("positive rank and at least one pair required")
        gens = (op["su_generators"](colors) if colors > 1
                else np.empty((0, 1, 1), complex))
        if unitary:
            central = 1j*np.eye(colors)/np.sqrt(2*colors)
            gens = np.concatenate((gens, central[None]))
        if colors == 1:
            adj = np.zeros((1, 1, 1))
        else:
            adj = model["structure_su"](colors)
            adj = np.pad(adj, (0, int(unitary)))
        return cls.unitary(adj, np.kron(np.eye(flavors), gens))

    def split(self, phi):
        p = np.asarray(phi, dtype=complex)
        if p.shape[-1] != self.n:
            raise ValueError("chiral dimension")
        return p[..., :self.d], p[..., self.d:]

    def from_pair(self, varphi, q, tilde):
        """Each pair consists of flat vectors in flavor-major order."""
        u = (q+tilde)/np.sqrt(2)
        v = (q-tilde)/(1j*np.sqrt(2))
        return np.concatenate((varphi, u, v), axis=-1)

    def superpotential(self, phi, g=1.):
        """Return W, holomorphic gradient, Hessian. Allows leading batch axes."""
        a, b = self.split(phi)
        H = np.zeros(a.shape[:-1]+(self.n, self.n), complex)
        H[..., :self.d, self.d:] = g*np.einsum("aij,...j->...ai", self.cubic, b)
        H[..., self.d:, :self.d] = H[..., :self.d, self.d:].swapaxes(-1, -2)
        H[..., self.d:, self.d:] = g*np.einsum("...a,aij->...ij", a, self.cubic)
        w = .5*np.einsum("...ij,...j->...i", H, phi)
        return np.einsum("...i,...i->...", phi, w)/3, w, H

    def moments(self, b):
        """Real triplet, last two axes ordered (3,dim G)."""
        mu = np.einsum("...i,aij,...j->...a", b.conj(), 1j*self.t, b).real
        nu = -np.einsum("...i,aij,...j->...a", b, self.t@self.J, b)
        return np.stack((mu, nu.real, nu.imag), -2)

    def constraints(self, phi):
        """The real rows on the right of (3), scaled to a sum of squares."""
        a, b = self.split(phi)
        x, y = np.sqrt(2)*a.real, np.sqrt(2)*a.imag
        F = np.einsum("...a,aij,...j->...i", x, self.adj, y)
        P = np.sqrt(2)*np.einsum("...a,aij,...j->...i", x, self.t, b)
        Q = np.sqrt(2)*np.einsum("...a,aij,...j->...i", y, self.t, b)
        mu = self.moments(b).reshape(a.shape[:-1]+(3*self.d,))
        return np.concatenate((F, P.real, P.imag, Q.real, Q.imag, mu), axis=-1)

    def orbit(self, phi):
        """Real orbit derivative in Euclidean coordinates (single site)."""
        u = np.einsum("aij,j->ia", self.generators, phi)
        return np.sqrt(2)*np.vstack((u.real, u.imag))

    def jacobian(self, phi):
        """Exact polarization of the real homogeneous quadratic constraints."""
        e = np.eye(self.n)/np.sqrt(2)
        shifts = np.vstack((e, 1j*e))
        return ((self.constraints(phi+shifts)-self.constraints(phi-shifts))/2).T

    def vertex(self, phi, g=1.):
        """Positive-chirality symmetric color matrix in the unscaled L basis."""
        _, _, H = self.superpotential(phi, g)
        Y = g/np.sqrt(2)*np.einsum("...i,aij->...aj", phi.conj(), 1j*self.generators)
        M = np.zeros(phi.shape[:-1]+(self.d+self.n,)*2, complex)
        M[..., :self.d, self.d:] = Y
        M[..., self.d:, :self.d] = Y.swapaxes(-1, -2)
        M[..., self.d:, self.d:] = H/2
        return M

    def doubled(self, shape, adj_links, matter_links, phi, g=1., summed=False):
        """Dense whole-box skew matrix. Links include no spin signs."""
        d0, _ = op["overlap"](adj_links, shape)
        d1, _ = op["overlap"](matter_links, shape)
        # The matter space contains a second identical adjoint.
        vol = int(np.prod(shape))
        full = np.zeros((vol*4*self.n,)*2, complex)
        gauge = np.arange(len(full)) % self.n < self.d
        full[np.ix_(gauge, gauge)] = d0
        full[np.ix_(~gauge, ~gauge)] = d1
        _, _, H = self.superpotential(phi, g)
        return op["sqcd_matrix"](d0, full, phi, self.generators, g/np.sqrt(2),
                                 hessian=H, summed=summed)

    def bracket(self, a, b):
        """The skew operation on g + W, complex bilinear."""
        x, u = self.split(a)
        y, v = self.split(b)
        ab = np.einsum("...a,aij,...j->...i", x, self.adj, y)
        uv = np.einsum("...i,aij,...j->...a", v, self.t, u)
        av = np.einsum("...a,aij,...j->...i", x, self.t, v)
        bu = np.einsum("...a,aij,...j->...i", y, self.t, u)
        return np.concatenate((ab+uv, av-bu), axis=-1)

    def vector_slots(self, A, phi):
        """The ten slots in (5), embedded in g+W by zero padding."""
        a, u = self.split(phi)
        B = np.zeros((10, self.n), complex)
        B[:4, :self.d] = A
        y = np.zeros((3, self.n), complex)
        y[0, :self.d] = a
        y[1, self.d:] = u/np.sqrt(2)
        y[2, self.d:] = self.J@u/np.sqrt(2)
        B[4:] = cl["scalar_columns"](y)
        return B

    def spin_slots(self, psi):
        """Isometry into (16,g+W) for psi of shape (4,d+n)."""
        spin = np.zeros((16, self.n), complex)
        spin[:4, :self.d] = psi[:, :self.d]
        spin[4:8, :self.d] = psi[:, self.d:2*self.d]
        spin[8:12, self.d:] = psi[:, 2*self.d:]/np.sqrt(2)
        spin[12:, self.d:] = psi[:, 2*self.d:]@self.J.T/np.sqrt(2)
        return spin

    def restrict(self, spin):
        return np.hstack((spin[:4, :self.d], spin[4:8, :self.d],
                          (spin[8:12, self.d:]+spin[12:, self.d:]@self.J)/np.sqrt(2)))


def branches(colors, flavors, unitary=False):
    """Real dimensions of the compact SQCD vacuum branches.

    Keys are the generic hyper ranks, with key N also for the SU(N)
    baryonic branch. An SU(N) rank N-1 point belongs to full breaking.
    """
    if colors < 1 or (colors < 2 and not unitary) or flavors < 0:
        raise ValueError("invalid colors or flavors")
    cap = min(colors if unitary else colors-2, flavors//2)
    out = {p: 2*(colors-p-int(not unitary))+4*p*(flavors-p) for p in range(cap+1)}
    if not unitary and flavors >= colors:
        out[colors] = 4*(colors*(flavors-colors)+1)
    return out


def flat_pair(colors, flavors, p, unitary=False):
    """A zero of the moment equations with the indicated generic stabilizer."""
    if p not in branches(colors, flavors, unitary) or not flavors:
        raise ValueError("expected a branch of a theory with at least one pair")
    h = FullHyper.sqcd(colors, flavors, unitary)
    Q = np.zeros((colors, flavors), complex)
    P = np.zeros_like(Q)
    Q[:p, :p] = np.eye(p)
    if unitary or p < colors:
        P[:p, p:2*p] = np.eye(p)
    # A regular diagonal in the residual algebra.
    roots = np.arange(colors-p, dtype=float)+1
    if not unitary and len(roots):
        roots = roots**2-.37*roots
        roots -= roots.mean()
    x = np.diag(np.r_[np.zeros(p), roots])*1j
    if p < colors and np.min(abs(roots)) < 1.e-8:
        raise ArithmeticError("choice of residual Cartan element is not regular")
    d = colors*flavors
    axes = h.t[:, :colors, :colors]+1j*h.t[:, d:d+colors, :colors]
    a = 2*np.einsum("aij,ij->a", axes.conj(), x).real
    return h, h.from_pair(a/np.sqrt(2), Q.T.ravel(), P.T.conj().ravel())
