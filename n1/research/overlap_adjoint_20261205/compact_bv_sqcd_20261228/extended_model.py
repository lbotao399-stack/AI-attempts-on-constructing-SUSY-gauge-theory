"""Dense component implementation of the models in extended_mass.md.

Input links are REAL adjoint matrices. Structure[a] is ad(T_a) in the
same orthonormal frame, and v[x, i, a] is a real scalar component. The
vertex spinors L and algebraic partners chi are the integration coordinates.
Inside each, order the variables as site, flavor, four-spin, color. The
plaquette weight, choice of bundle and integral over configurations are
separate. Intended for small boxes, with quadratic memory in spin entries.
"""
from dataclasses import dataclass
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.linalg import block_diag

cl = run_path(str(Path(__file__).with_name("extended_abelian.py")))
op = cl["op"]


def structure_su(n):
    """Bracket constants in overlap.py's defining -2 Re tr convention."""
    a = op["su_generators"](n)
    product = a[:, None]@a[None, :]
    bracket = product-product.swapaxes(0, 1)
    return 2*np.einsum("kij,abij->akb", a.conj(), bracket).real


def internal(p):
    """Return spin matrices S_i in (9) in real scalar coordinates."""
    if p not in (2, 6):
        raise ValueError("use 2 or 6 real scalar directions")
    # X^{0i} = (v_{2i-1}+i v_{2i})/2, X^{jk} its oriented conjugate.
    columns = np.zeros((p, 6), complex)
    for i in range(p//2):
        columns[2*i, i] = .5
        columns[2*i+1, i] = .5j
    columns += columns.conj()@cl["star"]
    s = 2*(p+2)
    return np.einsum("ia,akl->ikl", columns, cl["upper"][4:, :s, :s])


def inverse_filter(v, structure, b):
    """The positive color filter of extended_mass.md. None gives identity."""
    d = structure.shape[0]
    if b is None:
        return np.eye(d)
    if b < 1:
        raise ValueError("filter threshold b >= 1")
    norm = (v*v).sum()/b**2
    if norm <= 1:
        return np.eye(d)
    if norm >= 2:
        f = 0.
    else:
        # exp(-1/(2-t)) / (exp(-1/(2-t)) + exp(-1/(t-1)))
        f = np.exp(-np.logaddexp(0., 1/(2-norm)-1/(norm-1)))
    ad = np.einsum("ia,akl->ikl", v, structure)
    matrix = np.eye(d)+(ad.transpose(0, 2, 1)@ad).sum(axis=0)
    return f*np.eye(d)+(1-f)*np.linalg.inv(matrix)


def quartic(v, structure):
    """Sum of squared commutators over all unordered scalar pairs."""
    return np.linalg.norm(np.einsum("xia,xjb,akb->xijk", v, v, structure))**2/2


def scalar_cost(v, links, shape, structure, g, t):
    """Full scalar cost, without the plaquette term."""
    kin = sum(op["kinetic"](links, shape, column) for column in v.transpose(1, 0, 2))
    return (kin+t*(v*v).sum()+g*g*quartic(v, structure))/2


@dataclass
class Doubled:
    matrix: np.ndarray
    log_multiplier: float
    gap: float
    transforms: np.ndarray
    scale: np.ndarray

    def log_pfaffian(self):
        phase, logabs = op["log_pfaffian"](self.matrix)
        return phase, logabs+self.log_multiplier

    def rows(self, eta, chi):
        """Translate linear source rows in principal and algebraic coordinates."""
        eta, chi = np.asarray(eta), np.asarray(chi)
        if eta.shape != chi.shape or eta.shape[-1] != self.scale.size:
            raise ValueError("paired source rows have incompatible shape")
        return np.concatenate([eta*self.scale, chi-eta@self.transforms], axis=-1)


def doubled(v, links, shape, structure, g, b=None, scale=None):
    """Construct the oriented skew matrix, with optional real column scaling.

    b=None is the original action. scale is a positive length-d array for
    conditioning the L block by color. log_multiplier undoes the congruence.
    The overlap helper checks the spectral band, not the gauge collar.
    """
    v = np.asarray(v)
    if not np.isrealobj(v) or not np.isrealobj(structure):
        raise ValueError("use real components")
    v = v.astype(float)
    structure = np.asarray(structure, dtype=float)
    volume, p, d = v.shape
    if (np.prod(shape) != volume or links.shape[-2:] != (d, d)
            or structure.shape != (d, d, d)
            or not np.allclose(structure+structure.swapaxes(1, 2), 0.)
            or not np.allclose(structure+structure.swapaxes(0, 2), 0.)):
        raise ValueError("incompatible Lie or box input")
    if g <= 0:
        raise ValueError("use positive gauge coupling")
    D, gap = op["overlap"](links, shape)
    spin = internal(p)
    h = (p+2)//2
    k = op["spin_lift"](op["C"], volume, d)@D
    K = np.kron(np.eye(h), k)
    index = np.arange(len(K)).reshape(h, volume, 4, d).transpose(1, 0, 2, 3).ravel()
    K = K[np.ix_(index, index)]
    C = op["spin_lift"](op["C"], h*volume, d)
    ad = np.einsum("xia,akl->xikl", v, structure)
    sites = (g/2)*np.einsum("iab,xilr->xalbr", spin, ad)
    Y = block_diag(*sites.reshape(volume, 4*h*d, 4*h*d))
    F = block_diag(*(np.kron(np.eye(4*h), inverse_filter(x, structure, b)) for x in v))
    if scale is None:
        scale = np.ones(d)
    scale = np.asarray(scale, dtype=float)
    if scale.shape != (d,) or not np.all(np.isfinite(scale) & (scale > 0)):
        raise ValueError("expected positive finite multipliers, one per color")
    a = np.tile(scale, volume*4*h)
    KF = K@F
    off = -a[:, None]*KF
    matrix = np.block([[(K+Y)*a[:, None]*a, off], [-off.T, F.T@KF-C]])
    return Doubled(matrix, -np.log(a).sum(), gap, F, a)
