"""Complex commuting spinor ghosts in the component basis of extended_abelian.py.

A frame returns a spinor inclusion L and matrices R such that, for z = L @ u,
N = 1j * stack(R[i] @ u, axis=1) is the off-shell coefficient multiplying
real Gaussian auxiliaries. N @ N.T is the spinor antifield Hessian. All
transposes in this module are bilinear. The reference frames use dyadic
Gaussian rational entries.
"""
from pathlib import Path
from runpy import run_path

import numpy as np

cl = run_path(str(Path(__file__).with_name("extended_abelian.py")))
S = cl["lower"][3]


def transverse():
    """Matrices C(t): S_- -> S_+ for sigma_4, i sigma_3 and 8 transverse axes."""
    basis = np.eye(10, dtype=complex)
    t = [1j*basis[0], 1j*basis[1]]
    H = cl["star"]
    for i in range(3):
        e, dual = basis[4+i], H[i]@basis[4:]
        t.extend([e-dual, 1j*(e+dual)])
    return S@np.einsum("ka,aij->kij", np.stack(t), cl["lower"])


def nine():
    """L has columns in the + eigenspace followed by a line of norm 2 in -."""
    e = np.eye(16, dtype=complex)
    plus = e[[4*i+j for i in range(4) for j in (1, 2)]]
    minus = np.stack([w for i in range(4)
                      for w in (e[4*i]-e[4*i+3], 1j*(e[4*i]+e[4*i+3]))])
    y = minus[0]
    C = transverse()
    # x = sum t_i C_i y, with C_i y a perpendicular frame of squared norm 2.
    coords = (C@y)@S@plus.T/2
    frame = np.stack([np.column_stack(((C@w).T@coords, w)) for w in minus[1:]])
    return np.column_stack((plus.T, y)), frame


def eight():
    """Two-spinor vector multiplet, with coordinates from columns 0 and 1."""
    A = np.array([[[0, 1j], [1j, 0]], [[0, 1], [-1, 0]], [[1j, 0], [0, -1j]]])
    p, q = cl["P"]
    return np.eye(8), np.stack([np.kron(a, p)-np.kron(a.T, q) for a in A])


def four():
    """One spinor, in the same i times R convention."""
    return np.eye(4), -1j*cl["G"][None, :, :]


def coefficient(frame, coords):
    L, R = frame
    u = np.asarray(coords, dtype=complex)
    if u.shape != (L.shape[1],):
        raise ValueError(f"expected {L.shape[1]} ghost coordinates")
    return L@u, 1j*(R@u).T


def four_full():
    """The ordinary four ghosts including all three adjoint matter multiplets."""
    inclusion = np.eye(16, 4)
    cols = [inclusion@cl["G"]]
    for j in range(1, 4):
        block = np.eye(16)[:, 4*j:4*j+4]
        cols.extend((block, -1j*block@cl["G"]))
    return inclusion, np.stack([-1j*cols[0], *cols[1:]])
