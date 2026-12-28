"""Local symbols for the free N=4 abelian algebra in extended_abelian.md.

Coordinates are (A_mu, X^{01},X^{02},X^{03},X^{12},X^{13},X^{23})
with X=U/sqrt(2), and four four-spinors in order. A ghost z is shaped
(4,4), one row for each spinor. Derivatives are formal real symbols.
All entries are Gaussian integers on the integral ghost tests.
"""
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.linalg import block_diag

op = run_path(str(Path(__file__).with_name("overlap.py")))
C, gamma, G = (op[k] for k in ("C", "GAMMA", "CHI"))
P = ((np.eye(4)+G)/2, (np.eye(4)-G)/2)
pairs = tuple(combinations(range(4), 2))
eps = np.zeros((4,)*4, dtype=int)
for word in permutations(range(4)):
    eps[word] = (-1)**sum(a > b for i, a in enumerate(word) for b in word[i+1:])
star = np.array([[eps[a, b, c, d] for c, d in pairs] for a, b in pairs])
E = np.zeros((4, 4, 6), dtype=int)
for j, (a, b) in enumerate(pairs):
    E[a, b, j], E[b, a, j] = 1, -1
dual = E@star
spin = np.array([np.kron(np.eye(4), C@g) for g in gamma])
S = C@gamma[3]
Q = np.array([[a@b-b@a for b in gamma] for a in gamma])/2


def symbols(ghost):
    """Return T, R^mu, v^mu for QB=T chi, Qchi=R^mu d_mu B."""
    z = np.asarray(ghost, dtype=complex).reshape(4, 4)
    T = np.zeros((10, 16), dtype=complex)
    R = np.zeros((4, 16, 10), dtype=complex)
    v = np.array([np.sum(z*(z@(C@g))) for g in gamma])
    for a in range(4):
        i = slice(4*a, 4*a+4)
        T[:4, i] = np.array([z[a]@C@g for g in gamma])
        for mu in range(4):
            R[mu, i, :4] = (Q[mu]@z[a]).T
        for b in range(4):
            j = slice(4*b, 4*b+4)
            T[4:, j] += (-1j*np.outer(E[a, b], z[a]@P[0]@C)
                          +1j*np.outer(dual[a, b], z[a]@P[1]@C))
            for mu in range(4):
                R[mu, j, 4:] += (-2j*np.outer(P[0]@gamma[mu]@z[a], E[a, b])
                                 +2j*np.outer(P[1]@gamma[mu]@z[a], dual[a, b]))
    return T, R, v


def hessian(ghost, direction=3):
    """Constant antifield matrix and gauge coefficient from a derivative slot."""
    T, R, v = symbols(ghost)
    d = direction
    mat = -(R[d]@T+v[d]*np.eye(16))@spin[d].conj().T
    row = (T@R[d]+v[d]*np.eye(10))[d]
    return mat, row


def boson_metric(k):
    """Positive boson kinetic matrix with - sign in the exponent."""
    return block_diag((k@k)*np.eye(4)-np.outer(k, k), 2*(k@k)*star)


# Reduced ten-dimensional Clifford symbols, with lower vector indices.
metric = block_diag(np.eye(4), 2*star)  # g^{AB}
inverse = block_diag(np.eye(4), star/2)
lower = np.stack([symbols(z)[0] for z in np.eye(16)], axis=2)
tilde = -lower[3]@lower@lower[3]
tilde[3] = lower[3]
upper = np.einsum("ab,bij->aij", metric, lower)
up_tilde = np.einsum("ab,bij->aij", metric, tilde)
prod = up_tilde[:, None]@upper[None, :]
two = (prod-prod.swapaxes(0, 1))/2


def closure(ghost):
    """Return V^A and M for the full on-shell algebra."""
    z = np.asarray(ghost).reshape(16)
    v = (z@upper)@z
    return v, np.outer(z, z)-.5*np.einsum("a,aij->ij", v, tilde)


def scalar_columns(phi):
    """X^{ab} = U^{ab}/sqrt(2) ordered as the six pairs."""
    u = np.asarray(phi)
    Y = np.zeros((6,)+u.shape[1:], dtype=complex)
    Y[:3] = u/np.sqrt(2)
    return Y+np.einsum("ab,b...->a...", star, Y.conjugate())
