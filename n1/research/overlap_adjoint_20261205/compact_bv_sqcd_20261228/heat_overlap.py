"""Dense finite-heat kernel with optional open ends, for heat_action.md.

This uses the orientation and axis order of overlap.py. The full determinant
factor exp(log_heavy) belongs in the gauge weight, once per real block.
The implementation is for finite checks, with cubic matrix operations.
"""
from pathlib import Path
from runpy import run_path
from typing import NamedTuple

import numpy as np

op = run_path(str(Path(__file__).with_name("overlap.py")))
CHI, C, GAMMA = (op[s] for s in ("CHI", "C", "GAMMA"))


class Heat(NamedTuple):
    D: np.ndarray
    sign: np.ndarray
    log_heavy: float
    index: float
    gap: float


def hermitian_wilson(links, shape, open_axes=()):
    """AP in each periodic direction. Delete only the designated wrap hops."""
    shape = tuple(shape)
    if len(shape) != 4 or any(n < 1 for n in shape) or any(i not in range(4) for i in open_axes):
        raise ValueError("need four positive sides and open axes in [0,3]")
    v, r = int(np.prod(shape)), links.shape[-1]
    if (links.shape != (v, 4, r, r) or not np.isrealobj(links)
            or not np.allclose(links@links.swapaxes(-1, -2), np.eye(r), atol=1e-11, rtol=0)):
        raise ValueError("expected four real orthogonal hops at each site")
    s = 4*r
    X = 3*np.eye(v*s, dtype=complex)
    for x, point in enumerate(np.ndindex(shape)):
        J = slice(s*x, s*x+s)
        for mu in range(4):
            pos = list(point)
            pos[mu] = (pos[mu]+1) % shape[mu]
            if pos[mu] == 0 and mu in open_axes:
                continue
            t = -0.5 if pos[mu] == 0 else 0.5
            y = np.ravel_multi_index(tuple(pos), shape)
            K = slice(s*y, s*y+s)
            X[J, K] += t*np.kron(GAMMA[mu]-np.eye(4), links[x, mu])
            X[K, J] -= t*np.kron(GAMMA[mu]+np.eye(4), links[x, mu].T)
    H = np.tile(np.repeat(np.diag(CHI), r), v)[:, None]*X
    if not np.allclose(H, H.conj().T, atol=1e-12, rtol=0):
        raise ArithmeticError("Wilson kernel is not Hermitian")
    return H


def from_hermitian(H, chirality, u):
    if not np.isfinite(u) or u < 0:
        raise ValueError("use finite nonnegative heat length")
    if (H.shape != chirality.shape or H.ndim != 2 or H.shape[0] != H.shape[1]
            or not np.allclose(H, H.conj().T, atol=1e-11, rtol=0)):
        raise ValueError("expected Hermitian H and matching chirality")
    e, Q = np.linalg.eigh(H)
    s = np.tanh(u*e)
    S = (Q*s)@Q.conj().T
    logc = np.logaddexp(u*e, -u*e).sum()/2
    D = (np.eye(len(H))+chirality@S)/2
    return Heat(D, S, float(logc), float(-s.sum()/2), float(np.min(abs(e))))


def heat(links, shape, u, open_axes=()):
    H = hermitian_wilson(links, shape, open_axes)
    return from_hermitian(H, op["spin_lift"](CHI, len(links), links.shape[-1]), u)


def log_onsite(M, lengths):
    """Log of the spin factor with no hopping anywhere, for one site."""
    M = np.asarray(M)
    lengths = np.asarray(lengths, dtype=float)
    if (M.shape != (len(lengths),)*2 or not np.allclose(M.T, M)
            or not np.isfinite(lengths).all() or np.any(lengths < 0)):
        raise ValueError("one finite nonnegative heat length per color and symmetric mass")
    A = np.eye(len(M))+np.exp(-6*lengths)[:, None]*M
    return 6*lengths.sum()+2*np.linalg.slogdet(A)[1]
