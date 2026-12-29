"""Finite implementation of (1) in principal_filter.md, including SO(5)."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

import numpy as np

cutoff = run_path(str(Path(__file__).with_name("higgs_filter.py")))["cutoff"]
pairs = tuple(combinations(range(5), 2))
basis = np.eye(5)
skew = np.array([np.outer(basis[j], basis[i])-np.outer(basis[i], basis[j])
                 for i, j in pairs])


def projected(phi, cols, degrees, b=1.):
    """P_j(phi) are the row vectors of the real two-dimensional array cols."""
    if b < 1:
        raise ValueError("b must be at least one")
    cols = np.asarray(cols)
    degrees = np.asarray(degrees)
    if (cols.ndim != 2 or not np.isrealobj(cols) or
            degrees.shape != (len(cols),) or np.any(degrees < 0)):
        raise ValueError("real rows with nonnegative degrees required")
    power = float(np.linalg.norm(phi)**2)
    r = np.sqrt(1+power)
    # SVD on the generating columns avoids squaring small singular values.
    _, h, right = np.linalg.svd(cols/(r**degrees[:, None]), full_matrices=True)
    h = np.pad(h, (0, cols.shape[1]-len(h)))
    factor = 1-float(cutoff(np.array([power/b**2]))[0])
    f = 1-factor*cutoff(r*h**2)
    return (right.T*f)@right


def so5(phi, b=1.):
    """SO(5) on two real vectors, complexified. Output adjoint, matter."""
    phi = np.asarray(phi).reshape(2, 5)
    vectors = np.vstack((phi.real, phi.imag))
    # All wedges and epsilon-duals of triples span the fixed two-forms.
    wedges = [np.einsum("i,kij,j->k", vectors[j], skew, vectors[i])
              for i, j in combinations(range(4), 2)]
    triples = [[np.linalg.det(np.vstack((vectors[list(ids)], basis[[i, j]])))
                for i, j in pairs] for ids in combinations(range(4), 3)]
    adj = projected(phi, wedges+triples, [2]*6+[3]*4, b)
    # At rank four the fixed vector space also includes the dual of all four.
    dual = np.array([np.linalg.det(np.vstack((vectors, v))) for v in basis])
    a = projected(phi, np.vstack((vectors, dual)), [1]*4+[4], b)
    return adj, np.kron(np.eye(2), a)
