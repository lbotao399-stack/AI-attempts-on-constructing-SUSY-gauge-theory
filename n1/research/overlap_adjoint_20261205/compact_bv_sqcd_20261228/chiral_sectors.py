"""Small finite evaluations and exact-law sampling for simple_chiral.md.

A frame has 2n rows in n orthogonal quaternionic lines, consecutive pairs
in the order (1,2), (3,4), ... . Its columns form a complex orthonormal
basis of a quaternionic kernel. No rank detection of a near-zero overlap
is attempted here. Supply a frame on the required pure-chirality sector.
"""
from itertools import combinations
from math import factorial, fsum

import numpy as np


def _j_times(e):
    x = e.conj().reshape(len(e)//2, 2, -1)
    return np.stack((x[:, 1, :], -x[:, 0, :]), axis=1).reshape(e.shape)


def check_frame(frame, atol=2e-10):
    e = np.asarray(frame, dtype=complex)
    if (e.ndim != 2 or e.shape[0] % 2 or e.shape[1] % 2 or
            e.shape[1] > e.shape[0] or not np.isfinite(e).all()):
        raise ValueError("expected a finite even-by-even frame")
    if e.shape[1]:
        if not np.allclose(e.conj().T @ e, np.eye(e.shape[1]), atol=atol, rtol=0):
            raise ValueError("frame must be an isometry")
        j = _j_times(e)
        if not np.allclose(e @ (e.conj().T @ j), j, atol=atol, rtol=0):
            raise ValueError("the kernel subspace is not invariant under the paired action")
    return e


def _values(w, n):
    values = np.asarray(w, dtype=float)
    if values.shape != (n,) or not np.isfinite(values).all():
        raise ValueError("need one finite real value per line")
    return values


def compress(frame, strengths):
    e = check_frame(frame)
    values = _values(strengths, len(e)//2)
    return e.conj().T @ (np.repeat(values, 2)[:, None]*e)


def _paired_det(h):
    """Moore determinant on Hermitian matrices from a quaternionic compression."""
    vals = np.linalg.eigvalsh(h).reshape(-1, 2)
    if not np.allclose(vals[:, 0], vals[:, 1], rtol=1e-8, atol=3e-10):
        raise ArithmeticError("lost eigenvalue pairing")
    return float(np.prod(vals.mean(axis=1)))


def generating(frame, strengths):
    """Product moment E[prod_{selected lines} strength], possibly signed."""
    return _paired_det(compress(frame, strengths))


def mixed(frame, profiles):
    """Ordered product moment, i.e. formula (5) divided by r!*p_red.

    Uses polarization with an exponential cost. Use sample for large r.
    """
    e = check_frame(frame)
    r = e.shape[1]//2
    profiles = list(profiles)
    if len(profiles) != r:
        raise ValueError("need one profile per selected line")
    if r == 0:
        return 1.
    h = [compress(e, f) for f in profiles]
    terms = []
    for k in range(1, r+1):
        for subset in combinations(h, k):
            terms.append((-1)**(r-k)*_paired_det(sum(subset)))
    return fsum(terms)/factorial(r)


def next_line(frame):
    """Return the conditional weights before taking the next ordered line."""
    e = check_frame(frame)
    if e.shape[1] == 0:
        raise ValueError("empty kernel")
    prob = np.sum(abs(e.reshape(len(e)//2, -1))**2, axis=1)
    return prob/prob.sum()


def after_line(frame, i):
    """Frame of kernel vectors vanishing on the line i, after conditioning."""
    e = check_frame(frame)
    if not isinstance(i, (int, np.integer)) or not 0 <= i < len(e)//2:
        raise ValueError("invalid line")
    if not e.shape[1]:
        raise ValueError("empty kernel")
    pair = e[2*i:2*i+2]
    length = np.linalg.norm(pair)
    if length < 1e-14:
        raise ValueError("zero or numerically unresolved line probability")
    # The two rows are orthogonal of equal norm, by paired invariance.
    q, _ = np.linalg.qr(pair.conj().T, mode="complete")
    out = e @ q[:, 2:]
    out[2*i:2*i+2] = 0
    return check_frame(out)


def sample(frame, rng=None):
    """Draw an ordered sample of r distinct line indices."""
    if rng is None:
        rng = np.random.default_rng()
    e = check_frame(frame)
    selected = []
    while e.shape[1]:
        i = int(rng.choice(len(e)//2, p=next_line(e)))
        selected.append(i)
        e = after_line(e, i)
    return tuple(selected)
