"""Exact finite center-sign sum for the original four-leaf SU(2) clover.

Numerical evaluation uses arrays of quaternions U = w I - i v.sigma.
The last three entries of each quaternion use the original generator basis.
"""

from itertools import combinations, product
import numpy as np


def clover_paths():
    """Original plane order and four oriented closed paths based at the site."""
    paths = []
    for mu, nu in combinations(range(4), 2):
        square = ((mu, 1), (nu, 1), (mu, -1), (nu, -1))
        paths.extend(square[i:] + square[:i] for i in range(4))
    return paths


def incident_characters(paths):
    # For the returning step, its reverse points out of the marked vertex.
    signs = np.array([(1,) + choices for choices in product((-1, 1), repeat=7)])
    pairs = []
    for path in paths:
        first, last = path[0], path[-1]
        pair = (2 * first[0] + int(first[1] < 0), 2 * last[0] + int(last[1] > 0))
        pairs.append(signs[:, pair[0]] * signs[:, pair[1]])
    return np.stack(pairs, axis=1)


PATHS = clover_paths()
CHARACTERS = incident_characters(PATHS)


def center_clover(leaves, beta):
    """Average each full clover in a batch of (..., 24, 4) based leaves.

    A caller can batch by site. The inputs must use PATHS and the original
    Wilson beta. Return the six color vectors in the basis T_i=-i sigma_i/2.
    """
    leaves = np.asarray(leaves, dtype=float)
    if leaves.shape[-2:] != (24, 4) or not np.isfinite(leaves).all() or not np.isfinite(beta):
        raise ValueError("Expected finite SU(2) leaves of shape (..., 24, 4) and finite beta")
    score = np.einsum("...p,zp->...z", leaves[..., 0], CHARACTERS, optimize=False)
    logits = beta * (score - (score.max(axis=-1, keepdims=True) if beta >= 0
                              else score.min(axis=-1, keepdims=True)))
    weights = np.exp(logits)
    mean_sign = np.einsum("...z,zp->...p", weights, CHARACTERS, optimize=False) / weights.sum(axis=-1, keepdims=True)
    summands = mean_sign[..., None] * leaves[..., 1:] / 2
    return summands.reshape(leaves.shape[:-2] + (6, 4, 3)).sum(axis=-2)
