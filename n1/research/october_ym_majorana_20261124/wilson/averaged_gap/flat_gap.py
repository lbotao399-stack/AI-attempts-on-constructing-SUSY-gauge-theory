"""Conditional mean of the Hermitian part of the second Wilson lift in PR 167."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
import json
from math import factorial
from pathlib import Path

import numpy as np


OFFSETS = tuple(product((-1, 0, 1), repeat=4))
CELL = np.array(OFFSETS)
FOURIER = np.exp(2j * np.pi * (CELL @ CELL.T) / 3) / 9


def path_counts():
    """A bit per outward link. Each path uses each of its links once."""
    edge_index = {}
    paths = []
    for end in OFFSETS:
        support = [j for j in range(4) if end[j]]
        row = []
        for order in permutations(support):
            x = [0] * 4
            mask = 0
            for j in order:
                edge = (tuple(x), j, end[j])
                mask |= 1 << edge_index.setdefault(edge, len(edge_index))
                x[j] += end[j]
            row.append(mask)
        paths.append(row)
    assert len(edge_index) == 216
    coeff = np.zeros((9, 81, 81))
    for i, left in enumerate(paths):
        for j, right in enumerate(paths[:i+1]):
            for d, count in Counter((a ^ b).bit_count() for a in left for b in right).items():
                coeff[d, i, j] = coeff[d, j, i] = count / (81 * len(left) * len(right))
    return coeff


def adjoint_mean(z):
    from scipy.special import ive
    if z < 0 or not np.isfinite(z):
        raise ValueError("Expected finite nonnegative beta times penalty")
    return float(ive(3, z) / ive(1, z)) if z else 0.0


def first_hermitian(p, mass):
    """Re D1(p) is scalar on the four spin components in this flat frame."""
    if not -1/2592 <= mass < 0:
        raise ValueError("Expected -1/2592 <= m < 0")
    k = (p[..., None, :] + 2*np.pi*CELL) / 3
    sine = np.sin(k)
    cosine = np.cos(k)
    weights = np.prod(((1+2*cosine)/3)**2, axis=-1)
    wilson = mass + np.sum(2*np.sin(k/2)**2, axis=-1)
    denominator = wilson**2 + np.sum(sine**2, axis=-1)
    weighted = weights / (3 * denominator)
    scalar = 1/3 + np.sum(weighted * wilson, axis=-1)
    vector = np.einsum('...k,...ki->...i', weighted, sine)
    return scalar / (scalar**2 + np.sum(vector**2, axis=-1))


def sectors(side):
    """Final-cell Bloch grid. Use the exact signed-permutation symmetries."""
    for spatial_time in combinations_with_replacement(range(side//2+1), 4):
        yield "charged_periodic", np.array(spatial_time, dtype=float)
    for spatial in combinations_with_replacement(range(side//2+1), 3):
        for t in range(side//2):
            yield "neutral_thermal", np.array((*spatial, t+0.5))


def blocks(side, mass):
    for color, index in sectors(side):
        p = (2*np.pi*index/side + 2*np.pi*CELL) / 3
        phase = np.exp(1j * CELL @ (2*np.pi*index/(3*side)))
        yield color, index, first_hermitian(p, mass), phase[:, None]*FOURIER


def mean_pilot(side, mass, couplings):
    from scipy.linalg import eigh
    from scipy.linalg.blas import zgemm, zgemv
    if side < 4 or side % 4:
        raise ValueError("Final period must be a positive multiple of four")
    coeff = path_counts()
    grams = {z: np.polynomial.polynomial.polyval(adjoint_mean(z), coeff) for z in couplings}
    haar = np.array([1/(81*factorial(np.count_nonzero(x))) for x in CELL])
    assert np.max(np.abs(coeff[0] - np.diag(haar))) < 1e-15
    assert np.max(np.abs(coeff.sum(axis=0) - 1/81)) < 1e-15
    assert abs(first_hermitian(np.zeros(4), mass) - 3*mass/(1+mass)) < 1e-14
    assert np.max(np.abs(zgemm(1, FOURIER, FOURIER, trans_a=2) - np.eye(81))) < 2e-14
    best = {z: None for z in couplings}
    counts = Counter()
    for color, index, d1, transform in blocks(side, mass):
        counts[color] += 1
        for z, gram in grams.items():
            operator = zgemm(1, transform, zgemm(1, gram, transform), trans_a=2)
            if not np.isfinite(operator).all() or np.max(np.abs(operator - operator.conj().T)) > 1e-13:
                raise ArithmeticError("Invalid Hermitian block")
            operator[np.diag_indices(81)] += d1
            eigen, vec = eigh(operator, subset_by_index=[0, 0], check_finite=False)
            value = float(eigen[0])
            if best[z] is None or value < best[z]["gap"]:
                residual = np.linalg.norm(zgemv(1, operator, vec[:, 0]) - value*vec[:, 0])
                best[z] = dict(gap=value, index=index.tolist(), color=color,
                               eigenpair_residual=float(residual))
    for z, row in best.items():
        row.update(beta_times_penalty=z, adjoint_mean=adjoint_mean(z),
                   charged_constant_rayleigh=float(3*mass/(1+mass)+grams[z].sum()/81))
    return dict(fine_side=9*side, intermediate_side=3*side, final_side=side,
                mass=mass, symmetry_representatives=dict(counts),
                quantity="min eigenvalue of Re E[L2 | fixed flat fine U and October gauge transition]",
                haar_constant_lift=str(sum((Fraction(1, 81**2*factorial(sum(v!=0 for v in x)))
                                            for x in OFFSETS), Fraction())),
                observations=list(best.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--final-side", type=int, default=4)
    parser.add_argument("--mass", type=Fraction, default=Fraction(-1, 2592))
    parser.add_argument("--couplings", nargs="+", type=float, default=[0, 1, 4, 16, 64])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = mean_pilot(args.final_side, float(args.mass), args.couplings)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
