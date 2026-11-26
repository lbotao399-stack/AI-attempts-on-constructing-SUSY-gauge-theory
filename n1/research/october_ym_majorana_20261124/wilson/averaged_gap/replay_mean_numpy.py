"""NumPy-only replay of the flat conditional mean with certified one-link rounding."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from math import factorial
from pathlib import Path

import numpy as np

from flat_gap import blocks, path_counts


def rounded_adjoint_mean(z):
    if z == 0:
        return 0.0
    if z < 0:
        raise ValueError('Stiffness must be nonnegative')
    def series_bounds(order):
        term = Fraction(z,2)**order / factorial(order)
        total = term
        for k in range(1,max(64,2*z+32)):
            ratio = Fraction(z*z,4*k*(k+order))
            term *= ratio
            total += term
            if ratio < 1 and term < total / 10**25:
                return total, total + term*ratio/(1-ratio)
        raise ArithmeticError('Bessel series did not converge')
    low1, high1 = series_bounds(1)
    low3, high3 = series_bounds(3)
    if float(low3/high1) != float(high3/low1):
        raise ArithmeticError('Bessel interval does not round to one float')
    return float(low3/high1)


def run(side, couplings):
    if side < 4 or side % 4:
        raise ValueError('Final period must be a positive multiple of four')
    coeffs = path_counts()
    grams = {z: np.polynomial.polynomial.polyval(rounded_adjoint_mean(z),coeffs)
             for z in couplings}
    best = {}
    counts = Counter()
    for color,index,d1,transform in blocks(side,-1/2592):
        counts[color] += 1
        for z,gram in grams.items():
            matrix = np.dot(transform.conj().T, np.dot(gram, transform))
            if not np.isfinite(matrix).all() or np.max(np.abs(matrix-matrix.conj().T)) > 2e-13:
                raise ArithmeticError("Invalid Hermitian Bloch fiber")
            matrix[np.diag_indices(81)] += d1
            lowest = float(np.linalg.eigvalsh(matrix)[0])
            if z not in best or lowest < best[z]['gap']:
                spectrum,vectors = np.linalg.eigh(matrix)
                vector = vectors[:,0]
                residual = np.linalg.norm(np.einsum('ij,j->i',matrix,vector)-spectrum[0]*vector)
                best[z] = dict(gap=lowest, eigenpair_residual=float(residual), color=color,
                               index=index.tolist(), beta_times_penalty=z)
    return dict(final_side=side, fine_side=9*side, intermediate_side=3*side, mass='-1/2592',
                symmetry_representatives=dict(counts), observations=list(best.values()))


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--final-side',type=int,default=16)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    result=run(args.final_side,(0,1,4,16,64))
    args.output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
