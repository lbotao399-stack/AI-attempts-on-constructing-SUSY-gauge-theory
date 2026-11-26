"""Two-pass Lanczos for a single October draw on a NumPy-only compute node."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import time

import numpy as np

from a8_fourier import fourier_transforms
from sample_gap import first_symbols, realization_action, site_indices, transports


def recurrence(apply, vector, previous, offdiag):
    residual = apply(vector)
    if previous is not None:
        residual -= offdiag * previous
    diag = float(np.einsum('i,i->', vector, residual))
    residual -= diag * vector
    size = float(np.linalg.norm(residual))
    return residual, diag, size


def lowest(apply, start, tol, limit):
    """Use the actual Rayleigh residual to verify the reconstructed Ritz vector."""
    start /= np.linalg.norm(start)
    previous = None
    vector = start
    diagonal, offdiagonal = [], []
    beta = 0.0
    for step in range(1, limit+1):
        residual, alpha, beta = recurrence(apply, vector, previous, beta)
        diagonal.append(alpha)
        if step % 8 == 0 or step == limit or beta == 0:
            tri = np.diag(diagonal) + np.diag(offdiagonal, 1) + np.diag(offdiagonal, -1)
            eigen, vectors = np.linalg.eigh(tri)
            weights = vectors[:, 0]
            estimate = abs(beta * weights[-1])
            print(f"{step} matvecs, lowest Ritz value {eigen[0]:.12g}, tail residual {estimate:.4g}",
                  flush=True)
            if estimate <= tol/4 or beta == 0:
                break
        if step == limit:
            raise ArithmeticError("Lanczos iteration limit reached")
        offdiagonal.append(beta)
        previous, vector = vector, residual/beta
    # Repeat the same three-term recurrence. No volume-by-iteration basis is stored.
    previous, vector = None, start
    trial = weights[0]*start
    for i in range(len(diagonal)-1):
        residual = apply(vector)
        if i:
            residual -= offdiagonal[i-1]*previous
        residual -= diagonal[i]*vector
        previous, vector = vector, residual/offdiagonal[i]
        trial += weights[i+1]*vector
    trial /= np.linalg.norm(trial)
    image = apply(trial)
    value = float(np.einsum('i,i->', trial, image))
    residual = float(np.linalg.norm(image - value*trial))
    if not np.isfinite(residual) or residual > tol:
        raise ArithmeticError(f"Direct Rayleigh residual {residual} exceeds {tol}")
    return value, residual, len(diagonal)


def run(side, mass, z, seed, tol, limit, fft_workers=1):
    if side < 4 or side % 4 or not np.isfinite(z) or z < 0 or not 0 < tol < 1 or limit < 2:
        raise ValueError("Invalid pilot parameters")
    begin = time.monotonic()
    sites = site_indices(side)
    symbols = first_symbols(side, mass)
    rng = np.random.default_rng(seed)
    q = transports(rng, z, side**4)
    start = rng.standard_normal(3*(3*side)**4)
    with fourier_transforms(fft_workers) as transforms:
        apply = realization_action(q, sites, symbols, *transforms)
        value, residual, steps = lowest(apply, start, tol, limit)
    constant = 3*mass/(1+mass) + np.sum(np.sum(q[:, :, :, 0], axis=1)**2)/sites.size
    if value > constant + tol or value < 3*mass/(1+mass) - tol:
        raise ArithmeticError("Rayleigh bound failed")
    return dict(quantity="sampled minimum of Re L2 before averaging at fixed flat fine U",
                method="two-pass Lanczos with direct Rayleigh residual", fine_side=9*side,
                intermediate_side=3*side, final_side=side, mass=mass, beta_times_penalty=z,
                numpy=np.__version__, seed=seed, samples=1, eigensolver_tolerance=tol,
                lanczos_steps=steps, elapsed_seconds=time.monotonic()-begin,
                observations=[dict(draw=0, gap=value, eigenpair_residual=residual,
                                   charged_constant_rayleigh=float(constant))])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--final-side', required=True, type=int)
    parser.add_argument('--coupling', required=True, type=float)
    parser.add_argument('--mass', type=Fraction, default=Fraction(-1,2592))
    parser.add_argument('--seed', required=True, type=int)
    parser.add_argument('--tol', type=float, default=1e-8)
    parser.add_argument('--max-steps', type=int, default=512)
    parser.add_argument('--fft-workers', type=int, default=1)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    result = run(args.final_side, float(args.mass), args.coupling, args.seed, args.tol, args.max_steps, args.fft_workers)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False)+'\n')
