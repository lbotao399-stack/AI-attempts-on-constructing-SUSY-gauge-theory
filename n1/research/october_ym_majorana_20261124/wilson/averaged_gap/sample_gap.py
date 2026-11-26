"""Independent October transition draws on the flat thermal input of PR 167."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from flat_gap import CELL, first_hermitian


def rotations(rng, z, count):
    # Radial Haar density of the scalar quaternion component w is
    # proportional to sqrt(1-w*w); tilt it by exp(z*w).
    v = np.empty((count, 4))
    filled = 0
    while filled < count:
        batch = count - filled
        if z < 1:
            proposals = rng.standard_normal((batch, 4))
            proposals /= np.linalg.norm(proposals, axis=1)[:, None]
            accepted = proposals[rng.random(batch) < np.exp(z*(proposals[:, 0]-1))]
        else:
            # x=1-w has density proportional to x^(1/2) exp(-zx) sqrt(2-x).
            x = rng.gamma(1.5, 1/z, size=batch)
            x = x[rng.random(batch)**2 < 1-x/2]
            directions = rng.standard_normal((len(x), 3))
            directions /= np.linalg.norm(directions, axis=1)[:, None]
            accepted = np.column_stack((1-x, directions*np.sqrt(x*(2-x))[:, None]))
        v[filled:filled+len(accepted)] = accepted
        filled += len(accepted)
    a, b, c, d = v.T
    return np.stack((1-2*(c*c+d*d), 2*(b*c-a*d), 2*(b*d+a*c),
                     2*(b*c+a*d), 1-2*(b*b+d*d), 2*(c*d-a*b),
                     2*(b*d-a*c), 2*(c*d+a*b), 1-2*(b*b+c*c)), axis=-1).reshape(-1, 3, 3)


def transports(rng, z, cells):
    # Orient 216 links outward. Inversion leaves their central law invariant.
    # Disjoint centered cells use disjoint links. Outside links integrate to one.
    q = np.zeros((cells, 81, 3, 3))
    by_site = {tuple(x): i for i, x in enumerate(CELL)}
    q[:, by_site[(0,)*4]] = np.eye(3)
    # Pin the within-shell visitation order used for the published seeded draws.
    # NumPy quicksort breaks equal-depth ties differently across CPU builds.
    for idx in (
        40, 49, 43, 41, 39, 37, 31, 13, 67, 38, 42, 48,
        4, 76, 36, 50, 34, 66, 32, 30, 52, 28, 46, 70,
        44, 16, 22, 10, 58, 12, 64, 68, 14, 47, 65, 1,
        55, 57, 61, 51, 69, 59, 53, 63, 71, 9, 73, 11,
        7, 15, 17, 75, 19, 21, 23, 45, 33, 27, 29, 77,
        35, 5, 79, 3, 25, 72, 74, 78, 0, 60, 56, 54,
        26, 24, 20, 18, 8, 6, 2, 62, 80,
    ):
        end = CELL[idx]
        active = np.flatnonzero(end)
        for axis in active:
            parent = end.copy()
            parent[axis] = 0
            step = rotations(rng, z, cells)
            q[:, idx] += np.einsum('bik,bkj->bij', q[:, by_site[tuple(parent)]], step)
        if len(active):
            q[:, idx] /= len(active)
    return q / 9


def site_indices(side):
    # Array origin is the lower corner of a centered cell. Keep the thermal seam
    # between cells and the original holonomy on that seam.
    groups = np.moveaxis(np.indices((side,)*4), 0, -1).reshape(-1, 4)
    return np.ravel_multi_index((3*groups[:, None, :]+CELL+1).transpose(2, 0, 1),
                                (3*side,)*4)


def first_symbols(side, mass):
    length = 3*side
    grid = 2*np.pi*np.fft.fftfreq(length)
    indices = np.moveaxis(np.indices((length,)*4), 0, -1).reshape(-1, 4)
    values = np.empty((len(indices), 2))
    for begin in range(0, len(indices), 2048):
        p = grid[indices[begin:begin+2048]]
        values[begin:begin+len(p), 0] = first_hermitian(p, mass)
        p[:, 3] += np.pi/length
        values[begin:begin+len(p), 1] = first_hermitian(p, mass)
    return values.reshape((length,)*4 + (2,))


def realization_action(q, sites, symbols, fftn, ifftn):
    length = symbols.shape[0]
    twist = np.exp(-1j*np.pi*np.arange(length)/length)
    axes = tuple(range(4))

    def apply(vector):
        field = vector.reshape((length,)*4 + (3,))
        lifted = np.empty_like(field)
        charged = fftn(field[..., :2], axes=axes)
        lifted[..., :2] = ifftn(charged*symbols[..., :1], axes=axes).real
        neutral = fftn(twist*field[..., 2], axes=axes)
        lifted[..., 2] = (twist.conj()*ifftn(neutral*symbols[..., 1], axes=axes)).real
        cell_in = field.reshape(-1, 3)[sites]
        blocked = np.einsum('bxij,bxj->bi', q, cell_in)
        lifted.reshape(-1, 3)[sites] += np.einsum('bxij,bi->bxj', q, blocked)
        return lifted.reshape(-1)

    return apply


def realization(q, sites, symbols):
    from scipy.fft import fftn, ifftn
    from scipy.sparse.linalg import LinearOperator

    size = 3*symbols.shape[0]**4
    return LinearOperator((size, size), matvec=realization_action(q, sites, symbols, fftn, ifftn),
                          dtype=np.float64)


def pilot(side, mass, z, samples, seed, tol):
    from scipy.sparse.linalg import eigsh
    if side < 4 or side % 4 or samples < 1 or z < 0 or not np.isfinite(z):
        raise ValueError("Invalid geometry, draw count or noise parameter")
    if not 0 < tol < 1:
        raise ValueError("Expected eigensolver tolerance between zero and one")
    sites = site_indices(side)
    symbols = first_symbols(side, mass)
    rng = np.random.default_rng(seed)
    rows = []
    for sample in range(samples):
        q = transports(rng, z, len(sites))
        op = realization(q, sites, symbols)
        start = rng.standard_normal(op.shape[0])
        eigen, vector = eigsh(op, k=1, which='SA', v0=start, tol=tol, maxiter=4000)
        residual = np.linalg.norm(op @ vector[:, 0] - eigen[0]*vector[:, 0])
        rayleigh = np.sum(np.sum(q[:, :, :, 0], axis=1)**2) / sites.size
        rows.append(dict(draw=sample, gap=float(eigen[0]), eigenpair_residual=float(residual),
                         charged_constant_rayleigh=float(3*mass/(1+mass)+rayleigh)))
    return dict(quantity="sampled minimum of Re L2 before averaging at fixed flat fine U",
                fine_side=9*side, intermediate_side=3*side, final_side=side, mass=mass,
                beta_times_penalty=z, seed=seed, samples=samples, eigensolver_tolerance=tol,
                observations=rows)


if __name__ == '__main__':
    from scipy.fft import set_workers
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--final-side', type=int, default=4)
    args.add_argument('--mass', type=Fraction, default=Fraction(-1, 2592))
    args.add_argument('--coupling', type=float, required=True)
    args.add_argument('--samples', type=int, default=1)
    args.add_argument('--seed', type=int, required=True)
    args.add_argument('--tol', type=float, default=1e-8)
    args.add_argument('--fft-workers', type=int, default=1)
    args.add_argument('--output', type=Path, required=True)
    a = args.parse_args()
    if a.fft_workers < 1:
        args.error("--fft-workers must be positive")
    with set_workers(a.fft_workers):
        result = pilot(a.final_side, float(a.mass), a.coupling, a.samples, a.seed, a.tol)
    a.output.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n')
