"""Test the sampled FFT operator and path sampler by independent cell and wave calculations."""
from itertools import product

import numpy as np

from flat_gap import CELL, adjoint_mean, first_hermitian, path_counts
from sample_gap import first_symbols, realization, site_indices, transports


def check_thermal_operator():
    side = 4
    sites = site_indices(side)
    length = 3*side
    mass = -1/2592
    symbols = first_symbols(side, mass)
    rng = np.random.default_rng(9281)
    # The dense 3x3 block action is computed in real space at each center.
    q = transports(rng, 4, side**4)
    op = realization(q, sites, symbols)
    coords = np.moveaxis(np.indices((length,)*4), 0, -1)
    for color, mode in product(range(3), ((0, 0, 0, 0), (3, 4, -2, -5))):
        p = 2*np.pi*np.asarray(mode, dtype=float)/length
        if color == 2:
            p[3] += np.pi/length
        field = np.zeros((length**4, 3))
        field[:, color] = np.cos(coords@p + 0.19).ravel()
        blocked = np.zeros((len(q), 3))
        for site in range(81):
            blocked += (q[:, site] @ field[sites[:, site], :, None])[:, :, 0]
        expected = first_hermitian(p, mass)*field
        for site in range(81):
            expected[sites[:, site]] += (q[:, site].transpose(0,2,1) @ blocked[..., None])[:, :, 0]
        assert np.max(np.abs(op.matvec(field.ravel()) - expected.ravel())) < 3e-13
    print("Six periodic and antiperiodic waves passed the direct real-space Gram check.")


def check_cell_moments():
    coeff = path_counts()
    index = {tuple(v): i for i, v in enumerate(CELL)}
    # Paths in the last pair can separate and then rejoin.
    endpoints = [((0,0,0,0),(1,0,0,0)), ((1,1,0,0),(1,1,0,0)),
                 ((1,1,1,1),(1,1,0,1)), ((1,1,1,1),(1,1,1,1))]
    for z in (0, 4, 16):
        exact = np.polynomial.polynomial.polyval(adjoint_mean(z), coeff)
        q = transports(np.random.default_rng(1357+z), z, 4096)
        for left, right in endpoints:
            i, j = index[left], index[right]
            samples = np.einsum('bij,bij->b', q[:, i], q[:, j])/3
            stderr = np.std(samples, ddof=1)/np.sqrt(len(samples))
            assert abs(np.mean(samples)-exact[i,j]) < 7*stderr + 1e-14
    print("Twelve seeded path-pair moments passed their seven-standard-error checks.")


if __name__ == '__main__':
    check_thermal_operator()
    check_cell_moments()
