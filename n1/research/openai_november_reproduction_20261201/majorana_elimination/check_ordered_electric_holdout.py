"""Bound the ordered Ward coefficient and evaluate the original finite Fourier sum."""
from itertools import combinations_with_replacement
from math import expm1, factorial
from pathlib import Path
import sys

import numpy as np
import sympy as sp
from mpmath import iv

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'wilson_compact_ward_root'))
from verify_ward import clover_gram, grid_orbits, trace_tensor


def coefficient():
    iv.dps = 42
    weight, moment = iv.mpf(0), iv.mpf(0)
    for i, j, k in combinations_with_replacement(range(17), 3):
        if k == 0:
            continue
        coordinates = (i, j, k)
        multiplicity = 6 * 2**sum(n != 0 for n in coordinates)
        for n in set(coordinates):
            multiplicity //= factorial(coordinates.count(n))
        q = 2 * iv.pi * iv.sqrt(sum(n*n for n in coordinates))
        w = q * (iv.exp(-2*q/3) + iv.exp(-4*q/3)) / (2*(1-iv.exp(-2*q)))
        L = (q**4 + (2*iv.pi)**4 * sum(n**4 for n in coordinates)) / 8
        weight += multiplicity*w
        moment += multiplicity*w*L
    # For max coordinate k >= 17 the successive shell majorants decrease by 1/25.
    tail = iv.mpf([0, 572]) * 25 / (24*50**17)
    weight += tail * 17**3
    moment += tail * 11**4 * 17**7 / 4
    value = 72 * moment / (9 + 24*weight)
    assert value > iv.mpf('2306.84407') and value < iv.mpf('2306.84409')
    return value


def finite_rows(period, bare_mass, tensor):
    """Discrete Fourier transform at real momenta, including the harmonic clover."""
    momenta, weights = grid_orbits(period)
    boson = 2*np.pi*np.arange(period)/period
    fermion = 2*np.pi*(np.arange(period)+0.5)/period
    t = period//3
    layers = np.array([t-1, t, t+1])
    periodic = np.exp(1j*np.outer(layers, boson))/period
    thermal = np.exp(1j*np.outer(layers, fermion))/period
    summed = np.zeros((3, 5, 6, 6), dtype=complex)
    for orbit, (spatial, count) in enumerate(zip(momenta, weights, strict=True)):
        defects = 2*np.sin(spatial/2)**2
        kinetic = 2*defects.sum() + 4*np.sin(boson/2)**2
        if orbit == 0:
            kinetic[0] = 1  # The curl vanishes at zero; restore its harmonic covariance below.
        gram = clover_gram(boson, np.broadcast_to(spatial, (period, 3)))
        curvature = 3*np.einsum('ut,tij,t->uij', periodic, gram, 1/kinetic)
        if orbit == 0:
            curvature += np.eye(6)/period
        b = 1 + bare_mass + defects.sum()
        sine = np.sin(spatial)
        norm = (b-1)**2 + sine@sine + 4*b*np.sin(fermion/2)**2
        blocks = np.column_stack((b-np.cos(fermion), -1j*np.sin(fermion),
                                  np.broadcast_to(1j*sine, (period, 3))))
        inverse = thermal @ (blocks/norm[:, None])
        summed += count*np.einsum('uc,uij->ucij', inverse, curvature)
    values = period*np.einsum('okpcij,ucij->uokp', tensor, summed)
    assert np.abs(values.imag).max() < 1e-8
    values = values.real
    current = values[1, :, 0]
    mixing, divergence = (period*(values[2]-values[0])/2)[:, 1:].transpose(1, 0, 2)
    full = np.stack((current.sum(axis=0), mixing.sum(axis=0)), axis=1)
    mass, A = np.linalg.solve(full, -divergence.sum(axis=0))
    residual = divergence[:, 1] + A*mixing[:, 1] + mass*current[:, 1]
    assert abs(residual.sum()) < 1e-7
    return float(mass), float(A), float(residual[0])


if __name__ == '__main__':
    print('3 beta_chi:', coefficient())
    a, w, squares = sp.symbols('a w squares', nonzero=True)
    b = a+w
    twice_mass_cosh = a+1/a
    twice_b_cosh = b*b+1+2*w-squares
    defect = b*(twice_mass_cosh+2*w)-twice_b_cosh
    assert sp.expand(defect-w*(twice_mass_cosh-2)-w*w-squares) == 0
    tensor = trace_tensor()
    # Magnetic spectator, T0 sink, temporal-gamma trace, all five propagator components.
    assert not tensor[1, 1, 1].any()
    for zeta in (-100, 0, 100):
        readings = [n**3 * finite_rows(n, zeta/n**4, tensor)[2] for n in (12, 24, 36)]
        assert readings[0] < 0 < readings[1] < readings[2] < 2307
        print('zeta', zeta, 'N=12,24,36', readings)
    for n in (24, 36, 48):
        z = 1/128
        bare_mass = expm1(z/n)
        assert bare_mass < 1/2592
        mass, mixing, electric = finite_rows(n, bare_mass, tensor)
        print('z=1/128', n, 'N^2 times errors', n*n*(mass-z), n*n*mixing, n*n*electric)
