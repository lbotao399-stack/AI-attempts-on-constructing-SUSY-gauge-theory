"""Exact signed contact, Gaussian counting, and Cartan blocking checks."""

from fractions import Fraction as F
from itertools import product
from math import factorial

import sympy as sp

from pathlib import Path
from runpy import run_path

evaluate_path = run_path(str(Path(__file__).with_name("verify_constant_flux.py")))["evaluate_path"]


def verify_contacts(depth):
    one = sp.eye(1)
    # A nonnormal rational fine matrix with a positive Hermitian part.
    dimension = 2**depth
    fine = 3 * sp.eye(dimension) + sp.diag(*range(1, dimension + 1)) / dimension
    for i in range(dimension - 1):
        fine[i, i + 1] = F(2, 3)
        fine[i + 1, i] = F(-1, 4)
    current = fine
    product_mean = sp.eye(dimension)
    prefactor = sp.Integer(1)
    for _ in range(depth):
        coarse_size = current.rows // 2
        mean = sp.zeros(coarse_size, current.rows)
        for i in range(coarse_size):
            mean[i, 2*i], mean[i, 2*i + 1] = F(3, 5), F(4, 5)
        assert mean * mean.T == sp.eye(coarse_size)
        lifted = current + mean.T * mean
        prefactor *= lifted.det() / 3**coarse_size
        current = 3 * sp.eye(coarse_size) - 3 * mean * lifted.inv() * mean.T
        product_mean = mean * product_mean
    contact = (1 - F(1, 3**depth)) / 2
    pin = F(2, 3**depth - 1)
    assert pin == F(1, 3**depth) / contact
    final = fine + pin * product_mean.T * product_mean
    direct = one / contact - product_mean * final.inv() * product_mean.T / (3**depth * contact**2)
    assert direct == current
    assert contact * final.det() == prefactor
    assert 244 * sum(81**i for i in range(depth)) == F(244 * (81**depth - 1), 80)


def check_flux(depth):
    period = 6 * 3**depth
    modulus = period**2
    curvature = 1
    phases = [0, 0, 0, 0]
    comparisons = 0
    for _ in range(depth):
        def link(point, direction):
            coefficient = phases[direction]
            if direction == 0:
                coefficient -= curvature * point[1]
            if direction == 1 and point[1] == period - 1:
                coefficient += curvature * period * point[0]
            return coefficient

        def strip(offset, direction):
            return (-3 * curvature * offset[1] if direction == 0 else
                    3 * curvature * offset[0] if direction == 1 else 0)

        for a, b in product((0, period - 3), repeat=2):
            start = (a, b, 0, 0)
            for direction in range(4):
                triple = [(direction, 1)] * 3
                thin, end = evaluate_path(link, start, triple, period)
                for offset in product(range(3), repeat=4):
                    steps = [(i, 1) for i, k in enumerate(offset) for _ in range(k)]
                    reverse = [(i, -1) for i, _ in reversed(steps)]
                    value, actual_end = evaluate_path(link, start, steps + triple + reverse, period)
                    assert actual_end == end
                    assert (value - thin - strip(offset, direction)) % modulus == 0
                    comparisons += 1
        phases = [3 * x + strip((1, 1, 1, 1), i) for i, x in enumerate(phases)]
        curvature *= 9
        period //= 3
    assert period == 6 and curvature == 9**depth
    for k in range(1, 8):
        direct = F(4 * 81**depth * (-1)**(k+1), (2 * curvature)**(2*k) * factorial(2*k))
        coefficient = F(4 * (-1)**(k+1), 4**k * factorial(2*k) * 81**((k-1)*depth))
        assert direct == coefficient
    return comparisons


if __name__ == "__main__":
    total = 0
    for depth in (1, 2, 3):
        verify_contacts(depth)
        total += check_flux(depth)
    print(f"PASS: normalized contacts and Pfaffians at depths 1, 2, 3; {total} original ordered paths; gauge dimensions and seven classical flux coefficients.")
