"""Exact free Wilson/Majorana log-mass Hessian on two finite all-AP shapes."""

from fractions import Fraction as F
from itertools import product
from math import prod


def shifted_momenta(period):
    # Each signed ordinate stands for sign * sqrt(sin_squared).
    if period == 2:
        return [0, 0], [1, -1], F(1)
    if period == 3:
        return [F(1, 2), -1, F(1, 2)], [1, 0, -1], F(3, 4)
    raise ValueError(period)


def symbol(shape, m):
    axes = [shifted_momenta(n) for n in shape]
    grid = list(product(*(range(n) for n in shape)))
    sample = {}
    for p in grid:
        mass = m + sum(1 - axes[j][0][k] for j, k in enumerate(p))
        signs = tuple(axes[j][1][k] for j, k in enumerate(p))
        denominator = mass**2 + sum(t*t*axes[j][2] for j, t in enumerate(signs))
        sample[p] = (mass, signs, denominator)
    x = 1 + m
    size = prod(shape)
    contact = 6 * x * sum(M / L for M, _, L in sample.values()) / size
    result = {}
    for q in grid:
        bubble = F(0)
        for p in grid:
            pp = tuple((i + j) % n for i, j, n in zip(p, q, shape))
            M, sig, L = sample[p]
            Mp, sigp, Lp = sample[pp]
            dot = sum(axes[j][2] * sig[j] * sigp[j] for j in range(4))
            bubble += (M*Mp - dot)/(L*Lp)
        result[q] = contact - 6*x*x*bubble/size
    return result, contact


for shape in [(3, 3, 3, 3), (3, 3, 3, 2)]:
    result, contact = symbol(shape, F(-1, 2592))
    assert min(result.values()) > 0
    comparisons = 0
    for q, value in result.items():
        for j in range(4):
            qzero = q[:j] + (0,) + q[j+1:]
            assert value <= result[qzero]
            comparisons += 1
    assert max(result.values()) == result[(0, 0, 0, 0)]
    print(f"PASS {shape}, {comparisons} coordinate inequalities, "
          f"F(0)={float(max(result.values())):.9f}, "
          f"log-mass coordinate contact={float(contact):.9f}")
