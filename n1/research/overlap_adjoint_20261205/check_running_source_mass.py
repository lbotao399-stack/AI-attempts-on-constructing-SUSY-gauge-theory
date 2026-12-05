"""Exact finite checks for the two-source ratio and terminal Schur mass polynomial."""
from fractions import Fraction
from itertools import product

import sympy as sp


def check_mass_kernel():
    values = [Fraction(i, 12) for i in range(13)]
    checks = 0
    for power in range(1, 8):
        x = Fraction(1, 2**power)
        for s, cap in product(values, repeat=2):
            if s > cap:
                continue
            low = x + (1 - x) * s
            high = x + (1 - x) * cap
            assert (1 - s) / low - (1 - cap) / high == (cap - s) / (low * high)
            checks += 1
    return checks


def check_dilution():
    checks = 0
    for coeffs in product(range(3), repeat=4):
        if not any(coeffs):
            continue
        least = next(j for j, value in enumerate(coeffs) if value)
        previous = None
        for step in range(1, 9):
            x = Fraction(1, 2**step)
            weights = [value * x**(2*j) for j, value in enumerate(coeffs)]
            value = sum(weights)
            ratio = sum(4**j * w for j, w in enumerate(weights)) / value
            assert previous is None or ratio <= previous
            assert ratio >= 4**least
            assert ratio >= 4 - 3 * coeffs[0] / value
            previous = ratio
            checks += 1
    return checks


def check_schur():
    identity = sp.eye(8)
    skew = sp.diag(*([sp.Matrix([[0, 1], [-1, 0]])] * 4))
    massless_block = (identity + sp.Rational(3, 4)*skew).inv()
    mixing = (3*identity).row_join(4*identity) / 5
    invisible = sp.zeros(8).row_join(identity)
    four_zeros = sp.diag(0, 0, 0, 0, 1, 1, 1, 1)
    checks = 0
    for depth, fine, rows in product(
        (1, 2), (massless_block, four_zeros, sp.zeros(8)),
        (mixing, invisible),
    ):
        # Read the true nullity on the sixteen-coordinate direct sum.
        kernel = 8 - fine.rank()
        matrix = sp.diag(fine, massless_block)
        projection = rows.T * rows
        b = sp.Integer(3)**depth
        contact = (1 - 1/b)/2
        scalar = contact + 1/b
        physical = 2/(b + 1)
        t = physical/(1 - physical)
        tilted = matrix + t*projection
        denominator = (1 - physical)**8 * tilted.det()
        if denominator:
            terminal = scalar/contact * (identity - t*rows*tilted.inv()*rows.T)
            assert terminal.T*terminal == (terminal + terminal.T)/2
            assert 8 - terminal.rank() == kernel
        for dilution in (0, sp.Rational(1, 9), sp.Rational(1, 2), 1):
            x = dilution * physical
            numerator = (1-x)**8 * (matrix + x/(1-x)*projection).det()
            if denominator:
                assert numerator == denominator * (dilution*identity+(1-dilution)*terminal).det()
            else:
                assert numerator == 0
            checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(f"{check_mass_kernel()} exact mass-response differences.")
    print(f"{check_dilution()} exact positive-source dilution ratios.")
    print(f"{check_schur()} Schur determinant ratios including detected and invisible kernels.")
