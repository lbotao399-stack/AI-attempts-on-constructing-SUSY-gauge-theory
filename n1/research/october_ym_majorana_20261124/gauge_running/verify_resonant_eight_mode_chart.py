"""Exact normalized eight-variable Berezin transform at every external degree."""

from itertools import combinations

import sympy as sp

from pathlib import Path
from runpy import run_path

pfaffian = run_path(str(Path(__file__).with_name("verify_flat_thermal_resonances.py")))["pfaffian"]


def add(*terms):
    result = {}
    for term in terms:
        for mask, coefficient in term.items():
            result[mask] = result.get(mask, 0) + coefficient
    return {mask: value for mask, value in result.items() if value != 0}


def scale(polynomial, scalar):
    return {mask: scalar * coefficient for mask, coefficient in polynomial.items() if scalar != 0}


def product_sign(left, right):
    swaps = sum((right & (bit - 1)).bit_count() for bit in (1 << i for i in range(8)) if left & bit)
    return (-1)**swaps


def wedge(first, second):
    result = {}
    for left, one in first.items():
        for right, two in second.items():
            if not left & right:
                mask = left | right
                result[mask] = result.get(mask, 0) + product_sign(left, right) * one * two
    return {mask: sp.expand(value) for mask, value in result.items() if sp.expand(value) != 0}


def exterior_exp(polynomial):
    result, power = {0: sp.Integer(1)}, {0: sp.Integer(1)}
    for k in range(1, 5):
        power = scale(wedge(power, polynomial), sp.Rational(1, k))
        result = add(result, power)
    return result


def quadratic(skew):
    assert skew == -skew.T
    return {(1 << i) | (1 << j): skew[i, j] for i, j in combinations(range(8), 2) if skew[i, j]}


def fourier(polynomial, charge):
    # The selected charge basis is a phase-permutation matrix. Its minors
    # map an internal complement to exactly one external monomial.
    determinant_factor = pfaffian(-charge)
    column_rows = [[row for row in range(8) if charge[row, col]] for col in range(8)]
    assert all(len(rows) == 1 for rows in column_rows)
    output = {}
    for mask, coefficient in polynomial.items():
        complement = 255 ^ mask
        cols = [i for i in range(8) if (1 << i) & complement]
        rows = sorted(column_rows[i][0] for i in cols)
        external = sum(1 << i for i in rows)
        degree = len(rows)
        pull = charge.extract(rows, cols).det() if rows else 1
        sign = (-1)**(degree * (degree-1) // 2) * product_sign(complement, mask)
        output[external] = coefficient * sign * pull / determinant_factor
    return output


def verify():
    x, y, z = sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)
    gammas = [sp.kronecker_product(x, direction) for direction in (x, y, z)]
    gammas.append(sp.kronecker_product(y, sp.eye(2)))
    charge = sp.kronecker_product(gammas[0] * gammas[2], sp.eye(2))
    spin_rotation = sp.Matrix([[0, -1], [1, 0]])
    X = quadratic(charge)
    directions = [quadratic(charge * sp.kronecker_product(g, spin_rotation)) for g in gammas]
    squares = add(*(wedge(direction, direction) for direction in directions))
    X2 = wedge(X, X)
    X3 = wedge(X2, X)
    X4 = wedge(X3, X)
    for s in map(sp.Integer, range(-2, 3)):
        for nu in (sp.Integer(0), sp.Rational(1, 3), sp.Integer(2)):
            kernel = exterior_exp(add(scale(X, -s), scale(squares, nu / 2)))
            expected = add({0: s**4 + 8*nu*s**2 + 24*nu**2}, scale(X, s*(s**2 + 4*nu)),
                           scale(X2, s**2/2), scale(squares, nu/2), scale(X3, s/6), scale(X4, sp.Rational(1, 24)))
            obtained = fourier(kernel, charge)
            assert all(sp.expand(obtained.get(mask, 0) - expected.get(mask, 0)) == 0 for mask in range(256))
    print("PASS: 3,840 exact exterior coefficient comparisons in the normalized eight-mode transform, all degrees including saturation and zero mass.")


if __name__ == "__main__":
    verify()
