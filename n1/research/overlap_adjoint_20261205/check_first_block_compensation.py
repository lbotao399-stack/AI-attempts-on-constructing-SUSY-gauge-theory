#!/usr/bin/env python3
"""Exact finite checks for first_block_compensated_vacuum.md.

Both fixtures keep four spins, three colours and four fine sites, with
two complete coarse sites. They check the full Pfaffian algebra, not a
claim that these small matrices come from the original Wilson gauge
field. No gauge-integral estimate is inferred from this replay.
"""

import importlib.util
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "local_mass_controls", HERE / "check_local_mass_spurion.py")
local_mass_controls = importlib.util.module_from_spec(spec)
spec.loader.exec_module(local_mass_controls)


def pfaffian(matrix):
    """Exact elimination, including rational-expression skew equality."""
    matrix = sp.MutableDenseMatrix(matrix).applyfunc(sp.cancel)
    assert matrix.rows == matrix.cols and matrix.rows % 2 == 0
    assert (matrix + matrix.T).applyfunc(sp.cancel) == sp.zeros(matrix.rows)
    value = sp.Integer(1)
    for first in range(0, matrix.rows, 2):
        pivot_index = next((j for j in range(first + 1, matrix.rows)
                            if matrix[first, j] != 0), None)
        if pivot_index is None:
            return sp.Integer(0)
        if pivot_index != first + 1:
            matrix.row_swap(first + 1, pivot_index)
            matrix.col_swap(first + 1, pivot_index)
            value = -value
        pivot = matrix[first, first + 1]
        value *= pivot
        for i in range(first + 2, matrix.rows):
            for j in range(i + 1, matrix.rows):
                matrix[i, j] = sp.cancel(matrix[i, j]
                    + (matrix[first + 1, i] * matrix[first, j]
                       - matrix[first, i] * matrix[first + 1, j]) / pivot)
                matrix[j, i] = -matrix[i, j]
    return sp.cancel(value)


def main():
    report = {"full_spin_colour_factorizations": 0,
              "noncommuting_order_controls": 0,
              "paired_log_coefficients": 0,
              "compensated_coefficients": 0,
              "full_source_normalizations": 0,
              "singular_input_controls": 0,
              "exact_domain_constants": 0}
    mass = sp.Symbol("m", real=True)
    single_q = sp.kronecker_product(sp.eye(4), sp.Matrix([[1, 0]]), sp.eye(3))
    q = sp.diag(single_q, single_q)
    assert q * q.T == sp.eye(24)

    for singular in (False, True):
        single_operator, single_charge = local_mass_controls.fixture(3, singular)
        operator = sp.diag(single_operator, single_operator)
        charge = sp.diag(single_charge, single_charge)
        coarse_charge = q * charge * q.T
        assert q * charge.inv() * q.T == coarse_charge.inv()
        assert pfaffian(charge) == 1
        assert pfaffian(coarse_charge) == 1
        physical = mass * sp.eye(48) + (1 - mass) * operator
        lifted = physical + q.T * q
        inverse = lifted.inv().applyfunc(sp.cancel)
        coarse = (sp.eye(24) - q * inverse * q.T).applyfunc(sp.cancel)
        physical_pf = pfaffian(charge * physical)
        lifted_pf = pfaffian(charge * lifted)
        coarse_pf = pfaffian(coarse_charge * coarse)
        assert sp.cancel(physical_pf - lifted_pf * coarse_pf) == 0
        assert sp.cancel(physical_pf.subs(mass, -mass) - physical_pf) == 0
        report["full_spin_colour_factorizations"] += 2

        # The literal width-three normalization is preserved even though
        # this algebra fixture uses four fine sites and two coarse sites.
        scaled_coarse_pf = pfaffian(3 * coarse_charge * coarse)
        assert sp.cancel(scaled_coarse_pf - 3 ** 12 * coarse_pf) == 0
        assert sp.cancel(lifted_pf * scaled_coarse_pf / 3 ** 12 - physical_pf) == 0
        report["full_source_normalizations"] += 2

        inverse_zero = inverse.subs(mass, 0)
        response = inverse_zero * (sp.eye(48) - operator)
        assert (response - (sp.eye(48) - operator) * inverse_zero).applyfunc(
            sp.cancel) != sp.zeros(48)
        assert sp.cancel(lifted_pf.subs(mass, 0)) > 0
        report["noncommuting_order_controls"] += 2

        # Differentiate the even logarithm without choosing a square root
        # of a determinant or expanding the full field into fewer modes.
        derivative = sp.diff(lifted_pf, mass) / lifted_pf
        paired_derivative = sp.cancel(
            (derivative - derivative.subs(mass, -mass)) / 2)
        coefficients = sp.Poly(sp.series(paired_derivative, mass, 0, 12)
                               .removeO(), mass)
        power = sp.eye(48)
        for n in range(1, 7):
            power = (power * response * response).applyfunc(sp.cancel)
            trace = sp.trace(power)
            assert sp.cancel(coefficients.coeff_monomial(mass ** (2 * n - 1))
                             + trace / 2) == 0
            report["paired_log_coefficients"] += 1
            weight = 3 - 3 * 2 ** n + 3 ** n
            actual = coefficients.coeff_monomial(mass ** (2 * n - 1))
            actual *= weight / sp.Integer(2 * n)
            assert sp.cancel(actual + weight * trace / (4 * n)) == 0
            if n <= 2:
                assert actual == 0
            else:
                assert 0 <= weight <= 3 ** n
            report["compensated_coefficients"] += 1

        # All six factors are evaluated on the same fixture, including
        # both negative masses and the original singular zero-mass case.
        for squared_multiplier in (1, 2, 3):
            for sign in (-1, 1):
                value = sign * sp.sqrt(squared_multiplier) / 1000
                fine_value = sp.simplify(physical_pf.subs(mass, value))
                lift_value = sp.simplify(lifted_pf.subs(mass, value))
                coarse_value = sp.simplify(coarse_pf.subs(mass, value))
                assert fine_value > 0 and lift_value > 0 and coarse_value > 0
                assert sp.simplify(fine_value - lift_value * coarse_value) == 0
                report["full_spin_colour_factorizations"] += 1
        if singular:
            assert physical_pf.subs(mass, 0) == 0
            assert coarse_pf.subs(mass, 0) == 0
            assert lifted_pf.subs(mass, 0) > 0
            assert operator.rank() == 24
            report["singular_input_controls"] += 4

    assert 3 - 3 * 2 + 3 == 0
    assert 3 - 3 * 2 ** 2 + 3 ** 2 == 0
    assert 3 - 3 * 2 ** 3 + 3 ** 3 == 6
    assert sp.Rational(3, 2) ** 3 > 3
    assert 3 * sp.Rational(156, 468) ** 2 == sp.Rational(1, 3)
    assert 27 / (1 - sp.Rational(1, 3)) == sp.Rational(81, 2)
    assert 156 ** 6 == 14412774445056
    assert sp.Rational(81, 2) * 156 ** 6 == 583717365024768
    assert 32 * 3 ** 2 < 468 <= 32 * 3 ** 3
    report["exact_domain_constants"] = 9
    print(json.dumps(report, indent=2))
    print("PASS: full first-block Pfaffian factorization and sixth-order cancellation")


if __name__ == "__main__":
    main()
