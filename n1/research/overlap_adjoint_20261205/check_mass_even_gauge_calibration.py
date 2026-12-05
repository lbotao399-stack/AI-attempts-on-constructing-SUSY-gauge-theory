#!/usr/bin/env python3
"""Exact finite checks for mass_even_gauge_calibration.md.

The three fixtures retain twelve Grassmann coordinates (four spinor rows
times all three adjoint color rows), in spin-then-color order. The third
color spinor is kept as an exact unit-mode spectator.
They obey the literal half-normalized Ginsparg--Wilson and charge algebra;
they are algebraic controls, not asserted SU(2) Wilson-kernel gauge fields.
All 2048 even coefficient slots per fixture are checked, including zero.
No physical large-volume or interacting conditioning claim is tested here.
"""

import json
from math import factorial
import sympy as sp


def wedge_sign(left, right):
    if left & right:
        return 0
    inversions = sum((left >> (j + 1)).bit_count()
                     for j in range(12) if right & (1 << j))
    return -1 if inversions % 2 else 1


def multiply(left, right):
    result = {}
    for left_mask, left_value in left.items():
        for right_mask, right_value in right.items():
            sign = wedge_sign(left_mask, right_mask)
            if sign:
                mask = left_mask | right_mask
                result[mask] = result.get(mask, 0) + sign * left_value * right_value
    return {mask: sp.expand(value) for mask, value in result.items()
            if sp.expand(value) != 0}


def quadratic(matrix):
    assert matrix.T == -matrix
    return {(1 << i) | (1 << j): matrix[i, j]
            for i in range(12) for j in range(i + 1, 12) if matrix[i, j] != 0}


def exponential(polynomial):
    result, power = {0: sp.Integer(1)}, {0: sp.Integer(1)}
    for order in range(1, 7):
        power = multiply(power, polynomial)
        for mask, value in power.items():
            result[mask] = result.get(mask, 0) + value / factorial(order)
    return {mask: sp.expand(value) for mask, value in result.items()}


def matrix_zero(matrix):
    return all(sp.simplify(value) == 0 for value in matrix)


def main():
    mass = sp.Symbol("m", real=True)
    charge4 = sp.Matrix([[0, -1, 0, 0], [1, 0, 0, 0],
                         [0, 0, 0, 1], [0, 0, -1, 0]])
    gamma4 = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1],
                        [1, 0, 0, 0], [0, 1, 0, 0]])
    charge = sp.kronecker_product(charge4, sp.eye(3))
    chir = sp.kronecker_product(sp.diag(1, 1, -1, -1), sp.eye(3))
    skew = sp.BlockMatrix([[sp.zeros(4), gamma4],
                           [-gamma4, sp.zeros(4)]]).as_explicit()
    active = [
        (sp.eye(8) - sp.Rational(1, 2) * skew) / sp.Rational(5, 4),
        (sp.eye(8) - sp.Rational(2, 3) * skew) / sp.Rational(13, 9),
        sp.diag(sp.zeros(4), sp.eye(4)),
    ]
    # Convert all three color spinors to the original spin-then-color order.
    # No row is removed; the spectator remains in every source coefficient.
    order = [4 * color + spin for spin in range(4) for color in range(3)]
    fixtures = [sp.diag(matrix, sp.eye(4)).extract(order, order) for matrix in active]
    orientation = exponential(quadratic(charge))[4095]
    assert orientation == -1
    report = {
        "full_matrix_algebra_controls": 0,
        "mass_polynomial_coefficients": 0,
        "complete_even_source_derivative_slots": 0,
        "complex_mass_inequalities": 0,
        "kernel_source_derivatives_retained": 0,
        "implicit_calibration_equalities": 0,
    }
    vacua = []
    for index, overlap in enumerate(fixtures):
        assert matrix_zero(charge * overlap + (charge * overlap).T)
        assert matrix_zero(overlap.T * overlap - (overlap + overlap.T) / 2)
        assert matrix_zero(chir * overlap + overlap * chir
                           - 2 * overlap * chir * overlap)
        assert matrix_zero(overlap.T - chir * overlap * chir)
        report["full_matrix_algebra_controls"] += 4
        massive = overlap + mass * (sp.eye(12) - overlap)
        # Divide by the explicitly computed Pf(C12) orientation, so p_1=1.
        # The same orientation multiplies the complete source vector.
        density = {mask: value / orientation for mask, value in
                   exponential(quadratic(charge * massive)).items()}
        vacuum = sp.factor(density[4095])
        vacua.append(vacuum)
        assert sp.simplify(vacuum * vacuum - massive.det()) == 0
        assert vacuum.subs(mass, 1) == 1
        assert vacuum.subs(mass, -mass) == vacuum
        coefficients = sp.Poly(vacuum, mass)
        for power in range(7):
            coefficient = coefficients.nth(power)
            assert coefficient >= 0
            if power % 2:
                assert coefficient == 0
            report["mass_polynomial_coefficients"] += 1
        assert sum(coefficients.all_coeffs()) == 1
        assert coefficients.nth(1) == 0
        assert coefficients.nth(0) >= 0
        marked = multiply(quadratic(charge * (sp.eye(12) - overlap)), density)
        for mask in range(4096):
            if mask.bit_count() % 2:
                assert density.get(mask, 0) == 0
                continue
            assert sp.simplify(sp.diff(density.get(mask, 0), mass)
                               - marked.get(mask, 0)) == 0
            report["complete_even_source_derivative_slots"] += 1
        for value in [sp.Rational(1, 5), sp.I / 3,
                      (sp.Integer(1) + sp.I) / 4, -sp.Rational(2, 3)]:
            difference = sp.expand(vacuum.subs(mass, value) - vacuum.subs(mass, 0))
            squared = sp.simplify(difference * sp.conjugate(difference))
            bound = sp.simplify((value * sp.conjugate(value)) ** 2
                                * (1 - vacuum.subs(mass, 0)) ** 2)
            assert bool(squared <= bound)
            report["complex_mass_inequalities"] += 1
        if index == 2:
            assert len(overlap.nullspace()) == 4
            assert vacuum == mass ** 2
            # Complementary ten-row coefficients are original two-row sources.
            # At zero mass they vanish, but one complete mass mark saturates
            # two of the four exact kernel coordinates; these terms survive.
            for mask in range(4096):
                if mask.bit_count() == 10:
                    assert density.get(mask, sp.S.Zero).subs(mass, 0) == 0
                    if sp.diff(density.get(mask, 0), mass).subs(mass, 0) != 0:
                        report["kernel_source_derivatives_retained"] += 1
            assert report["kernel_source_derivatives_retained"] > 0

    # An independently solvable two-configuration positive measure.
    # The energies are 0 and 1. Both spectator values are held fixed.
    # Holding their ratio fixes e^{-beta} p_b / p_a exactly.
    beta = sp.Symbol("beta", real=True)
    pa, pb = vacua[:2]
    beta_branch = sp.log(pb / pb.subs(mass, 0)) - sp.log(pa / pa.subs(mass, 0))
    ratio = (pa / 3 + sp.exp(-beta) * pb * sp.Rational(2, 5)) / (
        pa * sp.Rational(3, 4) + sp.exp(-beta) * pb * sp.Rational(4, 5))
    gauge_reading = sp.log(ratio)
    ratio_on_branch = ratio.subs(sp.exp(-beta),
                                pb.subs(mass, 0) * pa / (pa.subs(mass, 0) * pb))
    assert sp.simplify(ratio_on_branch - ratio.subs({mass: 0, beta: 0})) == 0
    assert sp.diff(beta_branch, mass).subs(mass, 0) == 0
    assert sp.diff(beta_branch, mass, 3).subs(mass, 0) == 0
    gauge_beta = sp.diff(gauge_reading, beta).subs({mass: 0, beta: 0})
    assert gauge_beta != 0
    gauge_mm = sp.diff(gauge_reading, mass, 2).subs({mass: 0, beta: 0})
    assert sp.simplify(sp.diff(beta_branch, mass, 2).subs(mass, 0)
                       + gauge_mm / gauge_beta) == 0
    report["implicit_calibration_equalities"] += 5

    # Exact odd analytic reading; the cubic mixed-coupling correction is tested
    # against substitution into the solved branch, not a numerical difference.
    odd_reading = mass * (1 + beta + beta ** 2) + mass ** 3 * (2 + 3 * beta)
    branch_reading = odd_reading.subs(beta, beta_branch)
    assert sp.diff(branch_reading, mass).subs(mass, 0) == 1
    expected_third = (
        sp.diff(odd_reading, mass, 3)
        - 3 * gauge_mm / gauge_beta * sp.diff(odd_reading, beta, mass)
    ).subs({mass: 0, beta: 0})
    assert sp.simplify(sp.diff(branch_reading, mass, 3).subs(mass, 0)
                       - expected_third) == 0
    report["implicit_calibration_equalities"] += 2
    report["vacuum_polynomials"] = [str(value) for value in vacua]
    report["gauge_response_at_anchor"] = str(gauge_beta)
    report["fixed_gauge_coupling_second_mass_derivative"] = str(
        sp.diff(beta_branch, mass, 2).subs(mass, 0))
    report["status"] = "passed_exact_finite_algebra_only"
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
