#!/usr/bin/env python3
"""Exact finite checks for the complete source-error theorem; no gauge quadrature."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import hashlib
import json
import math
import sympy as sp

ROOT = Path(__file__).resolve().parent


def canonical(x):
    return sp.expand(x)


def exact_text(x):
    return str(sp.factor(x))


def abs2(x):
    return sp.expand(x * sp.conjugate(x))


def multiply(first, second):
    out = {}
    for a, av in first.items():
        for b, bv in second.items():
            if a & b:
                continue
            inversions = sum((b & ((1 << j) - 1)).bit_count()
                             for j in range(a.bit_length()) if a & (1 << j))
            mask = a | b
            out[mask] = out.get(mask, 0) + (-1 if inversions % 2 else 1) * av * bv
    return {mask: canonical(value) for mask, value in out.items() if canonical(value) != 0}


def gaussian_polynomial(matrix):
    n = matrix.rows
    quadratic = {}
    for i in range(n):
        for j in range(i + 1, n):
            if matrix[i, j] != 0:
                quadratic[(1 << i) | (1 << j)] = -matrix[i, j]
    result = {0: sp.Integer(1)}
    power = {0: sp.Integer(1)}
    for degree in range(1, n // 2 + 1):
        power = multiply(power, quadratic)
        factorial = math.factorial(degree)
        for mask, value in power.items():
            result[mask] = result.get(mask, 0) + value / factorial
    return {mask: canonical(value) for mask, value in result.items() if canonical(value) != 0}


def row_polynomial(row):
    return {1 << j: row[j] for j in range(len(row)) if row[j] != 0}


def pfaffian(matrix):
    n = matrix.rows
    assert n == matrix.cols and n % 2 == 0 and matrix.T == -matrix
    @lru_cache(None)
    def recurse(indices):
        if not indices:
            return sp.Integer(1)
        first = indices[0]
        result = 0
        for slot in range(1, len(indices)):
            if matrix[first, indices[slot]] != 0:
                result += (-1) ** (slot + 1) * matrix[first, indices[slot]] * recurse(
                    indices[1:slot] + indices[slot + 1:])
        return canonical(result)
    return recurse(tuple(range(n)))


def bordered(matrix, row_one, row_two):
    rows = sp.Matrix([list(row_one), list(row_two)])
    return matrix.row_join(rows.T).col_join((-rows).row_join(sp.zeros(2)))


def block_skew(parameters):
    return sp.diag(*[sp.Matrix([[0, s], [-s, 0]]) for s in parameters])


def exact_unitary(n):
    vector = sp.Matrix(list(range(1, n + 1)))
    reflection = sp.eye(n) - 2 * vector * vector.T / (vector.T * vector)[0]
    phases = sp.diag(*[sp.I ** j for j in range(n)])
    result = reflection * phases
    assert result.conjugate().T * result == sp.eye(n)
    return result


def source_polynomial_checks():
    n = 8
    half = n // 2
    unitary = exact_unitary(n)
    shift = sp.zeros(n)
    for i in range(n):
        shift[i, (i + 1) % n] = 1
    other = shift * unitary
    direction = canonical_matrix(other * block_skew([1, -1, 2, -2]) * other.T)
    assert direction.T == -direction
    source_rows = [list(unitary.conjugate().T.row(i)) for i in range(4)]
    probe_rows = [list(other.conjugate().T.row(i)) for i in range(4)]
    all_cases = []
    for label, parameters in [
            ("invertible", [1, 2, 3, 4]),
            ("one_zero_pair", [0, 2, 3, 4]),
            ("two_zero_pairs", [0, 0, 3, 4])]:
        matrix = canonical_matrix(unitary * block_skew(parameters) * unitary.T)
        gaussian = gaussian_polynomial(matrix)
        top = (1 << n) - 1
        assert canonical(gaussian.get(top, 0) - pfaffian(matrix)) == 0
        insertion = {(1 << i) | (1 << j): -direction[i, j]
                     for i in range(n) for j in range(i + 1, n) if direction[i, j] != 0}
        derivative_gaussian = multiply(gaussian, insertion)
        perturbed = matrix + sp.Rational(1, 32) * direction
        perturbed_gaussian = gaussian_polynomial(perturbed)
        nonzero_sources = nonzero_derivatives = 0
        complete_values = []
        for a, b in product(range(4), repeat=2):
            source = multiply(row_polynomial(source_rows[a]), row_polynomial(probe_rows[b]))
            coefficient = multiply(gaussian, source).get(top, 0)
            assert canonical(coefficient - pfaffian(bordered(
                matrix, source_rows[a], probe_rows[b]))) == 0
            derivative = multiply(derivative_gaussian, source).get(top, 0)
            # Independent Pfaffian polynomial derivative by interpolation.
            polynomial_values = [pfaffian(bordered(matrix + k * direction,
                               source_rows[a], probe_rows[b])) for k in range(4)]
            derivative_by_interpolation = canonical(
                (-11 * polynomial_values[0] + 18 * polynomial_values[1]
                 - 9 * polynomial_values[2] + 2 * polynomial_values[3]) / 6)
            assert canonical(derivative - derivative_by_interpolation) == 0
            assert sp.simplify(abs2(coefficient)) <= 4 ** (2 * (half - 1))
            assert sp.simplify(abs2(derivative)) <= (
                (half - 1) * 2 * 4 ** (half - 2)) ** 2
            perturbed_coefficient = multiply(perturbed_gaussian, source).get(top, 0)
            difference = canonical(perturbed_coefficient - coefficient)
            bound = (half - 1) * sp.Rational(1, 16) * sp.Rational(65, 16) ** (half - 2)
            assert sp.simplify(abs2(difference)) <= bound ** 2
            nonzero_sources += int(coefficient != 0)
            nonzero_derivatives += int(derivative != 0)
            complete_values.append({
                "source_spinor": a, "probe_spinor": b,
                "coefficient": exact_text(coefficient),
                "matrix_direction_derivative": exact_text(derivative),
                "perturbed_difference": exact_text(difference)})
        all_cases.append({
            "case": label, "vacuum_pfaffian": exact_text(pfaffian(matrix)),
            "source_outputs": 16, "nonzero_source_outputs": nonzero_sources,
            "nonzero_direction_derivatives": nonzero_derivatives,
            "complete_outputs": complete_values})
    assert all_cases[1]["vacuum_pfaffian"] == "0"
    assert all_cases[1]["nonzero_source_outputs"] > 0
    assert all_cases[2]["nonzero_source_outputs"] == 0
    assert all_cases[2]["nonzero_direction_derivatives"] > 0
    return {"status": "passed", "cases": all_cases,
            "scope": "Auxiliary complete 8-variable polynomials, not physical gauge configurations."}


def canonical_matrix(matrix):
    return matrix.applyfunc(canonical)


def source_row_and_constants():
    identity = sp.eye(2)
    zero = sp.zeros(2)
    pauli = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1)]
    gamma = [zero.row_join(identity).col_join(identity.row_join(zero))]
    gamma += [zero.row_join(sp.I * s).col_join((-sp.I * s).row_join(zero)) for s in pauli]
    for i, j in product(range(4), repeat=2):
        assert gamma[i] * gamma[j] + gamma[j] * gamma[i] == (2 if i == j else 0) * sp.eye(4)
    planes = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for i, j in planes:
        assert (gamma[i] * gamma[j]).conjugate().T * gamma[i] * gamma[j] == sp.eye(4)
    for color in range(3):
        generator = -sp.I * pauli[color] / 2
        assert generator.conjugate().T * generator == sp.eye(2) / 4
    assert 4 * 12 * 12 == 576
    assert Fraction(75, 36) + Fraction(18, 5) == Fraction(341, 60) < 6
    assert Fraction(6 * 10367, 2591) < 25
    assert Fraction(8) + Fraction(1, 2592) + Fraction(2592, 2591) < 10
    assert Fraction(7776, 10367) < Fraction(4, 5)
    return {"status": "passed", "complete_clifford_dimensions": 4,
            "planes": 6, "local_row_bounds": {"chi": 12, "S0": 12, "T0": 6},
            "readout_coefficient": 576,
            "tail_coefficient_before_rounding": "341/60",
            "tail_coefficient_after_rounding": 6}


def finite_contact_checks():
    charge = block_skew([1, 1])
    hopping = sp.diag(sp.Rational(1, 3), sp.Rational(1, 3),
                      sp.Rational(-1, 4), sp.Rational(-1, 4))
    perturbation_skew = sp.Matrix([[0, 1, 2, 1], [-1, 0, 3, -1],
                                  [-2, -3, 0, 2], [-1, 1, -2, 0]]) / 20
    direction = charge.inv() * perturbation_skew
    assert hopping.T * charge == charge * hopping
    assert direction.T * charge == charge * direction
    mass, link = sp.symbols("mass link", real=True)
    a = 4 + mass
    records = []
    for depth in [1, 2, 3, 5]:
        inverse_sum = sum((hopping ** j / a ** (j + 1) for j in range(depth)), sp.zeros(4))
        assert canonical_matrix(inverse_sum * charge.inv()).T == -canonical_matrix(inverse_sum * charge.inv())
        mass_formula = -sum(((j + 1) * hopping ** j / a ** (j + 2)
                            for j in range(depth)), sp.zeros(4))
        assert canonical_matrix(inverse_sum.diff(mass) - mass_formula) == sp.zeros(4)
        log_weight = 2 * sp.log(a) - sum(sp.trace(hopping ** j) / (2 * j * a ** j)
                                        for j in range(1, depth))
        assert sp.simplify(sp.diff(log_weight, mass) - sp.trace(inverse_sum) / 2) == 0
        deformed = sum(((hopping + link * direction) ** j / a ** (j + 1)
                        for j in range(depth)), sp.zeros(4))
        link_formula = sum((sum((hopping ** k * direction * hopping ** (j - 1 - k)
                                  for k in range(j)), sp.zeros(4)) / a ** (j + 1)
                            for j in range(1, depth)), sp.zeros(4))
        assert sp.simplify(deformed.diff(link).subs(link, 0) - link_formula) == sp.zeros(4)
        log_weight_deformed = 2 * sp.log(a) - sum(sp.trace((hopping + link * direction) ** j)
                                                  / (2 * j * a ** j)
                                                  for j in range(1, depth))
        log_link_formula = -sum(sp.trace(hopping ** (j - 1) * direction) / (2 * a ** j)
                                for j in range(1, depth))
        assert sp.simplify(sp.diff(log_weight_deformed, link).subs(link, 0) - log_link_formula) == 0
        missing_mass_tail = sp.simplify(mass_formula + inverse_sum * inverse_sum)
        missing_link_tail = sp.simplify(link_formula - inverse_sum * direction * inverse_sum)
        assert (missing_mass_tail == sp.zeros(4)) == (depth == 1)
        assert missing_link_tail != sp.zeros(4)
        records.append({"depth": depth,
                        "complete_mass_derivative": True,
                        "complete_ordered_gauge_derivative": True,
                        "mass_inverse_shortcut_valid": depth == 1,
                        "gauge_inverse_shortcut_valid": False,
                        "mass_tail_00_at_zero_mass": exact_text(missing_mass_tail[0, 0].subs(mass, 0)),
                        "gauge_tail_00_at_zero_mass": exact_text(missing_link_tail[0, 0].subs(mass, 0))})
    return {"status": "passed", "records": records}


def product_and_denominator_checks():
    # Original order is c1,c2,s1,s2,tau1,tau2.
    families = [
        [Fraction(1, 2), Fraction(1), Fraction(-2), Fraction(3), Fraction(2), Fraction(-1)],
        [Fraction(2), Fraction(1), Fraction(1), Fraction(-1), Fraction(2), Fraction(1)],
        [Fraction(-1), Fraction(1, 2), Fraction(3), Fraction(2), Fraction(-2), Fraction(1)],
        [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1), Fraction(0), Fraction(1)]]
    record = []
    for values in families:
        upper = max(Fraction(1), *map(abs, values))
        lower = values[1] / 2
        error = lower / (1024 * upper ** 2)
        original_numerator = values[3] * values[4] - values[2] * values[5]
        original_det = values[0] * values[5] - values[1] * values[4]
        largest = Fraction(0)
        for signs in product([-1, 1], repeat=6):
            finite = [v + s * error for v, s in zip(values, signs)]
            finite_numerator = finite[3] * finite[4] - finite[2] * finite[5]
            finite_det = finite[0] * finite[5] - finite[1] * finite[4]
            assert abs(finite[1]) >= values[1] / 2
            common_bound = 128 * (upper / lower) ** 3 * error / upper
            for exact, center in [(original_numerator, finite_numerator), (original_det, finite_det)]:
                discrepancy = abs(exact / values[1] ** 2 - center / finite[1] ** 2)
                assert discrepancy <= common_bound
                largest = max(largest, discrepancy)
        record.append({"readouts": list(map(str, values)), "numerator": str(original_numerator),
                       "determinant": str(original_det), "error_vertices": 64,
                       "largest_normalized_error": str(largest),
                       "common_bound": str(common_bound)})
    assert any(row["determinant"] == "0" and row["numerator"] != "0" for row in record)
    return {"status": "passed", "signed_and_zero_determinant_cases": record,
            "scope": "Exact error propagation; not physical central values."}


def dyadic_enclosure(interval, bits=128):
    scale = 1 << bits
    low, high = interval
    return (Fraction(low.numerator * scale // low.denominator, scale),
            Fraction(-((-high.numerator * scale) // high.denominator), scale))


@lru_cache(None)
def log_series_on_one_two(value, terms=80):
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    partial = sum((2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(terms)), Fraction(0))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return partial, partial + tail


def log_rational(value):
    assert value > 0
    power = 0
    reduced = value
    while reduced >= 2:
        reduced /= 2
        power += 1
    while reduced < 1:
        reduced *= 2
        power -= 1
    low, high = log_series_on_one_two(reduced)
    low_two, high_two = log_series_on_one_two(Fraction(2))
    if power >= 0:
        return low + power * low_two, high + power * high_two
    return low + power * high_two, high + power * low_two


def rational_ceiling(value):
    return -((-value.numerator) // value.denominator)


def depth_checks():
    constant = 768 * 576 ** 3
    assert constant == 146767085568 < 36 ** 8 == 2821109907456
    assert Fraction(25, 768 * 36) < 1
    assert Fraction(1, 128) < Fraction(1, 2)
    # log(5/4)>=1/5 follows by integrating 1/x over [1,5/4].
    assert Fraction(1, 4) / Fraction(5, 4) == Fraction(1, 5)
    assert log_rational(Fraction(10))[1] < 3
    assert log_rational(Fraction(5, 4))[0] > Fraction(1, 5)
    records = []
    for period, precision in [(36, 0), (36, 2), (39, 2), (72, 2), (144, 4)]:
        log_period = dyadic_enclosure(log_rational(Fraction(period)))
        beta = (4 * log_period[0], 4 * log_period[1])
        log_beta = dyadic_enclosure((log_rational(beta[0])[0], log_rational(beta[1])[1]))
        lower = 5 * (period ** 4 * (6700 + 192 * log_beta[0])
                     + (precision + 20) * log_period[0])
        upper = 5 * (period ** 4 * (6700 + 192 * log_beta[1])
                     + (precision + 20) * log_period[1])
        exact_depth = rational_ceiling(lower)
        assert exact_depth == rational_ceiling(upper)
        assert 7 * period <= 46 * period ** 4
        record_interval = dyadic_enclosure((lower, upper), 64)
        records.append({"N": period, "p": precision, "L_N": exact_depth,
                        "depth_before_ceiling_interval": list(map(str, record_interval)),
                        "normalized_error_bound": str(Fraction(1, period ** precision)),
                        "physical_Majorana_dimension": 12 * period ** 4,
                        "fine_Majorana_dimension": 12 * period ** 3,
                        "physical_gauge_integral_evaluated": False})
    return {"status": "passed", "constant_product": constant,
            "certified_depths": records,
            "arithmetic": "Exact rational atanh series with certified tail and outward dyadic rounding."}


def main():
    groups = {
        "complete_source_row_and_tail_constants": source_row_and_constants(),
        "singular_and_nonsingular_full_Berezin_sources": source_polynomial_checks(),
        "complete_finite_series_contact_derivatives": finite_contact_checks(),
        "joint_current_normalized_error": product_and_denominator_checks(),
        "prescribed_trajectory_depth_arithmetic": depth_checks()}
    receipt = {
        "status": "passed", "scientific_method_groups": 5, "groups": groups,
        "scope": "Exact finite algebra and cutoff arithmetic supporting the all-N analytic bound.",
        "original_SU2_Wilson_integrals_evaluated": 0,
        "physical_response_determinant_exclusion": False,
        "tuned_family_proved": False}
    text = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    frozen = ROOT / "full_berezin_current_error_certificate.json"
    if frozen.exists():
        assert frozen.read_text() == text, "Frozen scientific receipt mismatch"
    print(text, end="")


if __name__ == "__main__":
    main()
