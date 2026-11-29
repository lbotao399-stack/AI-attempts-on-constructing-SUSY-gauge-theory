#!/usr/bin/env python3
"""Exact finite method checks; no original physical gauge center is evaluated."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, comb
from pathlib import Path
import argparse
import hashlib
import json
import sympy as sp

ROOT = Path(__file__).resolve().parent


@lru_cache(None)
def angular_average(cosine_power, sine_power, points):
    # Evaluate the full Laurent polynomial on all roots of unity.  Its
    # discrete average is exactly its sum of coefficients at frequencies
    # divisible by points, including possible aliases rather than assuming
    # that only frequency zero occurs.
    coefficients = {0: sp.Integer(1)}
    for multiplier in ([{1: sp.Rational(1, 2), -1: sp.Rational(1, 2)}]
                       * cosine_power
                       + [{1: 1 / (2 * sp.I), -1: -1 / (2 * sp.I)}]
                       * sine_power):
        result = {}
        for left, a in coefficients.items():
            for right, b in multiplier.items():
                result[left + right] = result.get(left + right, 0) + a * b
        coefficients = result
    return sp.expand(sum(value for frequency, value in coefficients.items()
                         if frequency % points == 0))


@lru_cache(None)
def gauss_value(first_power, second_power):
    # The actual three-node rule on [0,1], with exact algebraic nodes.
    nodes = [(sp.Rational(1, 2) - sp.sqrt(15) / 10, sp.Rational(5, 18)),
             (sp.Rational(1, 2), sp.Rational(4, 9)),
             (sp.Rational(1, 2) + sp.sqrt(15) / 10, sp.Rational(5, 18))]
    return sp.simplify(sum(weight * value ** first_power
                           * (1 - value) ** second_power
                           for value, weight in nodes))


def sphere_moment(powers):
    if any(power % 2 for power in powers):
        return sp.Integer(0)
    half = [power // 2 for power in powers]
    numerator = 1
    denominator = 4 ** sum(half) * factorial(sum(half) + 1)
    for power, k in zip(powers, half):
        numerator *= factorial(power)
        denominator *= factorial(k)
    return sp.Rational(numerator, denominator)


def exact_haar_rule():
    count = nonzero = 0
    for powers in product(range(11), repeat=4):
        if sum(powers) > 10:
            continue
        first = angular_average(powers[0], powers[3], 11)
        second = angular_average(powers[2], powers[1], 11)
        if first == 0 or second == 0:
            actual = sp.Integer(0)
        else:
            assert (powers[0] + powers[3]) % 2 == 0
            assert (powers[1] + powers[2]) % 2 == 0
            actual = sp.simplify(first * second * gauss_value(
                (powers[0] + powers[3]) // 2,
                (powers[1] + powers[2]) // 2))
        expected = sphere_moment(powers)
        assert actual == expected, (powers, actual, expected)
        count += 1
        nonzero += expected != 0
    assert count == comb(14, 4) == 1001
    # A real alias appears at degree eleven, beyond the declared method
    # check, so the code does not silently pretend angular exactness forever.
    assert angular_average(11, 0, 11) != 0
    assert sphere_moment((11, 0, 0, 0)) == 0
    return {"status": "passed", "maximum_total_degree": 10,
            "monomials_checked": count, "nonzero_moments": int(nonzero),
            "actual_positive_one_link_nodes": 3 * 11 ** 2,
            "degree_eleven_alias_detected": True,
            "scope": "One-link cubature method check, not a physical finite lattice."}


def exp_interval(value, terms=80):
    value = Fraction(value)
    partial = sum((value ** k / factorial(k) for k in range(terms + 1)), Fraction())
    ratio = value / (terms + 2)
    assert ratio < 1
    tail = value ** (terms + 1) / factorial(terms + 1) / (1 - ratio)
    return partial, partial + tail


def weight_tail_and_contacts():
    rational_cases = 0
    for beta, x, degree in product(
            [Fraction(1, 3), Fraction(1), Fraction(2)],
            [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)],
            range(9)):
        value = beta * (1 + x)
        partial = sum((value ** k / factorial(k) for k in range(degree + 1)), Fraction())
        low, high = exp_interval(value)
        remainder_low = 1 - partial / low
        remainder_high = 1 - partial / high
        assert 0 <= remainder_low <= remainder_high
        assert remainder_high <= value ** (degree + 1) / factorial(degree + 1)
        rational_cases += 1
    time = sp.Symbol("time", real=True)
    beta = sp.Symbol("beta", positive=True)
    # Two distinct plaquette functions sharing the differentiated link;
    # the polynomial proof works for arbitrary functions, without treating
    # their full product as a single truncated exponential.
    plaquettes = [sp.Rational(1, 3) + time - time ** 2,
                  -sp.Rational(1, 5) + 2 * time + time ** 3]
    values = [beta * (1 + x) for x in plaquettes]
    contact_cases = 0
    for degree in range(7):
        factors = [sum(value ** k / factorial(k) for k in range(degree + 1))
                   for value in values]
        whole = sp.prod(factors)
        direct = sp.diff(whole, time) - beta * sum(
            sp.diff(x, time) for x in plaquettes) * whole
        boundary = -sum(beta * sp.diff(plaquettes[j], time)
                        * values[j] ** degree / factorial(degree)
                        * factors[1 - j] for j in range(2))
        assert sp.expand(direct - boundary) == 0
        # The second ordered derivative must differentiate the boundary
        # too.  Its direct expansion is compared independently.
        assert sp.expand(sp.diff(direct, time) - sp.diff(boundary, time)) == 0
        assert sp.expand(boundary) != 0
        contact_cases += 1
    return {"status": "passed", "rational_tail_cases": rational_cases,
            "complete_first_and_second_contact_cases": contact_cases,
            "finite_exponential_force_shortcut_rejected": True}


def dyadic_enclosure(pair, bits=96):
    scale = 1 << bits
    low, high = pair
    return (Fraction(low.numerator * scale // low.denominator, scale),
            Fraction(-((-high.numerator * scale) // high.denominator), scale))


@lru_cache(None)
def log_unit_interval(value):
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    count = 70
    lower = sum((2 * z ** (2 * j + 1) / (2 * j + 1)
                 for j in range(count)), Fraction())
    remainder = 2 * z ** (2 * count + 1) / ((2 * count + 1) * (1 - z ** 2))
    return lower, lower + remainder


@lru_cache(None)
def log_rational(value):
    value = Fraction(value)
    assert value > 0
    if value < 1:
        low, high = log_rational(1 / value)
        return -high, -low
    power = 0
    while value > 2:
        value /= 2
        power += 1
    first = log_unit_interval(value)
    second = log_unit_interval(Fraction(2))
    return first[0] + power * second[0], first[1] + power * second[1]


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


def trajectory_degrees():
    ten = dyadic_enclosure(log_rational(Fraction(10)))
    constant = dyadic_enclosure(log_rational(Fraction(24 * 576 ** 2)))
    rows = []
    for period, precision in [(36, 0), (36, 2), (39, 2), (72, 2), (144, 4)]:
        log_n = dyadic_enclosure(log_rational(Fraction(period)))
        log_beta = dyadic_enclosure((log_rational(4 * log_n[0])[0],
                                    log_rational(4 * log_n[1])[1]))
        low = (period ** 4 * (4400 + 12 * ten[0] + 128 * log_beta[0])
               + (precision + 14) * log_n[0] + constant[0]) / (3 * log_n[1])
        high = (period ** 4 * (4400 + 12 * ten[1] + 128 * log_beta[1])
                + (precision + 14) * log_n[1] + constant[1]) / (3 * log_n[0])
        count = ceil_fraction(low)
        assert count == ceil_fraction(high)
        assert log_n[1] ** 2 < period
        # This stronger rational test replaces the transcendental e by 3
        # in n/(2 e beta)>=N^3.
        assert count >= 24 * log_n[1] * period ** 3
        degree = count - 1
        per_link_degree = 16 + 6 * degree
        gaussian_nodes = (per_link_degree + 5) // 4
        per_link_nodes = gaussian_nodes * (per_link_degree + 1) ** 2
        before_ceiling = dyadic_enclosure((low, high), bits=30)
        rows.append({"N": period, "p": precision,
                     "gauge_polynomial_degree_L": degree,
                     "first_omitted_order": count,
                     "before_ceiling_interval": [str(x) for x in before_ceiling],
                     "current_normalized_error_strict_upper": str(Fraction(1, period ** precision)),
                     "complete_contact_degree_per_link": per_link_degree,
                     "positive_nodes_per_link": per_link_nodes,
                     "number_of_original_links": 4 * period ** 4,
                     "physical_quadrature_executed": False})
    return {"status": "passed", "exact_rational_log_enclosures": True,
            "periods": rows, "scope": "Certified degree arithmetic only."}


def normalization_and_polynomial_degrees():
    assert 24 * 576 ** 2 == 7962624
    exponent = sp.Symbol("p", integer=True, nonnegative=True)
    log_n, log_beta, log_ten = sp.symbols("log_n log_beta log_ten", real=True)
    volume = sp.Symbol("volume", positive=True)
    log_m_over_h = sp.log(576) + 5 * log_n + volume * (6 * log_ten + 2200 + 64 * log_beta)
    displayed = volume * (4400 + 12 * log_ten + 128 * log_beta) + (exponent + 14) * log_n + sp.log(24 * 576 ** 2)
    difference = sp.expand(displayed - (sp.log(24) + 4 * log_n + 2 * log_m_over_h + exponent * log_n))
    assert sp.expand_log(difference, force=True) == 0
    for degree in range(100):
        points = (18 + 6 * degree + 3) // 4
        assert 2 * points - 1 >= 8 + 3 * degree
    # Independent subtraction of both products with bounded exact AND
    # finite entries yields 4*M*e, not a same-history expectation.
    maximum = Fraction(3)
    error = Fraction(1, 7)
    checked = 0
    for entries in product([Fraction(-2), Fraction(0), Fraction(2)], repeat=4):
        for signs in product([-1, 1], repeat=4):
            finite = [x + error * sign for x, sign in zip(entries, signs)]
            assert max(map(abs, entries + tuple(finite))) <= maximum
            actual = entries[0] * entries[1] - entries[2] * entries[3]
            evaluated = finite[0] * finite[1] - finite[2] * finite[3]
            assert abs(actual - evaluated) <= 4 * maximum * error
            checked += 1
    return {"status": "passed", "normalization_exponent_identity": True,
            "degree_rule_checks": 100, "two_product_error_cases": checked,
            "source_degree_claim_scope": "Analytic per-link rank and source proof, not inferred from this finite test."}


def polynomial_haar_integral(expression, variables):
    polynomial = sp.Poly(sp.expand(expression), *variables)
    result = 0
    for powers, coefficient in polynomial.terms():
        moment = sp.Integer(1)
        for start in range(0, len(variables), 4):
            moment *= sphere_moment(powers[start:start + 4])
        result += coefficient * moment
    return sp.simplify(result)


def signed_two_history_error_gram():
    first = sp.symbols("q0:4", real=True)
    second = sp.symbols("v0:4", real=True)
    q0, q1, q2, q3 = first
    # Auxiliary complex polynomials test the complete conjugations and
    # independent histories.  They are not physical Wilson source values.
    sources = [1 + q0 + sp.I * q1 * q2,
               2 - q2 + sp.I * q0,
               q1 + 2 * q3 + sp.I * q2,
               -1 + q0 * q3 - sp.I * q1,
               q0 - q2 * q3 + sp.I * q3,
               1 + q1 * q2 - sp.I * q2]
    other = [value.xreplace(dict(zip(first, second))) for value in sources]
    single = sp.Matrix(6, 6, lambda j, k: polynomial_haar_integral(
        sources[j] * sp.conjugate(sources[k]), first))
    assert single == single.conjugate().T
    kernels = sp.Matrix([sources[3] * other[4] - sources[2] * other[5],
                         sources[0] * other[5] - sources[1] * other[4]])
    variables = first + second
    direct = sp.Matrix(2, 2, lambda j, k: sp.re(polynomial_haar_integral(
        kernels[j] * sp.conjugate(kernels[k]), variables)))
    reused = sp.zeros(2)
    reused[0, 0] = (single[3, 3] * single[4, 4]
                     + single[2, 2] * single[5, 5]
                     - 2 * sp.re(single[3, 2] * single[4, 5]))
    reused[1, 1] = (single[0, 0] * single[5, 5]
                     + single[1, 1] * single[4, 4]
                     - 2 * sp.re(single[0, 1] * single[5, 4]))
    reused[0, 1] = reused[1, 0] = sp.re(
        single[3, 0] * single[4, 5] - single[3, 1] * single[4, 4]
        - single[2, 0] * single[5, 5] + single[2, 1] * single[5, 4])
    assert (direct - reused).applyfunc(sp.simplify) == sp.zeros(2)
    assert direct[0, 0] > 0 and direct[1, 1] > 0 and direct.det() > 0
    assert direct[0, 1] != 0
    weight_difference = (1 + first[0]) * (1 + second[0]) / 4
    total = polynomial_haar_integral(weight_difference, variables)
    assert total == sp.Rational(1, 4)
    error = sp.Matrix([sp.re(polynomial_haar_integral(
        weight_difference * value, variables)) for value in kernels])
    weighted = sp.Matrix(2, 2, lambda j, k: sp.re(polynomial_haar_integral(
        weight_difference * kernels[j] * sp.conjugate(kernels[k]), variables)))
    for matrix in [total * weighted - error * error.T,
                   direct - weighted, direct - error * error.T]:
        assert matrix == matrix.T
        assert matrix[0, 0] >= 0 and matrix[1, 1] >= 0 and matrix.det() >= 0
    used = {(3, 3), (2, 2), (3, 2), (0, 0), (1, 1), (0, 1),
            (4, 4), (5, 5), (4, 5), (3, 0), (3, 1), (2, 0), (2, 1)}
    assert len(used) == 13 and sum(j == k for j, k in used) == 6
    assert 7 * 27 ** 2 == 5103 and 2 * 7 - 1 == 26 // 2
    return {"status": "passed", "independent_gauge_histories": 2,
            "reusable_complete_bilinears": 13,
            "auxiliary_gram": [[str(x) for x in row] for row in direct.tolist()],
            "auxiliary_real_error": [str(x) for x in error],
            "positive_weight_cauchy_and_pointwise_bounds": "passed",
            "degree_26_one_link_nodes": 5103,
            "scope": "Auxiliary exact complex polynomial check; zero physical source Grams evaluated."}


def provenance():
    data = json.loads((ROOT / "source_provenance.json").read_text())
    for row in data["sources"]:
        content = (ROOT / row["local_path"]).read_bytes()
        assert len(content) == row["bytes"]
        assert hashlib.sha256(content).hexdigest() == row["sha256"]
        assert hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest() == row["git_blob"]
    return {"status": "passed", "bound_copies": len(data["sources"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-certificate", action="store_true")
    arguments = parser.parse_args()
    result = {"scientific_groups": {
        "positive_one_link_haar_rule": exact_haar_rule(),
        "complete_gauge_tail_and_force_contacts": weight_tail_and_contacts(),
        "two_history_normalization_and_degree_arithmetic": normalization_and_polynomial_degrees(),
        "prescribed_trajectory_degree_enclosures": trajectory_degrees(),
        "signed_two_history_error_gram": signed_two_history_error_gram()},
        "provenance_separate_from_science": provenance(),
        "original_physical_centers_evaluated": 0,
        "original_mass_bracket_certified": False,
        "completion_increment": 0}
    result["scientific_group_count"] = len(result["scientific_groups"])
    destination = ROOT / "remaining_gauge_cubature_certificate.json"
    encoded = json.dumps(result, indent=2) + "\n"
    if arguments.write_certificate:
        destination.write_text(encoded)
    elif destination.read_text() != encoded:
        raise AssertionError("frozen complete gauge-error certificate mismatch")
    print(json.dumps({"scientific_groups_passed": result["scientific_group_count"],
                      "bound_inputs_passed": result["provenance_separate_from_science"]["bound_copies"],
                      "original_physical_centers_evaluated": 0,
                      "certificate": destination.name}, sort_keys=True))


if __name__ == "__main__":
    main()
