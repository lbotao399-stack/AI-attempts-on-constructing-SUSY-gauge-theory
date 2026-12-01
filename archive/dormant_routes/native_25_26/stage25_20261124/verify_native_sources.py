"""Exact finite algebra checks for the native source module.

These checks do not prove continuum analytic input bounds.  They check
Pfaffian/Gram coefficients, nonlinear mixed original-parameter derivatives,
and the complete fine Gaussian source identity at a coarse zero mode.
"""
import itertools
import json
import math
from functools import lru_cache

import sympy as s


def pfaffian(matrix):
    @lru_cache(None)
    def expand(labels):
        if not labels:
            return s.S.One
        first = labels[0]
        total = 0
        for position in range(1, len(labels)):
            rest = labels[1:position] + labels[position + 1:]
            total += (-1) ** (position + 1) * matrix[first, labels[position]] * expand(rest)
        return s.expand(total)
    return expand(tuple(range(matrix.rows)))


def multiply(left, right):
    answer = {}
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            inversions = sum(bin(second & ((1 << index) - 1)).count("1")
                             for index in range(first.bit_length())
                             if first & (1 << index))
            mask = first | second
            answer[mask] = s.expand(answer.get(mask, 0) + (-1) ** inversions * a * b)
    return {mask: coefficient for mask, coefficient in answer.items() if coefficient != 0}


def add(left, right, factor=1):
    answer = dict(left)
    for mask, coefficient in right.items():
        answer[mask] = s.expand(answer.get(mask, 0) + factor * coefficient)
    return {mask: coefficient for mask, coefficient in answer.items() if coefficient != 0}


def word(*labels):
    answer = {0: s.S.One}
    for label in labels:
        answer = multiply(answer, {1 << label: s.S.One})
    return answer


def exponential(polynomial, number_of_variables):
    answer = {0: s.S.One}
    power = {0: s.S.One}
    for degree in range(1, number_of_variables + 1):
        power = multiply(power, polynomial)
        if not power:
            break
        answer = add(answer, power, s.Rational(1, math.factorial(degree)))
    return answer


def integrate_first(polynomial, number_of_variables):
    full = (1 << number_of_variables) - 1
    orientation = (-1) ** (number_of_variables // 2)
    return {mask >> number_of_variables: orientation * value
            for mask, value in polynomial.items() if mask & full == full}


def quadratic(matrix, offset, factor=s.Rational(-1, 2)):
    answer = {}
    for i in range(matrix.rows):
        for j in range(matrix.cols):
            answer = add(answer, word(offset + i, offset + j), factor * matrix[i, j])
    return answer


def gram_checks():
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    covariance = s.diag(*(epsilon / (j + 3) for j in range(6)))
    norm_bound = s.Rational(1, 3)
    records = []
    for pairs in range(1, 7):
        tests = s.zeros(12, 2 * pairs)
        for j in range(2 * pairs):
            tests[j, j] = 1
            tests[(j + 1) % 12, j] += (1 + s.I) / (j + 2)
        paired = tests.T * covariance * tests
        gram = tests.H * tests
        value = pfaffian(paired)
        determinant = s.expand(paired.det())
        gram_determinant = s.expand(gram.det())
        squared = s.expand(value * s.conjugate(value))
        assert s.expand(value ** 2 - determinant) == 0
        slack = s.simplify(norm_bound ** (2 * pairs) * gram_determinant - squared)
        assert slack.is_nonnegative is True
        records.append({"number_of_sources": 2 * pairs,
                        "squared_gram_bound_slack": str(slack)})
    dependent = tests.copy()
    dependent[:, 1] = dependent[:, 0]
    assert pfaffian(dependent.T * covariance * dependent) == 0
    assert (dependent.H * dependent).det() == 0

    # An arbitrary-size coefficient norm, checked exactly against the finite
    # even exponential sum using a proved integer upper bound on each row norm.
    tests = s.zeros(12, 8)
    for j in range(8):
        tests[j, j] = 1
        tests[j + 1, j] = s.Rational(1, j + 2)
    weighted_sum = 0
    for mask in range(1 << 8):
        labels = [j for j in range(8) if mask & (1 << j)]
        if len(labels) % 2:
            continue
        columns = tests[:, labels]
        weight = s.prod(s.Rational(1, j + 1) for j in labels)
        weighted_sum += abs(pfaffian(columns.T * covariance * columns)) * weight
    source_norm = sum(2 * s.Rational(1, j + 1) for j in range(8))
    even_sum = sum(source_norm ** (2 * j) / math.factorial(2 * j) for j in range(5))
    assert weighted_sum <= even_sum
    return {"gram_cases": records, "dependent_sources_vanish": True,
            "weighted_all_even_subsets": 128,
            "weighted_coefficient_sum": str(weighted_sum),
            "finite_even_exponential_upper_bound": str(even_sum)}


def nonlinear_derivative_checks():
    x, y = s.symbols("x y")
    matrices = {
        (0, 0): s.diag(2, 3),
        (1, 0): s.Matrix([[s.Rational(1, 5), s.Rational(1, 7)],
                          [s.Rational(1, 7), 0]]),
        (0, 1): s.Matrix([[0, s.Rational(1, 11)],
                          [s.Rational(1, 11), s.Rational(1, 13)]]),
        (2, 0): s.Matrix([[s.Rational(1, 17), s.Rational(1, 19)],
                          [s.Rational(1, 19), s.Rational(1, 23)]]),
        (1, 1): s.diag(s.Rational(1, 29), s.Rational(1, 31)),
        (0, 2): s.Matrix([[0, s.Rational(1, 37)],
                          [s.Rational(1, 37), s.Rational(1, 41)]]),
    }
    rows = {
        (0, 0): s.Matrix([[1, 0]]),
        (1, 0): s.Matrix([[s.Rational(1, 7), s.Rational(1, 5)]]),
        (0, 1): s.Matrix([[s.Rational(1, 11), -s.Rational(1, 13)]]),
        (2, 0): s.Matrix([[s.Rational(1, 17), -s.Rational(1, 19)]]),
        (1, 1): s.Matrix([[s.Rational(1, 23), s.Rational(1, 29)]]),
        (0, 2): s.Matrix([[s.Rational(1, 31), s.Rational(1, 37)]]),
    }
    operator = sum((matrix * x ** a * y ** b for (a, b), matrix in matrices.items()), s.zeros(2))
    row = sum((matrix * x ** a * y ** b for (a, b), matrix in rows.items()), s.zeros(1, 2))
    numerator = s.Poly(s.expand((row * operator.adjugate() * row.T)[0]), x, y)
    denominator = s.Poly(s.expand(operator.det()), x, y)
    numerator_terms, denominator_terms = numerator.as_dict(), denominator.as_dict()

    @lru_cache(None)
    def direct_quotient(a, b):
        value = numerator_terms.get((a, b), 0)
        for (p, q), coefficient in denominator_terms.items():
            if p + q and p <= a and q <= b:
                value -= coefficient * direct_quotient(a - p, b - q)
        return value / denominator_terms[(0, 0)]

    base_inverse = matrices[(0, 0)].inv()

    @lru_cache(None)
    def ordered_inverse(a, b):
        if a + b == 0:
            return base_inverse
        # Group all ordered nonempty internal derivative blocks by their
        # first block.  Matrix order is retained, without commuting factors.
        total = s.zeros(2)
        for (p, q), coefficient in matrices.items():
            if p + q and p <= a and q <= b:
                total -= base_inverse * coefficient * ordered_inverse(a - p, b - q)
        return total

    checked = 0
    for degree in range(7):
        for a in range(degree + 1):
            b = degree - a
            answer = s.S.Zero
            for (p, q), first in rows.items():
                for (r, t), last in rows.items():
                    if p + r <= a and q + t <= b:
                        answer += (first * ordered_inverse(a - p - r, b - q - t) * last.T)[0]
            assert answer == direct_quotient(a, b), (a, b)
            checked += 1
    assert direct_quotient(0, 0) == s.Rational(1, 2)
    return {"mixed_derivatives_through_order": 6,
            "coefficients_checked": checked,
            "nonlinear_operator_orders": [0, 1, 2],
            "nonlinear_endpoint_orders": [0, 1, 2],
            "sixth_x_derivative": str(math.factorial(6) * direct_quotient(6, 0))}


def zero_mode_source_checks():
    epsilon = s.Matrix([[0, 1], [-1, 0]])
    charge = s.kronecker_product(epsilon, s.eye(2))
    average = s.kronecker_product(s.eye(2), s.Matrix([[1, 0]]))
    fine_operator = s.kronecker_product(s.eye(2), s.diag(2, 3))
    inverse = fine_operator.inv()
    original_operator = fine_operator - 2 * average.T * average
    coarse = 2 * s.eye(2) - 4 * average * inverse * average.T
    assert coarse == s.zeros(2)
    assert fine_operator.det() == 36
    covariance = inverse * charge.inv()
    mean = 2 * inverse * average.T

    # Four fine variables, two unintegrated coarse variables, four sources.
    exponent = quadratic(charge * original_operator, 0)
    differences = [add(word(4 + i),
                       {1 << j: -average[i, j] for j in range(4) if average[i, j]})
                   for i in range(2)]
    for i in range(2):
        for j in range(2):
            exponent = add(exponent, multiply(differences[i], differences[j]), -epsilon[i, j])
    for i in range(4):
        exponent = add(exponent, word(6 + i, i))
    direct = integrate_first(exponential(exponent, 10), 4)

    effective = quadratic(epsilon * coarse, 0)
    for i in range(4):
        for j in range(2):
            effective = add(effective, word(2 + i, j), mean[i, j])
    effective = add(effective, quadratic(covariance, 2))
    scalar = pfaffian(charge * fine_operator)
    expected = {mask: scalar * value for mask, value in exponential(effective, 6).items()}
    for mask in range(1 << 6):
        assert direct.get(mask, 0) == expected.get(mask, 0), mask

    integrated_coarse = integrate_first(direct, 2)
    assert integrated_coarse.get(0, 0) == 0
    coefficient = integrated_coarse.get((1 << 0) | (1 << 2), 0)
    assert coefficient != 0
    return {"fine_operator_determinant": str(fine_operator.det()),
            "coarse_kernel_is_zero_matrix": True,
            "all_retained_coarse_and_source_coefficients_checked": 64,
            "source_free_coarse_integral": 0,
            "saturated_two_source_coefficient": str(coefficient),
            "no_coarse_inverse_used": True}


def main():
    report = {"gram": gram_checks(),
              "nonlinear_derivatives": nonlinear_derivative_checks(),
              "retained_coarse_zero_modes": zero_mode_source_checks(),
              "passed": True,
              "scope": "Exact finite algebra; not a proof of analytic or infinite-volume hypotheses."}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
