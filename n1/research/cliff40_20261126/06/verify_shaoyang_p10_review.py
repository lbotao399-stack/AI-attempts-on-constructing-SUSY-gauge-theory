"""Independent P10 AI-review controls, exact standard-library arithmetic.

Author: /root/independent_review, ChatGPT GPT-6 Astra Pro, under Guo
Shaoyang's P10 task. These controls were designed separately from the
author's shell verifier. They are finite algebra checks, not Haar
quadrature, physical-volume estimates, or a substitute for the proof.

The source-completion check uses one Majorana pair, retaining every
coarse/source coefficient. It tracks mu=sqrt(3)*lambda and
eta=sqrt(3)*theta to keep the arithmetic rational. The Berezin Jacobian
cancels the physical kernel's 1/3 factor. No field-normalization change
is made in the research theorem.
"""

from fractions import Fraction as F
from itertools import product
import json


def expectation(probabilities, values):
    return sum(p * x for p, x in zip(probabilities, values))


def variance(probabilities, values):
    return expectation(probabilities, [x * x for x in values]) - expectation(
        probabilities, values
    ) ** 2


def add(left, right):
    result = left.copy()
    for mask, coefficient in right.items():
        result[mask] = result.get(mask, 0) + coefficient
    return {mask: value for mask, value in result.items() if value}


def multiply(left, right):
    result = {}
    for first, a in left.items():
        for second, b in right.items():
            if first & second:
                continue
            inversions = sum(
                (second & ((1 << k) - 1)).bit_count()
                for k in range(6)
                if first >> k & 1
            )
            mask = first | second
            sign = -1 if inversions % 2 else 1
            result[mask] = result.get(mask, 0) + a * b * sign
    return {mask: value for mask, value in result.items() if value}


def scale(polynomial, factor):
    return {mask: factor * value for mask, value in polynomial.items()
            if factor * value}


def term(first, second, coefficient):
    return multiply({1 << first: coefficient}, {1 << second: F(1)})


def exponential(polynomial):
    result = {0: F(1)}
    current = {0: F(1)}
    for order in range(1, 4):
        current = scale(multiply(current, polynomial), F(1, order))
        result = add(result, current)
    return result


def verify():
    cosines = [F(3, 5), F(5, 13), F(-15, 17)]
    sines = [F(4, 5), F(-12, 13), F(8, 17)]
    assert all(c * c + s * s == 1 for c, s in zip(cosines, sines))
    curvature_checks = 0
    for weights in product((1, 2, 3), repeat=3):
        base = [F(x, sum(weights)) for x in weights]
        for density in product((F(1, 3), F(1), F(4)), repeat=3):
            normalizer = expectation(base, density)
            tilted = [p * f / normalizer for p, f in zip(base, density)]
            total_variation = sum(abs(p - q) for p, q in zip(base, tilted)) / 2
            for a in (F(1, 3), F(1), F(3)):
                h0 = a * expectation(base, cosines) - a * a * variance(base, sines)
                hf = a * expectation(tilted, cosines) - a * a * variance(tilted, sines)
                assert -a - a * a <= h0 <= a
                assert -a - a * a <= hf <= a
                assert abs(hf - h0) <= (2 * a + 4 * a * a) * total_variation
                curvature_checks += 1

    # Omitting the actual variance gives zero instead of minus one.
    assert -variance([F(1, 2), F(1, 2)], [-1, 1]) == -1
    signed_hessians = []
    for epsilon in (F(1, 2), F(1, 3), F(1, 5), F(1, 11)):
        hessian = ((2 - epsilon) / epsilon) ** 2 - 1
        assert hessian == 4 * (1 - epsilon) / (epsilon * epsilon)
        assert hessian > 1  # The positive-law upper bound would be one.
        signed_hessians.append(str(hessian))

    source_cases = 0
    for mass in (F(0), F(1, 3), F(-1, 2592), F(2)):
        a = (mass + 1) / 3
        g = 1 / (mass + 1)
        d = 3 - 3 * g
        raw_exponent = {}
        # Generator order: mu1, mu2, chi1, chi2, theta1, theta2.
        entries = [(0, 1, -a), (2, 3, -3), (0, 3, 1), (1, 2, -1),
                   (4, 0, 1), (5, 1, 1)]
        for first, second, coefficient in entries:
            raw_exponent = add(raw_exponent, term(first, second, F(coefficient)))
        # Oriented integral d_C mu extracts minus the mu1*mu2 coefficient.
        direct = {mask ^ 3: -coefficient
                  for mask, coefficient in exponential(raw_exponent).items()
                  if mask & 3 == 3}
        completed_exponent = {}
        entries = [(2, 3, -d), (4, 2, 3 * g), (5, 3, 3 * g), (4, 5, 3 * g)]
        for first, second, coefficient in entries:
            completed_exponent = add(
                completed_exponent, term(first, second, F(coefficient))
            )
        expected = scale(exponential(completed_exponent), a)
        assert direct == expected
        without_contact = add(completed_exponent, term(4, 5, -3 * g))
        assert scale(exponential(without_contact), a) != direct
        source_cases += 1

    return {
        "independent_TV_curvature_checks": curvature_checks,
        "physical_three_source_completion_cases": source_cases,
        "signed_denominator_hessians": signed_hessians,
        "source_contact_omission_negative_control": "detected",
        "variance_omission_negative_control": "detected",
        "scope": "finite exact algebra controls, not physical Haar quadrature",
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
