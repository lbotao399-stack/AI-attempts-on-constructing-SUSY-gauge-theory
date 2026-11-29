#!/usr/bin/env python3
"""Exact bounds and auxiliary implications; not an integral certificate."""

from fractions import Fraction
from math import comb
import json


CAP = Fraction(1, 2592)


def interval_abs_upper(interval):
    lower, upper = interval
    assert lower <= upper
    return max(abs(lower), abs(upper))


def interval_abs_lower(interval):
    lower, upper = interval
    assert lower <= upper
    return Fraction(0) if lower <= 0 <= upper else min(abs(lower), abs(upper))


def linear_interval(value, slope, shift):
    products = (shift * slope[0], shift * slope[1])
    return value[0] + min(products), value[1] + max(products)


def integer_log_lower(N):
    assert N >= 36 and N % 3 == 0
    power, lower = 1, 0
    while power * 3 <= N:
        power *= 3
        lower += 1
    assert 3**lower <= N < 3**(lower + 1)
    assert lower > 0
    return lower


def complete_budget(N, mass):
    assert N >= 36 and N % 3 == 0 and -CAP <= mass <= CAP
    lower = integer_log_lower(N)
    scale = 1 + mass
    ratio = (1 + Fraction(3, 2 * N * lower) / scale
             + Fraction(3 * N**3, lower) * max(Fraction(0), -mass) / scale)
    return Fraction(2**45 * N**10) * ratio**4


def scalar_majorants(degree, scale, radius):
    assert degree >= 2 and scale > 0 and radius >= 0
    x = radius / scale
    denominators = (1 - Fraction(degree - 1, 2) * x,
                    1 - Fraction(degree - 2, 2) * x,
                    1 - Fraction(degree - 2, 3) * x)
    if min(denominators) <= 0:
        raise ValueError("The rational majorant domain is not satisfied.")
    return {
        "variation": degree * x / denominators[0],
        "slope_variation": degree * (degree - 1) * x / scale / denominators[1],
        "quadratic_remainder": Fraction(degree * (degree - 1), 2) * x**2 / denominators[2],
    }


def complete_majorants(N, mass, radius):
    budget = complete_budget(N, mass)
    return {name: budget * value for name, value in
            scalar_majorants(12 * N**4, 1 + mass, radius).items()}


def enclosure_implications(N, mass, radius, numerator, raw_slope,
                          determinant, trial_shift=None, eta=None):
    """Conditional arithmetic only: all intervals use the same fixed Z_mass^2."""
    assert radius >= 0 and -CAP <= mass - radius <= mass + radius <= CAP
    bounds = complete_majorants(N, mass, radius)
    numerator_upper = interval_abs_upper(numerator)
    slope_lower = interval_abs_lower(raw_slope)
    determinant_lower = interval_abs_lower(determinant) - bounds["variation"]
    taylor_margin = radius * slope_lower - numerator_upper - bounds["quadratic_remainder"]
    bracket = determinant_lower > 0 and taylor_margin > 0
    orientation = None
    if bracket:
        orientation = "negative_then_positive" if raw_slope[0] > 0 else "positive_then_negative"
    result = {
        "conditional_regular_bracket": bracket,
        "endpoint_orientation": orientation,
        "determinant_margin": determinant_lower,
        "taylor_margin": taylor_margin,
        "optional_stable_slope_margin": slope_lower - bounds["slope_variation"],
        "physical_candidate_verified": False,
    }
    if trial_shift is not None:
        assert abs(trial_shift) <= radius and eta is not None and eta > 0
        trial_bounds = complete_majorants(N, mass, abs(trial_shift))
        trial_lower = interval_abs_lower(determinant) - trial_bounds["variation"]
        trial_upper = (interval_abs_upper(linear_interval(numerator, raw_slope, trial_shift))
                       + trial_bounds["quadratic_remainder"])
        result["conditional_regular_residual"] = trial_lower > 0 and N * trial_upper < eta * trial_lower
        result["scaled_residual_upper"] = (N * trial_upper / trial_lower if trial_lower > 0 else None)
    return result


def main():
    groups = []

    # Exact finite sums independently check the three rational upper bounds.
    for degree in range(2, 13):
        for x in (Fraction(1, 2 * degree), Fraction(1, 3 * degree)):
            bounds = scalar_majorants(degree, Fraction(1), x)
            variation = sum(Fraction(comb(degree, k)) * x**k for k in range(1, degree + 1))
            quadratic = sum(Fraction(comb(degree, k)) * x**k for k in range(2, degree + 1))
            slope = degree * sum(Fraction(comb(degree - 1, k)) * x**k for k in range(1, degree))
            assert 0 <= variation <= bounds["variation"]
            assert 0 <= quadratic <= bounds["quadratic_remainder"]
            assert 0 <= slope <= bounds["slope_variation"]
    try:
        scalar_majorants(12, Fraction(1), Fraction(1))
    except ValueError:
        pass
    else:
        raise AssertionError("An invalid geometric-series domain was accepted.")
    groups.append("finite-binomial sums and rational majorant domain")

    N, mass, radius = 36, Fraction(0), Fraction(1, 10**80)
    budget = complete_budget(N, mass)
    assert integer_log_lower(N) == 3
    assert budget == 2**41 * 73**4 * 36**6
    assert 6 * N**4 == 10077696 and 12 * N**4 == 20155392

    # Auxiliary affine numerators; no gauge integral supplies these data.
    positive = enclosure_implications(N, mass, radius,
        (radius / 4, radius / 4), (Fraction(1), Fraction(1)), (Fraction(2), Fraction(3)))
    negative = enclosure_implications(N, mass, radius,
        (radius / 4, radius / 4), (Fraction(-1), Fraction(-1)), (Fraction(2), Fraction(3)))
    assert positive["conditional_regular_bracket"] and negative["conditional_regular_bracket"]
    assert positive["endpoint_orientation"] == "negative_then_positive"
    assert negative["endpoint_orientation"] == "positive_then_negative"
    assert abs(-radius / 4) < radius and abs(radius / 4) < radius
    missing_determinant = enclosure_implications(N, mass, radius,
        (Fraction(0), Fraction(0)), (Fraction(1), Fraction(1)), (Fraction(-1), Fraction(1)))
    exterior_root = enclosure_implications(N, mass, radius,
        (2 * radius, 2 * radius), (Fraction(1), Fraction(1)), (Fraction(2), Fraction(3)))
    zero_raw_slope = enclosure_implications(N, mass, radius,
        (radius / 4, radius / 4), (Fraction(0), Fraction(0)), (Fraction(2), Fraction(3)))
    assert not missing_determinant["conditional_regular_bracket"]
    assert not exterior_root["conditional_regular_bracket"]
    assert not zero_raw_slope["conditional_regular_bracket"]
    groups.append("both bracket orientations and strict determinant/slope guards")

    # A genuine improvement for the auxiliary affine quotient at a trial shift.
    slope = budget * (12 * N**4)
    value, determinant = slope * radius / 4, 2 * slope * radius
    eta, shift = Fraction(1, N), -radius / 4
    assert N * value / determinant == Fraction(N, 8) > eta
    residual = enclosure_implications(N, mass, radius,
        (value, value), (slope, slope), (determinant, determinant), shift, eta)
    assert value + shift * slope == 0
    assert residual["conditional_regular_residual"]
    assert 0 <= residual["scaled_residual_upper"] < eta
    singular = enclosure_implications(N, mass, radius,
        (value, value), (slope, slope), (Fraction(0), Fraction(0)), shift, eta)
    assert not singular["conditional_regular_residual"]
    assert singular["scaled_residual_upper"] is None
    for result in (positive, negative, missing_determinant, exterior_root,
                   zero_raw_slope, residual, singular):
        assert result["physical_candidate_verified"] is False
    groups.append("trial-shift residual implication and rejection of singular data")

    print(json.dumps({
        "passed": True,
        "exact_algebraic_groups": len(groups),
        "groups": groups,
        "actual_parameter_budget": {
            "N": N, "base_mass": "0", "prescribed_beta": "4 log 36",
            "proved_log_lower": "3", "raw_two_history_coefficient_budget": str(budget),
            "upper_mass_degree": 12 * N**4,
            "signed_candidate_anchors": "not evaluated",
        },
        "fixture_scope": "Auxiliary scalar-polynomial data; no physical integral evaluated.",
        "physical_candidate_verified": False,
        "claimed_score_increment": "0",
    }, indent=2))


if __name__ == "__main__":
    main()
