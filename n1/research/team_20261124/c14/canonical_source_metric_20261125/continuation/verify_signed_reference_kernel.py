#!/usr/bin/env python3
"""Exact finite checks for signed_reference_kernel_normalization.md.

This checks algebra and a full twelve-generator auxiliary Grassmann integral.
It is not a lattice simulation or a proof of the imported analytic estimates.
No physical mode, source degree, or signed quadrature state is removed.
"""

from fractions import Fraction
from pathlib import Path
import hashlib
import json

import sympy as sp


def exact(value):
    return str(value)


def exterior_multiply(left, right):
    result = {}
    for left_mask, left_value in left.items():
        for right_mask, right_value in right.items():
            if left_mask & right_mask:
                continue
            parity = 0
            remaining = left_mask
            while remaining:
                lowest = remaining & -remaining
                parity ^= (right_mask & (lowest - 1)).bit_count() & 1
                remaining ^= lowest
            value = left_value * right_value
            if parity:
                value = -value
            mask = left_mask | right_mask
            result[mask] = result.get(mask, Fraction()) + value
    return {mask: value for mask, value in result.items() if value}


def exterior_add(left, right, scale=Fraction(1)):
    result = dict(left)
    for mask, value in right.items():
        result[mask] = result.get(mask, Fraction()) + scale * value
    return {mask: value for mask, value in result.items() if value}


def exterior_scale(polynomial, scale):
    return {mask: value * scale for mask, value in polynomial.items() if value * scale}


def canonical_norm(polynomial, majorana_generators=0, majorana_radius=Fraction(1)):
    majorana_mask = (1 << majorana_generators) - 1
    return sum(
        abs(value) * majorana_radius ** (mask & majorana_mask).bit_count()
        for mask, value in polynomial.items()
    )


def complete_left_source(majorana_generators):
    result = {0: Fraction(1)}
    for coordinate in range(majorana_generators):
        # Canonical order is lambda first, eta second, so eta*lambda has sign -.
        mask = (1 << coordinate) | (1 << (majorana_generators + coordinate))
        result = exterior_multiply(result, {0: Fraction(1), mask: Fraction(-1)})
    return result


def complete_gaussian(pair_coefficients):
    result = {0: Fraction(1)}
    for pair, value in enumerate(pair_coefficients):
        mask = (1 << (2 * pair)) | (1 << (2 * pair + 1))
        result = exterior_multiply(result, {0: Fraction(1), mask: -value})
    return result


def oriented_berezin_integral(polynomial, majorana_generators):
    mask = (1 << majorana_generators) - 1
    orientation = (-1) ** (majorana_generators // 2)
    return {
        coefficient_mask >> majorana_generators: orientation * value
        for coefficient_mask, value in polynomial.items()
        if coefficient_mask & mask == mask
    }


def expected_complete_source(pair_coefficients):
    result = {0: Fraction(1)}
    for pair, value in enumerate(pair_coefficients):
        mask = (1 << (2 * pair)) | (1 << (2 * pair + 1))
        result = exterior_multiply(result, {0: value, mask: Fraction(1)})
    return result


def main():
    report = {
        "scope": "Exact algebra and a finite full-source auxiliary quadrature only",
        "human_operator": "Li Botao",
        "ai_author": "ChatGPT, GPT-6 Astra Pro; /root/quartic_full_space_review",
        "source_commit": "e51bd277c53871d6c9575017e9c8592c8a33c8f2",
        "all_majorana_coordinates_retained": True,
        "all_signed_and_zero_fibers_retained": True,
    }

    # Inherited positive constants: verify the exact coupling/error conversion.
    g, energy, flat, t, s, pf_error = sp.symbols("g energy flat t s pf_error", positive=True)
    dimension = sp.symbols("dimension", integer=True, positive=True)
    gstar = sp.sqrt(2 * sp.E * energy) * (flat * (t * s) ** dimension / (2 * pf_error)) ** 2
    error_ratio = pf_error * s ** (-dimension) * (g ** 2 / (2 * sp.E * energy)) ** sp.Rational(1, 4) / (flat * t ** dimension)
    assert sp.simplify(error_ratio - sp.sqrt(g / gstar) / 2) == 0

    # The actual flat integral may exceed its lower bound.
    actual, lower, error = sp.symbols("actual lower error", positive=True)
    monotone_difference = (actual + error) / (actual - error) - (lower + error) / (lower - error)
    assert sp.simplify(monotone_difference - 2 * error * (lower - actual) / ((actual - error) * (lower - error))) == 0

    kernel_min, oscillation = sp.symbols("kernel_min oscillation", positive=True)
    kernel_max = kernel_min * oscillation
    relative_error = sp.symbols("relative_error", positive=True)
    negative_fraction = relative_error / (1 - relative_error)
    lower_bound = kernel_min - (kernel_max - kernel_min) * negative_fraction
    upper_bound = kernel_max + (kernel_max - kernel_min) * negative_fraction
    assert sp.simplify(lower_bound - kernel_min * (1 - oscillation * relative_error) / (1 - relative_error)) == 0
    assert sp.simplify(upper_bound - kernel_max * (1 - relative_error / oscillation) / (1 - relative_error)) == 0
    threshold = 1 / (2 * oscillation)
    lower_slack = sp.factor(lower_bound.subs(relative_error, threshold) - kernel_min / 2)
    upper_slack = sp.factor(kernel_max + kernel_min / 2 - upper_bound.subs(relative_error, threshold))
    assert sp.simplify(lower_slack - kernel_min / (2 * (2 * oscillation - 1))) == 0
    assert sp.simplify(upper_slack - lower_slack) == 0
    # Both are positive for oscillation >= 1. Error monotonicity then proves
    # the whole interval 0 <= relative_error <= 1/(2*oscillation).
    assert sp.simplify(sp.diff(lower_bound, relative_error) + (kernel_max - kernel_min) / (1 - relative_error) ** 2) == 0
    assert sp.simplify(sp.diff(upper_bound, relative_error) - (kernel_max - kernel_min) / (1 - relative_error) ** 2) == 0
    outgoing_volume, width = sp.symbols("outgoing_volume width", positive=True)
    oscillation_value = sp.exp(32 * outgoing_volume / width ** 2)
    assert sp.simplify(sp.sqrt(sp.exp(-64 * outgoing_volume / width ** 2)) / 2 - 1 / (2 * oscillation_value)) == 0
    report["symbolic_checks"] = {
        "error_to_coupling_identity": True,
        "actual_flat_integral_monotonicity": True,
        "signed_kernel_lower_and_upper_algebra": True,
        "half_kernel_bound_slack_at_threshold": exact(lower_slack),
        "three_halves_kernel_bound_slack_at_threshold": exact(upper_slack),
        "coupling_threshold_identity": True,
    }

    # Three incoming quadrature states have strictly positive scalar weights.
    # Their full 12x12 skew matrices have six intact pairs. The first pair
    # takes the displayed values; all five other pairs have coefficient one.
    weights = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
    first_pairs = [Fraction(4), Fraction(-1, 2), Fraction(0)]
    flat_pfaffians = [Fraction(4), Fraction(0), Fraction(0)]
    outgoing_haar = [Fraction(1, 2), Fraction(1, 2)]
    kernels = [
        [Fraction(2, 3), Fraction(4, 3), Fraction(1)],
        [Fraction(4, 3), Fraction(2, 3), Fraction(1)],
    ]
    assert sum(weights) == sum(outgoing_haar) == 1
    for incoming in range(3):
        assert sum(outgoing_haar[outgoing] * kernels[outgoing][incoming] for outgoing in range(2)) == 1
    assert min(value for row in kernels for value in row) == Fraction(2, 3)
    assert max(value for row in kernels for value in row) == Fraction(4, 3)

    source = complete_left_source(12)
    input_source_norm = canonical_norm(source, 12, Fraction(1, 2))
    assert input_source_norm == Fraction(3, 2) ** 12
    source_integrals = []
    for first_pair in first_pairs:
        pairs = [first_pair] + [Fraction(1)] * 5
        integral = oriented_berezin_integral(exterior_multiply(complete_gaussian(pairs), source), 12)
        expected = expected_complete_source(pairs)
        # Check every one of the 4096 external coefficient labels, including
        # all exact zeros and the fully saturated monomial.
        for coefficient in range(1 << 12):
            assert integral.get(coefficient, Fraction()) == expected.get(coefficient, Fraction())
        assert integral.get(0, Fraction()) == first_pair
        assert integral[(1 << 12) - 1] == 1
        source_integrals.append(integral)

    signed_mass = sum(weight * first for weight, first in zip(weights, first_pairs))
    absolute_mass = sum(weight * abs(first) for weight, first in zip(weights, first_pairs))
    flat_mass = sum(weight * value for weight, value in zip(weights, flat_pfaffians))
    error_mass = sum(weight * abs(first - comparison) for weight, first, comparison in zip(weights, first_pairs, flat_pfaffians))
    negative_mass = sum(weight * max(-first, Fraction()) for weight, first in zip(weights, first_pairs))
    assert (flat_mass, error_mass, signed_mass, absolute_mass, negative_mass) == (Fraction(1), Fraction(1, 8), Fraction(7, 8), Fraction(9, 8), Fraction(1, 8))
    assert absolute_mass / signed_mass == (flat_mass + error_mass) / (flat_mass - error_mass) == Fraction(9, 7)

    outgoing_polynomials = []
    for outgoing in range(2):
        polynomial = {}
        for incoming in range(3):
            polynomial = exterior_add(polynomial, source_integrals[incoming], weights[incoming] * kernels[outgoing][incoming])
        outgoing_polynomials.append(polynomial)
    outgoing_masses = [polynomial[0] for polynomial in outgoing_polynomials]
    normalized_marginals = [value / signed_mass for value in outgoing_masses]
    assert outgoing_masses == [Fraction(1, 2), Fraction(5, 4)]
    assert normalized_marginals == [Fraction(4, 7), Fraction(10, 7)]
    assert sum(weight * marginal for weight, marginal in zip(outgoing_haar, normalized_marginals)) == 1
    sharp_lower = Fraction(2, 3) - Fraction(2, 3) * negative_mass / signed_mass
    sharp_upper = Fraction(4, 3) + Fraction(2, 3) * negative_mass / signed_mass
    assert normalized_marginals == [sharp_lower, sharp_upper]

    complete_source_norms = []
    top_coefficients = []
    for outgoing, polynomial in enumerate(outgoing_polynomials):
        normalized = exterior_scale(polynomial, 1 / outgoing_masses[outgoing])
        complete_source_norms.append(canonical_norm(normalized))
        top_coefficients.append(normalized[(1 << 12) - 1])
        assert normalized[0] == 1
        assert len(normalized) == 64
    assert complete_source_norms == [Fraction(96), Fraction(288, 5)]
    assert top_coefficients == [Fraction(2), Fraction(4, 5)]

    # Apply the full source bound with M=4, n=6, flat lower mass=1.
    terminal_constant = 2 * Fraction(4) ** 6
    complete_conditional_bound = 2 * Fraction(2) * terminal_constant * input_source_norm
    assert complete_conditional_bound == 4251528
    assert all(value <= complete_conditional_bound for value in complete_source_norms)

    # A zero vacuum fiber still contributes every saturating source sector.
    zero_fiber = exterior_scale(source_integrals[2], weights[2] / signed_mass)
    assert zero_fiber.get(0, Fraction()) == 0
    assert zero_fiber[(1 << 12) - 1] == Fraction(4, 7)
    assert canonical_norm(zero_fiber) == Fraction(128, 7)
    assert canonical_norm(zero_fiber) <= terminal_constant * input_source_norm * weights[2]

    # Full-history source identity after integration of the outgoing variables.
    direct = {}
    for incoming in range(3):
        direct = exterior_add(direct, source_integrals[incoming], weights[incoming])
    repeated = {}
    for outgoing in range(2):
        repeated = exterior_add(repeated, outgoing_polynomials[outgoing], outgoing_haar[outgoing])
    assert direct == repeated
    report["finite_complete_source_check"] = {
        "original_majorana_generators": 12,
        "external_generators": 12,
        "all_external_coefficient_labels_checked_per_fiber": 4096,
        "incoming_scalar_weights": list(map(exact, weights)),
        "full_pfaffians": list(map(exact, first_pairs)),
        "comparison_flat_mean": exact(flat_mass),
        "absolute_error_mean": exact(error_mass),
        "signed_partition": exact(signed_mass),
        "absolute_partition": exact(absolute_mass),
        "exact_average_sign_inverse": exact(absolute_mass / signed_mass),
        "outgoing_normalized_gauge_marginals": list(map(exact, normalized_marginals)),
        "sharp_signed_kernel_bounds_attained": True,
        "full_source_norms_conditioned_on_outgoing_gauge": list(map(exact, complete_source_norms)),
        "fully_saturated_conditional_coefficients": list(map(exact, top_coefficients)),
        "complete_source_input_norm_at_half_radius": exact(input_source_norm),
        "complete_conditional_bound": exact(complete_conditional_bound),
        "zero_fiber_vacuum_contribution": "0",
        "zero_fiber_fully_saturated_normalized_contribution": "4/7",
        "zero_fiber_complete_normalized_source_norm": "128/7",
        "all_degree_normalized_kernel_identity": True,
    }

    script_bytes = Path(__file__).read_bytes()
    report["script_sha256"] = hashlib.sha256(script_bytes).hexdigest()
    report["status"] = "passed"
    destination = Path(__file__).with_name("signed_reference_kernel_certificate.json")
    destination.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
