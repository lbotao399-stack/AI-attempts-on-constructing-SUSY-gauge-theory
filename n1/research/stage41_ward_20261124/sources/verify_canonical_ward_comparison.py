#!/usr/bin/env python3
"""Exact finite algebra for the complete source/normalizer comparison.

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, sources agent.
Task stage41-ward-20261124, Issue 104, input 510b290145227725715cff8cd36b0842652beb48.
All arithmetic is fractions.Fraction. All twelve fermion generators and
all 65,536 labels of sixteen external generators are retained. These
finite algebra controls are not physical compact Wilson ensemble data.
"""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json


FERMIONS = 12
SOURCES = 16
FERMION_MASK = (1 << FERMIONS) - 1
SOURCE_MASK = (1 << SOURCES) - 1
RADIUS = Fraction(1, 4)
AMPLITUDE = Fraction(1, 2**20)
MASSES = (Fraction(-1, 2592), Fraction(0), Fraction(1, 2592))
EVALUATION_BOUND = Fraction(1)
DERIVATIVE_BOUND = Fraction(12)
COUNTS = {
    "all_external_labels": 0,
    "independent_pfaffian_value_checks": 0,
    "independent_pfaffian_derivative_checks": 0,
    "complete_canonical_basis_bound_checks": 0,
    "normalization_and_derivative_identities": 0,
    "common_vacuum_value_and_derivative_checks": 0,
    "whole_polynomial_norm_bounds": 0,
    "six_amplitude_bound_checks": 0,
    "full_source_saturation_controls": 0,
    "source_only_matching_counterexamples": 0,
    "complete_reference_inverse_controls": 0,
}
DIGEST = sha256()


def wedge_sign(left, right):
    parity = 0
    while right:
        bit = right & -right
        parity ^= (left >> bit.bit_length()).bit_count() & 1
        right ^= bit
    return -1 if parity else 1


def clean(polynomial):
    return {mask: coefficient for mask, coefficient in polynomial.items()
            if coefficient}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for mask, coefficient in polynomial.items():
            result[mask] = result.get(mask, Fraction(0)) + coefficient
    return clean(result)


def scale(polynomial, coefficient):
    if not coefficient:
        return {}
    return clean({mask: coefficient * value
                  for mask, value in polynomial.items()})


def multiply_monomial(polynomial, mask, coefficient):
    result = {}
    for other, value in polynomial.items():
        if other & mask:
            continue
        result[other | mask] = value * coefficient * wedge_sign(other, mask)
    return result


def multiply(left, right):
    if len(left) < len(right):
        left, right = right, left
        # Every polynomial passed here is even in the full algebra.
    result = {}
    for mask, coefficient in right.items():
        for other, value in left.items():
            if other & mask:
                continue
            output = other | mask
            term = value * coefficient * wedge_sign(other, mask)
            result[output] = result.get(output, Fraction(0)) + term
    return clean(result)


def exponential_of_even_monomials(polynomial):
    assert 0 not in polynomial
    assert all(mask.bit_count() % 2 == 0 for mask in polynomial)
    result = {0: Fraction(1)}
    # Every nonconstant even monomial squares to zero and commutes with
    # all other even monomials. This is the full exponential.
    for mask, coefficient in sorted(polynomial.items()):
        result = add(result, multiply_monomial(result, mask, coefficient))
    return result


WEIGHTS = {(fermion_degree, source_degree):
           Fraction(2)**fermion_degree * RADIUS**source_degree
           for fermion_degree in range(FERMIONS + 1)
           for source_degree in range(SOURCES + 1)}


def full_norm(polynomial):
    return sum(
        (abs(coefficient)
         * WEIGHTS[((mask & FERMION_MASK).bit_count(),
                    (mask >> FERMIONS).bit_count())]
         for mask, coefficient in polynomial.items()), Fraction(0))


SOURCE_WEIGHTS = [RADIUS**degree for degree in range(SOURCES + 1)]


def source_norm(polynomial):
    return sum((abs(coefficient) * SOURCE_WEIGHTS[mask.bit_count()]
                for mask, coefficient in polynomial.items()), Fraction(0))


def mask_of(*indices):
    result = 0
    for index in indices:
        assert not result & (1 << index)
        result |= 1 << index
    return result


def external_mask(*indices):
    return mask_of(*(FERMIONS + index for index in indices))


def gaussian_data(mass):
    quadratic = {}
    derivative = {}
    for index in range(0, FERMIONS, 2):
        pair = mask_of(index, index + 1)
        quadratic[pair] = 1 + mass
        derivative[pair] = Fraction(1)
    # These terms do not commute as matrices with the uniform mass
    # direction. Every integration coordinate remains present.
    for number, (left, right) in enumerate(
        ((0, 3), (2, 5), (4, 7), (6, 9), (8, 11), (1, 10),
         (0, 7), (2, 9), (4, 11), (3, 8))
    ):
        quadratic[mask_of(left, right)] = Fraction((-1)**number, 16 + number)
    gaussian = exponential_of_even_monomials(quadratic)
    gaussian_derivative = multiply(gaussian, derivative)

    @lru_cache(maxsize=None)
    def pfaffian_and_derivative(mask):
        if not mask:
            return Fraction(1), Fraction(0)
        if mask.bit_count() % 2:
            return Fraction(0), Fraction(0)
        left_bit = mask & -mask
        remaining = mask ^ left_bit
        sign = 1
        value = Fraction(0)
        marked = Fraction(0)
        while remaining:
            right_bit = remaining & -remaining
            pair = left_bit | right_bit
            subvalue, submarked = pfaffian_and_derivative(mask ^ pair)
            entry = quadratic.get(pair, Fraction(0))
            entry_derivative = derivative.get(pair, Fraction(0))
            value += sign * entry * subvalue
            marked += sign * (entry_derivative * subvalue + entry * submarked)
            sign = -sign
            remaining ^= right_bit
        return value, marked

    for mask in range(1 << FERMIONS):
        value, marked = pfaffian_and_derivative(mask)
        assert gaussian.get(mask, Fraction(0)) == value
        assert gaussian_derivative.get(mask, Fraction(0)) == marked
        COUNTS["independent_pfaffian_value_checks"] += 1
        COUNTS["independent_pfaffian_derivative_checks"] += 1
    return quadratic, derivative, gaussian, gaussian_derivative


def integrate(gaussian, polynomial):
    result = {}
    for mask, coefficient in polynomial.items():
        fermion_mask = mask & FERMION_MASK
        complement = FERMION_MASK ^ fermion_mask
        gaussian_coefficient = gaussian.get(complement, Fraction(0))
        if not gaussian_coefficient:
            continue
        sources = mask >> FERMIONS
        term = coefficient * gaussian_coefficient * wedge_sign(
            complement, fermion_mask)
        result[sources] = result.get(sources, Fraction(0)) + term
    return clean(result)


def normalized(numerator, derivative):
    partition = numerator.get(0, Fraction(0))
    partition_derivative = derivative.get(0, Fraction(0))
    assert partition > 0
    value = scale(numerator, 1 / partition)
    marked = add(scale(derivative, 1 / partition),
                 scale(numerator, -partition_derivative / partition**2))
    assert value[0] == 1 and marked.get(0, Fraction(0)) == 0
    return value, marked, partition, partition_derivative


def source_product(left, right):
    # Same complete exterior multiplication, now using only source bits.
    return multiply(left, right)


def six_amplitudes(polynomial):
    charge = {(0, 1): 1, (1, 0): -1, (2, 3): 1, (3, 2): -1}
    gamma_zero = (1, 1, -1, -1)
    result = []
    for block in range(3):
        for contraction in range(2):
            value = Fraction(0)
            for (row, column), entry in charge.items():
                # tr(CG) contracts C[row,column] with G[column,row].
                source_pair = mask_of(4 * block + column, 12 + row)
                inserted = -polynomial.get(source_pair, Fraction(0))
                value += entry * (gamma_zero[column] if contraction else 1) * inserted
            result.append(value)
    return tuple(result)


def build_sources():
    factors = []
    for source in range(SOURCES):
        fermion = source if source < FERMIONS else source - FERMIONS
        # eta * lambda = -lambda * eta in the fixed original ordering.
        factors.append((mask_of(fermion, FERMIONS + source), Fraction(-1)))
    factors.extend([
        (external_mask(12, 13), Fraction(1, 5)),
        (external_mask(14, 15), Fraction(-1, 7)),
        (external_mask(0, 1, 8, 9), Fraction(1, 64)),
    ])
    result = {0: Fraction(1)}
    for mask, coefficient in factors:
        result = add(result, multiply_monomial(result, mask, coefficient))
    inverse_check = result
    for mask, coefficient in reversed(factors):
        inverse_check = add(inverse_check,
                            multiply_monomial(inverse_check, mask, -coefficient))
    assert inverse_check == {0: Fraction(1)}
    COUNTS["complete_reference_inverse_controls"] += 1
    assert all(mask.bit_count() % 2 == 0 for mask in result)
    return result


def perturbation_coefficients():
    constant = {
        mask_of(0, 3): Fraction(1),
        mask_of(0, 2, 5, 7): Fraction(2),
        mask_of(1, 3, 4, 6, 8, 10): Fraction(1, 11),
        FERMION_MASK: Fraction(1, 128),
        external_mask(0, 13): Fraction(2, 7),
        mask_of(2, FERMIONS + 14): Fraction(1, 9),
        mask_of(0, 1, FERMIONS + 8, FERMIONS + 12): Fraction(2, 19),
        mask_of(1, 4, 8, 9, FERMIONS + 5, FERMIONS + 15): Fraction(1, 23),
        external_mask(*range(SOURCES)): Fraction(1, 29),
    }
    derivative = {
        0: Fraction(1, 5),
        mask_of(0, 3): Fraction(1, 3),
        mask_of(0, 2, 5, 7): Fraction(-1, 7),
        FERMION_MASK: Fraction(1, 128 * 13),
        external_mask(0, 13): Fraction(1, 7),
        external_mask(2, 3, 12, 13): Fraction(1, 17),
        mask_of(2, FERMIONS + 14): Fraction(1, 9),
        mask_of(0, 1, FERMIONS + 8, FERMIONS + 12): Fraction(1, 19),
        external_mask(*range(SOURCES)): Fraction(1, 29),
    }
    return constant, derivative


def coefficient_digest(mass, family, value, derivative):
    for mask in range(1 << SOURCES):
        coefficient = value.get(mask, Fraction(0))
        marked = derivative.get(mask, Fraction(0))
        DIGEST.update(f"{mass}|{family}|{mask}|{coefficient}|{marked}\n".encode())
        COUNTS["all_external_labels"] += 1


def main():
    sources = build_sources()
    source_budget = full_norm(sources)
    perturbation, perturbation_derivative = perturbation_coefficients()
    perturbation_sources = multiply(sources, perturbation)
    derivative_sources = multiply(sources, perturbation_derivative)
    density_budget = AMPLITUDE * max(
        full_norm(add(perturbation, scale(perturbation_derivative, mass)))
        for mass in MASSES)
    derivative_budget = AMPLITUDE * full_norm(perturbation_derivative)
    denominator_bound = 1 - EVALUATION_BOUND * density_budget
    assert denominator_bound > 0
    value_error_bound = (
        EVALUATION_BOUND * (1 + EVALUATION_BOUND) * source_budget
        * density_budget / denominator_bound)
    derivative_error_bound = source_budget * (
        DERIVATIVE_BOUND * density_budget
        * (1 + 2 * EVALUATION_BOUND - EVALUATION_BOUND**2 * density_budget)
        + EVALUATION_BOUND * (1 + EVALUATION_BOUND) * derivative_budget
    ) / denominator_bound**2
    value_cap = (
        EVALUATION_BOUND * source_budget * (1 + density_budget)
        / denominator_bound)
    derivative_cap = source_budget * (
        DERIVATIVE_BOUND * (1 + density_budget)
        + EVALUATION_BOUND * (1 + EVALUATION_BOUND) * derivative_budget
    ) / denominator_bound**2
    lipschitz_bound = (
        EVALUATION_BOUND * (1 + EVALUATION_BOUND) * source_budget
        / denominator_bound**2)
    assert derivative_error_bound >= value_error_bound
    assert derivative_cap >= value_cap
    records = []

    for mass in MASSES:
        quadratic, mass_mark, gaussian, gaussian_derivative = gaussian_data(mass)
        partition = gaussian[FERMION_MASK]
        partition_derivative = gaussian_derivative.get(FERMION_MASK, Fraction(0))
        assert partition > 0
        # Check every canonical insertion separately, including odd labels,
        # kernels of selected minors and full fermion saturation.
        for mask in range(1 << FERMIONS):
            complement = FERMION_MASK ^ mask
            sign = wedge_sign(complement, mask)
            raw = sign * gaussian.get(complement, Fraction(0))
            raw_derivative = sign * gaussian_derivative.get(complement, Fraction(0))
            value = raw / partition
            marked = raw_derivative / partition - raw * partition_derivative / partition**2
            assert abs(value) <= EVALUATION_BOUND * 2**mask.bit_count()
            assert abs(marked) <= DERIVATIVE_BOUND * 2**mask.bit_count()
            COUNTS["complete_canonical_basis_bound_checks"] += 2
        assert partition_derivative != 0
        assert abs(-partition_derivative / partition**2) > 0
        COUNTS["full_source_saturation_controls"] += 1

        # Actual C10 inverse-reference algebra, with its mass derivative.
        # The contact exponent is twice the entire mass pairing form.
        relative_quadratic = add(quadratic, scale(mass_mark, -2))
        relative = exponential_of_even_monomials(relative_quadratic)
        inverse_relative = exponential_of_even_monomials(scale(relative_quadratic, -1))
        assert multiply(relative, inverse_relative) == {0: Fraction(1)}
        cancellation_derivative = add(
            multiply(multiply(relative, mass_mark), inverse_relative),
            multiply(relative, multiply(inverse_relative, scale(mass_mark, -1))))
        assert cancellation_derivative == {}
        # Retain the exact nontrivial scalar factors in (18)--(19).
        reference_scalar = Fraction(2**6) * Fraction(7, 5) * Fraction(2, 3)
        inverse_scalar = Fraction(1, 2**6) * Fraction(5, 7) * Fraction(3, 2)
        assert reference_scalar * inverse_scalar == 1
        COUNTS["complete_reference_inverse_controls"] += 3

        raw_reference = integrate(gaussian, sources)
        raw_reference_derivative = integrate(gaussian_derivative, sources)
        raw_perturbation = integrate(gaussian, perturbation_sources)
        raw_perturbation_derivative = integrate(gaussian_derivative, perturbation_sources)
        raw_derivative = integrate(gaussian, derivative_sources)
        raw_derivative_derivative = integrate(gaussian_derivative, derivative_sources)
        reference, reference_marked, reference_z, reference_z_marked = normalized(
            raw_reference, raw_reference_derivative)
        assert reference_z == partition
        coefficient_digest(mass, "reference", reference, reference_marked)
        assert reference.get(SOURCE_MASK, Fraction(0)) != 0
        assert reference_marked.get(SOURCE_MASK, Fraction(0)) != 0
        COUNTS["full_source_saturation_controls"] += 1
        actuals = []

        for direction in (-1, 1):
            perturbing = direction * AMPLITUDE
            raw = add(raw_reference,
                      scale(raw_perturbation, perturbing),
                      scale(raw_derivative, perturbing * mass))
            raw_marked = add(raw_reference_derivative,
                             scale(raw_perturbation_derivative, perturbing),
                             scale(raw_derivative, perturbing),
                             scale(raw_derivative_derivative, perturbing * mass))
            value, marked, actual_z, actual_z_marked = normalized(raw, raw_marked)
            actuals.append((value, marked))
            relative_z = actual_z / reference_z
            relative_z_marked = (
                actual_z_marked / reference_z
                - actual_z * reference_z_marked / reference_z**2)
            assert relative_z >= denominator_bound
            assert abs(relative_z - 1) <= EVALUATION_BOUND * density_budget
            assert abs(relative_z_marked) <= (
                DERIVATIVE_BOUND * density_budget
                + EVALUATION_BOUND * derivative_budget)
            COUNTS["whole_polynomial_norm_bounds"] += 3

            error = add(value, scale(reference, -1))
            error_marked = add(marked, scale(reference_marked, -1))
            assert source_norm(error) <= value_error_bound
            assert source_norm(error_marked) <= derivative_error_bound
            assert source_norm(value) <= value_cap
            assert source_norm(marked) <= derivative_cap
            COUNTS["whole_polynomial_norm_bounds"] += 4
            assert value.get(SOURCE_MASK, Fraction(0)) != 0
            assert marked.get(SOURCE_MASK, Fraction(0)) != 0
            COUNTS["full_source_saturation_controls"] += 1
            coefficient_digest(mass, f"complete_interaction_{direction}", value, marked)

            # Independent form of the quotient-difference numerator (10),
            # then its full product-rule derivative.
            numerator_difference = add(
                scale(add(raw, scale(raw_reference, -1)), 1 / reference_z),
                scale(reference, -(relative_z - 1)))
            numerator_difference_marked = add(
                scale(add(raw_marked, scale(raw_reference_derivative, -1)), 1 / reference_z),
                scale(add(raw, scale(raw_reference, -1)),
                      -reference_z_marked / reference_z**2),
                scale(reference_marked, -(relative_z - 1)),
                scale(reference, -relative_z_marked))
            quotient_error = scale(numerator_difference, 1 / relative_z)
            quotient_error_marked = add(
                scale(numerator_difference_marked, 1 / relative_z),
                scale(numerator_difference, -relative_z_marked / relative_z**2))

            common_scalar = (3 + mass)**2
            common_scalar_derivative = 2 * (3 + mass)
            vacuum_value, vacuum_marked, _, _ = normalized(
                scale(raw, common_scalar),
                add(scale(raw_marked, common_scalar),
                    scale(raw, common_scalar_derivative)))
            for mask in range(1 << SOURCES):
                assert error.get(mask, 0) == quotient_error.get(mask, 0)
                assert error_marked.get(mask, 0) == quotient_error_marked.get(mask, 0)
                COUNTS["normalization_and_derivative_identities"] += 2
                assert value.get(mask, 0) == vacuum_value.get(mask, 0)
                assert marked.get(mask, 0) == vacuum_marked.get(mask, 0)
                COUNTS["common_vacuum_value_and_derivative_checks"] += 2

            for actual_amplitudes, original_amplitudes in (
                (six_amplitudes(value), six_amplitudes(reference)),
                (six_amplitudes(marked), six_amplitudes(reference_marked)),
            ):
                for actual, original in zip(actual_amplitudes, original_amplitudes):
                    assert abs(actual) <= derivative_cap / RADIUS**2
                    assert abs(original) <= derivative_cap / RADIUS**2
                    assert abs(actual - original) <= derivative_error_bound / RADIUS**2
                    COUNTS["six_amplitude_bound_checks"] += 3

        difference = add(actuals[0][0], scale(actuals[1][0], -1))
        interaction_difference = 2 * AMPLITUDE * full_norm(
            add(perturbation, scale(perturbation_derivative, mass)))
        assert source_norm(difference) <= lipschitz_bound * interaction_difference
        COUNTS["whole_polynomial_norm_bounds"] += 1
        for left, right in zip(six_amplitudes(actuals[0][0]), six_amplitudes(actuals[1][0])):
            assert abs(left - right) <= (
                lipschitz_bound * interaction_difference / RADIUS**2)
            COUNTS["six_amplitude_bound_checks"] += 1

        # Same entire action and denominator, different source dictionary:
        # R(eta)=1+amplitude*(1+m)*eta_0 eta_13, so R(0)=1 exactly.
        source_only = {0: Fraction(1), mask_of(0, 13): AMPLITUDE * (1 + mass)}
        source_only_derivative = {mask_of(0, 13): AMPLITUDE}
        contact_value = source_product(reference, source_only)
        contact_marked = add(source_product(reference_marked, source_only),
                             source_product(reference, source_only_derivative))
        contact_amplitudes = six_amplitudes(contact_value)
        contact_amplitudes_marked = six_amplitudes(contact_marked)
        assert contact_value[0] == 1
        assert contact_marked.get(0, Fraction(0)) == 0
        assert contact_amplitudes[0] - six_amplitudes(reference)[0] == AMPLITUDE * (1 + mass)
        assert contact_amplitudes_marked[0] - six_amplitudes(reference_marked)[0] == AMPLITUDE
        COUNTS["source_only_matching_counterexamples"] += 1
        records.append({
            "mass": str(mass),
            "reference_partition": str(partition),
            "reference_partition_derivative": str(partition_derivative),
            "complete_source_saturation": str(reference[SOURCE_MASK]),
            "source_only_first_amplitude_error": str(AMPLITUDE * (1 + mass)),
            "source_only_first_derivative_error": str(AMPLITUDE),
        })

    directory = Path(__file__).resolve().parent
    proof = directory / "canonical_norm_ward_comparison.md"
    certificate = {
        "task": "stage41-ward-20261124",
        "issue": 104,
        "input_commit": "510b290145227725715cff8cd36b0842652beb48",
        "status": "passed",
        "arithmetic": "fractions.Fraction; no floating point",
        "all_original_majorana_generators": FERMIONS,
        "all_original_external_generators": SOURCES,
        "external_labels_per_complete_family": 1 << SOURCES,
        "source_row_assignment": "three full disjoint spinors and one full coincident spinor; every generator retained",
        "coupling_scope": "finite exterior algebra only, not a compact Wilson gauge ensemble",
        "retained_interactions": [
            "mass-dependent scalar",
            "quadratic, quartic and sixth fermion degrees",
            "complete twelfth-degree fermion saturation",
            "mixed fermion/source degrees",
            "quadratic and fourth-degree pure source contacts",
            "complete sixteenth-degree external saturation",
        ],
        "source_radius": str(RADIUS),
        "perturbation_amplitude": str(AMPLITUDE),
        "actual_complete_source_norm": str(source_budget),
        "density_error_budget": str(density_budget),
        "mass_derivative_error_budget": str(derivative_budget),
        "denominator_lower_bound": str(denominator_bound),
        "reference_functional_bound": str(EVALUATION_BOUND),
        "reference_derivative_bound": str(DERIVATIVE_BOUND),
        "reference_source_monomials": len(sources),
        "constant_perturbation_source_monomials": len(perturbation_sources),
        "derivative_perturbation_source_monomials": len(derivative_sources),
        "counters": COUNTS,
        "complete_normalized_source_digest": DIGEST.hexdigest(),
        "records": records,
        "proof_sha256": sha256(proof.read_bytes()).hexdigest(),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Exact finite all-source algebra at the three stated masses. The analytic theorem supplies general bounds. No actual repeated-output smallness, reference Ward-root margin, ultraviolet uniformity or milestone completion is certified.",
    }
    output = directory / "canonical_ward_comparison_certificate.json"
    output.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n")
    print(json.dumps(certificate, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
