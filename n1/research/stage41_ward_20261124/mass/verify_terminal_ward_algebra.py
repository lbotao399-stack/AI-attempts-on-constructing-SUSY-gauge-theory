#!/usr/bin/env python3
"""Exact six-channel Ward algebra and numerical constants.

Only rational, commuting scalar polynomials are used. This is not a
fermion model, gauge integral, physical root certificate, or verification
of uniform blocked-output hypotheses. Every one of the six amplitudes
and every one of their mass derivatives is an independent indeterminate
in the symbolic checks. Python standard library only.
"""

from fractions import Fraction
import json
from pathlib import Path


def constant(value):
    value = Fraction(value)
    return {(): value} if value else {}


def variable(name):
    return {(name,): Fraction(1)}


def add(*polynomials):
    result = {}
    for polynomial in polynomials:
        for monomial, coefficient in polynomial.items():
            result[monomial] = result.get(monomial, Fraction(0)) + coefficient
    return {key: value for key, value in result.items() if value}


def scale(polynomial, value):
    return {key: coefficient * value for key, coefficient in polynomial.items()
            if coefficient * value}


def subtract(left, right):
    return add(left, scale(right, -1))


def multiply(*polynomials):
    result = constant(1)
    for polynomial in polynomials:
        updated = {}
        for left, left_coefficient in result.items():
            for right, right_coefficient in polynomial.items():
                monomial = tuple(sorted(left + right))
                updated[monomial] = updated.get(monomial, Fraction(0)) + (
                    left_coefficient * right_coefficient)
        result = {key: value for key, value in updated.items() if value}
    return result


def directional_derivative(polynomial, directions):
    result = {}
    for monomial, coefficient in polynomial.items():
        for index, name in enumerate(monomial):
            if name in directions:
                other = monomial[:index] + monomial[index + 1:]
                result = add(result, scale(multiply(
                    {other: Fraction(1)}, directions[name]), coefficient))
    return result


def evaluate(polynomial, values):
    total = Fraction(0)
    for monomial, coefficient in polynomial.items():
        for name in monomial:
            coefficient *= values[name]
        total += coefficient
    return total


def determinant(amplitudes):
    return subtract(multiply(amplitudes['c1'], amplitudes['t2']),
                    multiply(amplitudes['c2'], amplitudes['t1']))


def numerator(amplitudes):
    return subtract(multiply(amplitudes['s2'], amplitudes['t1']),
                    multiply(amplitudes['s1'], amplitudes['t2']))


def derivative_products(amplitudes, derivatives, pairs):
    result = {}
    for sign, left, right in pairs:
        result = add(result, scale(add(
            multiply(derivatives[left], amplitudes[right]),
            multiply(amplitudes[left], derivatives[right])), sign))
    return result


def telescoping_products(actual, reference, pairs):
    result = {}
    for sign, left, right in pairs:
        result = add(result, scale(add(
            multiply(subtract(actual[left], reference[left]), actual[right]),
            multiply(reference[left], subtract(actual[right], reference[right]))),
            sign))
    return result


def certify_margins(amplitude_cap, error, determinant_minimum,
                    left_margin, right_margin, ward_slope, slope_margin):
    return (amplitude_cap > 0 and error >= 0 and ward_slope > 0
            and 4 * amplitude_cap * error < determinant_minimum
            and 4 * amplitude_cap * error < min(left_margin, right_margin)
            and (64 + 16 * ward_slope) * amplitude_cap**3 * error < slope_margin)


def main():
    identities = []

    def identity(name, left, right):
        difference = subtract(left, right)
        assert not difference, (name, difference)
        identities.append({
            'name': name,
            'left_monomials': len(left),
            'right_monomials': len(right),
            'difference_monomials': 0,
        })

    names = ('s1', 's2', 't1', 't2', 'c1', 'c2')
    actual = {name: variable(name) for name in names}
    reference = {name: variable(name + '_0') for name in names}
    actual_derivatives = {name: variable('prime_' + name) for name in names}
    reference_derivatives = {
        name: variable('prime_' + name + '_0') for name in names}
    directions = {
        **{name: actual_derivatives[name] for name in names},
        **{name + '_0': reference_derivatives[name] for name in names},
    }
    determinant_pairs = ((1, 'c1', 't2'), (-1, 'c2', 't1'))
    numerator_pairs = ((1, 's2', 't1'), (-1, 's1', 't2'))
    actual_determinant = determinant(actual)
    reference_determinant = determinant(reference)
    actual_numerator = numerator(actual)
    reference_numerator = numerator(reference)
    determinant_difference = subtract(actual_determinant, reference_determinant)
    numerator_difference = subtract(actual_numerator, reference_numerator)
    identity('complete determinant difference', determinant_difference,
             telescoping_products(actual, reference, determinant_pairs))
    identity('complete numerator difference', numerator_difference,
             telescoping_products(actual, reference, numerator_pairs))

    actual_determinant_prime = directional_derivative(actual_determinant, directions)
    reference_determinant_prime = directional_derivative(reference_determinant, directions)
    actual_numerator_prime = directional_derivative(actual_numerator, directions)
    reference_numerator_prime = directional_derivative(reference_numerator, directions)
    identity('all determinant mass marks', actual_determinant_prime,
             derivative_products(actual, actual_derivatives, determinant_pairs))
    identity('all numerator mass marks', actual_numerator_prime,
             derivative_products(actual, actual_derivatives, numerator_pairs))
    identity('differentiated determinant comparison',
             subtract(actual_determinant_prime, reference_determinant_prime),
             directional_derivative(telescoping_products(
                 actual, reference, determinant_pairs), directions))
    identity('differentiated numerator comparison',
             subtract(actual_numerator_prime, reference_numerator_prime),
             directional_derivative(telescoping_products(
                 actual, reference, numerator_pairs), directions))

    ward_slope_symbol = variable('ward_slope')

    def slope_polynomial(value, derivative, det, det_derivative):
        return subtract(subtract(multiply(derivative, det),
                                 multiply(value, det_derivative)),
                        multiply(ward_slope_symbol, det, det))

    actual_slope = slope_polynomial(
        actual_numerator, actual_numerator_prime,
        actual_determinant, actual_determinant_prime)
    reference_slope = slope_polynomial(
        reference_numerator, reference_numerator_prime,
        reference_determinant, reference_determinant_prime)
    slope_difference = subtract(actual_slope, reference_slope)
    slope_telescoping = add(
        multiply(subtract(actual_numerator_prime, reference_numerator_prime),
                 actual_determinant),
        multiply(reference_numerator_prime, determinant_difference),
        scale(multiply(numerator_difference, actual_determinant_prime), -1),
        scale(multiply(reference_numerator,
                       subtract(actual_determinant_prime, reference_determinant_prime)), -1),
        scale(multiply(ward_slope_symbol, determinant_difference,
                       add(actual_determinant, reference_determinant)), -1),
    )
    identity('complete positive-slope polynomial comparison',
             slope_difference, slope_telescoping)

    common = variable('common_scalar')
    common_prime = variable('common_scalar_prime')
    weighted = {name: multiply(common, actual[name]) for name in names}
    weighted_determinant = determinant(weighted)
    weighted_numerator = numerator(weighted)
    identity('full determinant scalar normalization', weighted_determinant,
             multiply(common, common, actual_determinant))
    identity('full numerator scalar normalization', weighted_numerator,
             multiply(common, common, actual_numerator))
    weighted_directions = {**directions, 'common_scalar': common_prime}
    weighted_slope = slope_polynomial(
        weighted_numerator,
        directional_derivative(weighted_numerator, weighted_directions),
        weighted_determinant,
        directional_derivative(weighted_determinant, weighted_directions),
    )
    identity('all common-scalar mass derivatives cancel', weighted_slope,
             multiply(common, common, common, common, actual_slope))

    mass = variable('mass')
    defect = {
        'b1': scale(add(actual['s1'], multiply(mass, actual['c1'])), -1),
        'b2': scale(add(actual['s2'], multiply(mass, actual['c2'])), -1),
    }
    defect_numerator = subtract(multiply(defect['b1'], actual['t2']),
                                multiply(defect['b2'], actual['t1']))
    identity('complete Ward defect numerator', actual_numerator,
             add(defect_numerator, multiply(mass, actual_determinant)))
    full_mass_directions = {**directions, 'mass': constant(1)}
    identity('complete differentiated Ward defect numerator',
             actual_numerator_prime,
             add(directional_derivative(defect_numerator, full_mass_directions),
                 actual_determinant, multiply(mass, actual_determinant_prime)))

    # These are exact scalar inequalities at rational complete-channel
    # assignments. The symbolic identities above establish their algebra;
    # the written triangle-inequality proof establishes the universal bounds.
    rational_assignments = 0
    for seed in range(1, 257):
        error = Fraction(1, 32)
        values = {}
        for index, name in enumerate(names):
            base = Fraction(2 * ((seed + 7 * index) % 31) - 29, 64)
            derivative = Fraction(2 * ((5 * seed + 11 * index) % 31) - 29, 64)
            values[name + '_0'] = base
            values['prime_' + name + '_0'] = derivative
            values[name] = base + (-1 if (seed + index) % 2 else 1) * error
            values['prime_' + name] = derivative + (
                -1 if (seed + 2 * index) % 3 else 1) * error
        assert all(abs(value) <= 1 for value in values.values())
        for ward_slope in (Fraction(1, 2), Fraction(1), Fraction(3, 2)):
            values['ward_slope'] = ward_slope
            assert abs(evaluate(determinant_difference, values)) <= 4 * error
            assert abs(evaluate(numerator_difference, values)) <= 4 * error
            assert abs(evaluate(subtract(actual_determinant_prime,
                                        reference_determinant_prime), values)) <= 8 * error
            assert abs(evaluate(subtract(actual_numerator_prime,
                                        reference_numerator_prime), values)) <= 8 * error
            assert abs(evaluate(slope_difference, values)) <= (64 + 16 * ward_slope) * error
            rational_assignments += 1

    # Fully specified scalar channel data. These are not Wilson measures
    # or auxiliary physical models; both denominator orientations are tested.
    root_cases = []
    for sign in (-1, 1):
        for shift in (Fraction(-1, 4096), Fraction(1, 4096)):
            scalar_reference = {
                's1': scale(mass, -1), 's2': {}, 't1': {},
                't2': constant(sign), 'c1': constant(1), 'c2': {},
            }
            scalar_actual = {**scalar_reference,
                             's1': add(scale(mass, -1), constant(shift))}
            identity('oriented scalar reference numerator ' + str((sign, shift)),
                     numerator(scalar_reference), scale(mass, sign))
            identity('oriented scalar shifted numerator ' + str((sign, shift)),
                     numerator(scalar_actual),
                     scale(subtract(mass, constant(shift)), sign))
            error = abs(shift)
            assert certify_margins(Fraction(1), error, Fraction(1),
                                   Fraction(1, 4), Fraction(1, 4),
                                   Fraction(1, 2), Fraction(1, 2))
            root_shift_bound = 4 * error / (Fraction(1, 2) * (1 - 4 * error))
            assert abs(shift) <= root_shift_bound
            assert evaluate(numerator(scalar_actual), {'mass': shift}) == 0
            assert sign * evaluate(numerator(scalar_actual), {'mass': Fraction(-1, 4)}) < 0
            assert sign * evaluate(numerator(scalar_actual), {'mass': Fraction(1, 4)}) > 0
            root_cases.append({'determinant_sign': sign, 'exact_root': str(shift),
                               'root_shift_upper_bound': str(root_shift_bound)})

    rejects = {
        'zero determinant margin': not certify_margins(1, Fraction(1, 4096), 0,
                                                       Fraction(1, 4), Fraction(1, 4),
                                                       Fraction(1, 2), Fraction(1, 2)),
        'endpoint margin equality': not certify_margins(1, Fraction(1, 4096), 1,
                                                       Fraction(1, 1024), Fraction(1, 4),
                                                       Fraction(1, 2), Fraction(1, 2)),
        'slope margin equality': not certify_margins(1, Fraction(1, 4096), 1,
                                                    Fraction(1, 4), Fraction(1, 4),
                                                    Fraction(1, 2), Fraction(9, 512)),
        'nonpositive desired slope': not certify_margins(1, Fraction(1, 4096), 1,
                                                        Fraction(1, 4), Fraction(1, 4),
                                                        0, Fraction(1, 2)),
    }
    assert all(rejects.values())

    # The nonlinear free mass chart is checked without a Taylor expansion.
    grouping = variable('grouping')
    depth_factor = variable('depth_factor')
    free_denominator = add(constant(1), scale(
        multiply(subtract(grouping, constant(1)), mass), Fraction(1, 2)))
    microscopic_denominator = subtract(depth_factor, scale(multiply(
        subtract(depth_factor, constant(1)), mass), Fraction(1, 2)))
    next_microscopic_denominator = subtract(
        multiply(depth_factor, grouping, free_denominator),
        scale(multiply(subtract(multiply(depth_factor, grouping), constant(1)),
                       grouping, mass), Fraction(1, 2)))
    identity('complete nonlinear free mass reparameterization',
             multiply(grouping, mass, microscopic_denominator),
             multiply(mass, next_microscopic_denominator))

    # Every arithmetic constant used to make PR81(9) explicit.
    denominator = 146279772979200
    good_cost = 4 * 12 * 12 * 2
    bad_cost = 144 * 12 * 4 * 2
    assert good_cost == 1152
    assert bad_cost == 13824
    exponent = Fraction(33, 100) * Fraction(100, 401) * Fraction(99, 100) * 90
    assert exponent == Fraction(29403, 4010)
    assert exponent - Fraction(29, 4) == Fraction(661, 8020)
    normalized_prefactor = Fraction(2, 1) / (Fraction(3, 4) * Fraction(1, 2))
    assert normalized_prefactor == Fraction(16, 3)
    scaled_constant = (normalized_prefactor * bad_cost
                       * Fraction(100 * denominator, 99)
                       / (90 * denominator)**2)
    assert scaled_constant == Fraction(8192, 891 * denominator)
    assert scaled_constant == Fraction(1, 15910068081600)
    assert normalized_prefactor * bad_cost == 73728
    assert 24 * 18 * 6 * 4 == 10368
    assert Fraction(101, 100 * denominator) < Fraction(1, 100)
    assert 4 - Fraction(11, 2) == Fraction(-3, 2)
    assert Fraction(5) + 2 - Fraction(29, 4) == Fraction(-1, 4)
    assert 2 * Fraction(-1, 4) - 1 == Fraction(-3, 2)

    result = {
        'scope': 'Exact complete six-channel scalar algebra and rational constants only; no physical gauge integral, Wilson root or uniform-output certificate.',
        'human_operator': 'Li Botao',
        'ai_author': 'ChatGPT, GPT-6 Astra Pro, /root/mass',
        'task_issue': 104,
        'canonical_input': '510b290145227725715cff8cd36b0842652beb48',
        'physical_condition_input': '437bce05fdfb2d49052d14d78b1ffa0555028145',
        'ordered_limit_input': '43e9be571916c970549ea327bff3f362dd98b2b1',
        'symbolic_identities': identities,
        'independent_channel_and_mass_derivative_indeterminates': 24,
        'complete_rational_assignments': rational_assignments,
        'coefficient_bounds': {
            'quadratic_difference': 4,
            'first_derivative_difference': 8,
            'antisymmetric_derivative_product_difference': 64,
            'determinant_square_difference': 16,
        },
        'both_sign_root_cases': root_cases,
        'strict_margin_rejections': rejects,
        'ordered_limit_constants': {
            'good_channel_prefactor': good_cost,
            'bad_channel_prefactor': bad_cost,
            'exponent_lower_bound': str(exponent),
            'exponent_margin_over_29_over_4': str(exponent - Fraction(29, 4)),
            'normalization_prefactor': str(normalized_prefactor),
            'scaled_channel_constant': str(scaled_constant),
            'scaled_determinant_constant': str(2 * scaled_constant**2),
            'visibility_prefactor': 73728,
            'ordered_full_determinant_first_shell_coefficient': 10368,
        },
        'all_checks_passed': True,
    }
    output = Path(__file__).with_name('terminal_ward_algebra_certificate.json')
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({
        'symbolic_identities': len(identities),
        'complete_rational_assignments': rational_assignments,
        'both_sign_root_cases': len(root_cases),
        'strict_margin_rejections': len(rejects),
        'scaled_channel_constant': str(scaled_constant),
        'all_checks_passed': True,
    }, sort_keys=True))


if __name__ == '__main__':
    main()
