#!/usr/bin/env python3
"""Read-only replay of the reviewed color algebra and exact interval arithmetic.

The large full-volume integer sums and their error totals are read as pinned
certificate inputs here. This review does not claim to recompute those sums.
Only this acceptance directory receives output.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def interval(value):
    return Fraction(value['lower']), Fraction(value['upper'])


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def multiply(left, right):
    values = tuple(a * b for a in left for b in right)
    return min(values), max(values)


def scalar_multiply(number, bounds):
    values = (number * bounds[0], number * bounds[1])
    return min(values), max(values)


def main():
    color_directory = PACKET / 'ward_mass'
    checker = color_directory / 'verify_complete_color_traced_remainder.py'
    color_paths = [checker, color_directory / 'complete_color_traced_remainder.md',
                   color_directory / 'complete_color_traced_remainder_certificate.json']
    before = {str(path.relative_to(PACKET)): sha256(path) for path in color_paths}
    spec = importlib.util.spec_from_file_location('reviewed_color_algebra', checker)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    # Call only the pure checks. The author's main() writes its certificate.
    module.complete_matrix_and_lie_conventions()
    module.noncommuting_full_color_trace()
    module.complete_source_product_rule()
    assert len(module.COUNT) == 3 and sum(module.COUNT.values()) == 195
    author = json.loads(color_paths[-1].read_text())
    assert module.COUNT == author['assertions_by_group']
    assert before == {str(path.relative_to(PACKET)): sha256(path) for path in color_paths}

    endpoints = {}
    for name in ('positive', 'negative'):
        certificate_path = PACKET / 'complete_seed' / f'full_rational_original_cubic_seed_{name}.json'
        certificate = json.loads(certificate_path.read_text())
        covariance_path = PACKET / 'complete_seed' / f'full_rational_covariance_{name}.json'
        covariance = json.loads(covariance_path.read_text())
        inverse_denominator = int(certificate['inverse_coefficient_denominator'])
        assert inverse_denominator == 2592 * 2**129
        error = Fraction(18 * 36**2 * int(certificate['residual_numerator_absolute_bound']),
                         int(certificate['residual_denominator']))
        assert error == Fraction(certificate['inverse_coefficient_error_bound'])
        assert error == Fraction(covariance['complete_inverse_block_error_upper_bound'])
        assert error < Fraction(1, 2**108)
        rounded = int(certificate['inverse_coefficient_error_numerator'])
        assert Fraction(rounded - 1, inverse_denominator) < error <= Fraction(rounded, inverse_denominator)
        readouts = {}
        for time in ('11', '12', '13'):
            item = certificate['exact_complete_spatial_sums'][time]
            denominator = int(item['common_denominator'])
            assert denominator == 16 * inverse_denominator**3
            recomputed = [(Fraction(int(total) - int(radius), denominator),
                           Fraction(int(total) + int(radius), denominator))
                          for total, radius in zip(item['rational_witness_numerators'],
                                                   item['absolute_error_numerators'])]
            assert recomputed == [interval(value) for value in item['complete_cubic_readout_enclosures']]
            readouts[int(time)] = recomputed
        current = [scalar_multiply(2, value) for value in readouts[12][:2]]
        mixing = [subtract(readouts[13][j+2], readouts[11][j+2]) for j in range(2)]
        derivative = [subtract(readouts[13][1-j], readouts[11][1-j]) for j in range(2)]
        supercurrent = [subtract(derivative[j], scalar_multiply(2, mixing[j])) for j in range(2)]
        for key, values in [('c', current), ('s', supercurrent), ('tau', mixing)]:
            assert values == [interval(value) for value in certificate['second_generator_readouts_divided_by_flat_Pfaffian'][key]]
        numerator = subtract(multiply(derivative[1], mixing[0]), multiply(derivative[0], mixing[1]))
        determinant = subtract(multiply(current[0], mixing[1]), multiply(current[1], mixing[0]))
        quotient = multiply(numerator, (1/determinant[1], 1/determinant[0]))
        enclosures = {
            'fourth_numerator': scalar_multiply(6, numerator),
            'fourth_determinant': scalar_multiply(6, determinant),
            'jet_quotient': quotient,
        }
        assert enclosures['fourth_numerator'] == interval(certificate['fourth_numerator_jet_divided_by_flat_Pfaffian_squared'])
        assert enclosures['fourth_determinant'] == interval(certificate['fourth_determinant_jet_divided_by_flat_Pfaffian_squared'])
        assert quotient == interval(certificate['jet_quotient_enclosure'])
        exact_presentations = {}
        for key, bounds in enclosures.items():
            presentation = certificate[key + '_dyadic_enclosure']
            outer = tuple(Fraction(int(presentation[side + '_numerator']),
                                   2**presentation['denominator_power_of_two'])
                          for side in ('lower', 'upper'))
            assert 0 < outer[0] < bounds[0] <= bounds[1] < outer[1]
            exact_presentations[key] = presentation
        endpoints[name] = {
            'certificate_sha256': sha256(certificate_path),
            'covariance_certificate_sha256': sha256(covariance_path),
            'complete_readout_interval_count': 12,
            'all_retained_original_normalizations_recomputed': True,
            'all_rational_and_strict_dyadic_enclosures_match': True,
            'strict_dyadic_presentations': exact_presentations,
            'large_integer_spatial_sums_recomputed_here': False,
            'error_totals_recomputed_from_witness_slices_here': False,
        }

    result = {
        'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/acceptance_audit',
        'input_commit': 'db0a458c9ade46752a5707064ee9f1e0166d0bdb',
        'color_replay': {'groups': len(module.COUNT), 'internal_assertions': sum(module.COUNT.values()),
                         'assertions_by_group': module.COUNT, 'files_sha256': before,
                         'author_files_unchanged': True},
        'rational_interval_replay': endpoints,
        'script_sha256': sha256(Path(__file__)),
        'original_physical_gauge_integral_evaluated': False,
        'ordered_original_endpoint_sign_or_tuned_mass_proved': False,
        'score_credit': '0',
        'all_passed': True,
    }
    (HERE / 'color_and_interval_review_replay.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': 'passed', 'color_groups': len(module.COUNT),
                      'color_internal_assertions': sum(module.COUNT.values()),
                      'complete_readout_intervals': 24,
                      'strict_dyadic_intervals': 6,
                      'author_files_unchanged': True}))


if __name__ == '__main__':
    main()
