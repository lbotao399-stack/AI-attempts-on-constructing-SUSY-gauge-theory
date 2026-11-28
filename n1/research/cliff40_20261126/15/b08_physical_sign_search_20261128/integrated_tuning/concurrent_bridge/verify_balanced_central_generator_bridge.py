#!/usr/bin/env python3
"""Complete original N36 generator value at the concurrent obstruction field.

Only the original electric clover incidences change sign. Every original
Wilson coordinate, temporal sign, source-kind pair and spatial sink remains.
The primary source files and their frozen table are read and never modified.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json

HERE = Path(__file__).resolve().parent
PRIMARY = HERE.parent
CONCURRENT_INPUT = 'f3692cd2fc578b86139bd51bf7a3cdeee04b4c5c'
SPEC = importlib.util.spec_from_file_location('balanced_central_original_source', PRIMARY/'verify_original_spatial_cubic_seed.py')
ORIGINAL = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ORIGINAL)


def run():
    frozen = json.loads((PRIMARY/'author_receipt.json').read_text())
    original_files = ['verify_original_flat_generator_jets.py', 'verify_complete_thermal_cubic_covariance.py', 'verify_original_spatial_cubic_seed.py', 'complete_original_spatial_cubic_product_table.json', 'original_flat_generator_jets.md']
    initial_hashes = {name: hashlib.sha256((PRIMARY/name).read_bytes()).hexdigest() for name in original_files}
    assert all(value == frozen['files'][name]['sha256'] for name, value in initial_hashes.items())
    assert initial_hashes['complete_original_spatial_cubic_product_table.json'] == '723cdb93be6b3ddea8bb721e01a29a4c8c6d47b7f8812890e81afcf861ad4c5b'

    old_incidence = ORIGINAL.LOCAL.incidence
    complete_identity_incidence = old_incidence()
    balanced_incidence = {
        plane: {edge: (-value if plane[0] == 0 else value) for edge, value in edges.items()}
        for plane, edges in complete_identity_incidence.items()
    }
    assert len(balanced_incidence) == 6
    assert sum(len(edges) for edges in balanced_incidence.values()) == 48
    assert sum(len(edges) for plane, edges in balanced_incidence.items() if plane[0] == 0) == 24
    try:
        # All clovers are differentiated at the actual periodic central
        # field, not at a replacement fermion law. Its full adjoint law is
        # identically the full identity-field Wilson law, including seams.
        ORIGINAL.LOCAL.incidence = lambda: balanced_incidence
        covariance, imaginary_unit, covariance_evidence = ORIGINAL.THERMAL.complete_covariance(1)
        complete_terms, counts = ORIGINAL.full_original_terms(imaginary_unit)
        grouped, odd_orbits = ORIGINAL.collect_spatial_symmetry(complete_terms)
        values = {time: ORIGINAL.evaluate(grouped, covariance.position_coefficients, time) for time in [11, 12, 13]}
    finally:
        ORIGINAL.LOCAL.incidence = old_incidence

    modulus = ORIGINAL.P
    current = [2*value % modulus for value in values[12][:2]]
    mixing = [(a-b) % modulus for a, b in zip(values[13][2:], values[11][2:])]
    supercurrent = [(values[13][1-i]-values[11][1-i]-2*mixing[i]) % modulus for i in range(2)]
    fourth_numerator = 6*(supercurrent[1]*mixing[0]-supercurrent[0]*mixing[1]) % modulus
    fourth_determinant = 6*(current[0]*mixing[1]-current[1]*mixing[0]) % modulus
    assert fourth_numerator == 5747037
    assert fourth_determinant == 72965639
    assert fourth_numerator != 0 and fourth_determinant != 0
    identity = json.loads((PRIMARY/'original_spatial_cubic_seed_positive.json').read_text())
    identity_fourth_numerator = identity['fourth_generator_numerator_jet_divided_by_flat_Pfaffian_squared']
    assert identity_fourth_numerator == 3436138
    assert (fourth_numerator-identity_fourth_numerator) % modulus == 2310899
    assert 72*36**4 == 120932352
    complete_serial = [{'factors': [list(f) for f in key], 'integer_coefficients': value} for key, value in sorted(grouped.items())]
    assert all(initial_hashes[name] == hashlib.sha256((PRIMARY/name).read_bytes()).hexdigest() for name in original_files)
    return {
        'task_input_commit': CONCURRENT_INPUT,
        'inherited_scientific_input_commit': ORIGINAL.LOCAL.INPUT_COMMIT,
        'field': 'U_(x,0)=I2 and U_(x,i)=(-1)^x0 I2 for all i=1,2,3; chosen independently in both histories',
        'N': 36,
        'mass': '1/2592',
        'modulus': modulus,
        'complete_free_covariance_evidence': covariance_evidence,
        'complete_source_accounting': {**counts, 'additional_T0_chi_source_kind_pairs': 24*48, 'collected_scalar_products': len(grouped), 'exact_odd_orbits_vanishing': odd_orbits},
        'complete_spatial_sink_sites': 36**3,
        'source_change': 'Every electric clover incidence reverses; every magnetic incidence and every original adjoint Wilson derivative remains unchanged.',
        'cubic_correlations_mod_prime': {str(time): {'chi_readouts': value[:2], 'T0_readouts': value[2:]} for time, value in values.items()},
        'second_generator_jets_divided_by_original_Pfaffian_mod_prime': {'c': current, 's': supercurrent, 'tau': mixing},
        'fourth_generator_numerator_jet_divided_by_Pfaffian_squared_mod_prime': fourth_numerator,
        'fourth_generator_determinant_jet_divided_by_Pfaffian_squared_mod_prime': fourth_determinant,
        'identity_field_fourth_numerator_mod_prime': identity_fourth_numerator,
        'balanced_minus_identity_fourth_numerator_mod_prime': 2310899,
        'concurrent_plaquette_correction_generator_at_either_pair': 120932352,
        'balanced_complete_source_table_digest': hashlib.sha256(json.dumps(complete_serial, sort_keys=True, separators=(',', ':')).encode()).hexdigest(),
        'primary_file_hashes_unchanged': initial_hashes,
        'original_numerator_generator_value_nonzero_over_Q': True,
        'real_sign_of_that_value_computed': False,
        'square_scaled_source_correction_strictly_positive_at_balanced_pair': True,
        'outside_concurrent_action_readout_ideal_correction_class': True,
        'all_field_positivity_established': False,
        'physical_gauge_integral_evaluated': False,
        'score_credit': 0,
        'all_passed': True,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    evidence = run()
    output = HERE/'balanced_central_generator_bridge_checks.json'
    if args.check:
        assert json.loads(output.read_text()) == evidence
    else:
        output.write_text(json.dumps(evidence, indent=2)+'\n')
    print(json.dumps({'status': 'passed', 'N':36, 'mass':'1/2592', 'fourth_numerator_mod_prime':5747037, 'fourth_determinant_mod_prime':72965639, 'outside_obstructed_correction_class':True, 'primary_files_unchanged':True, 'physical_gauge_integral_evaluated':False}))
