#!/usr/bin/env python3
"""Check this independent acceptance decision and its exact evidence bindings."""
from hashlib import sha1, sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def main():
    decision = json.loads((HERE/'acceptance_decision.json').read_text())
    assert decision['input_commit'] == '0325a3c896573496f97788d120467392999c42d0'
    assert decision['input_tree'] == '7316761eaf74b0723634029ecf7c207e1050cf95'
    assert decision['reviewer'] == 'ChatGPT, GPT-6 Astra Pro, /root/acceptance_39'
    assert decision['new_completion_credit'] == '0'
    assert decision['reviewed_score'] == '1011/25'
    assert not decision['target_reached']
    assert decision['scientific_method_groups'] == 17
    assert not decision['admissible_tuned_family_constructed']
    assert not decision['physical_signed_endpoint_bracket']
    assert not decision['physical_response_determinant_margin_at_tuned_mass']
    assert not decision['original_N_scaled_residual_limit_proved']
    for row in decision['reviewed_files']:
        data = (ROOT/row['path']).read_bytes()
        assert sha256(data).hexdigest() == row['sha256'], row['path']
        assert len(data) == row['bytes'], row['path']
    for row in decision['distinct_analytic_reviews']:
        assert row['reviewer'] != row['author'], row
        reviewed = sha256((ROOT/row['proof']).read_bytes()).hexdigest()
        assert reviewed in (ROOT/row['review']).read_text(), row['review']
    provenance = json.loads((HERE/'source_provenance.json').read_text())
    for row in provenance['sources']:
        data = (HERE/row['local_path']).read_bytes()
        assert sha256(data).hexdigest() == row['sha256']
        assert sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == row['git_blob']
    replay = json.loads((HERE/'acceptance_replay_receipt.json').read_text())
    assert replay['primary_groups_replayed'] == 17
    assert replay['internal_assertions_replayed'] == 29219
    for row in replay['results']:
        assert sha256((ROOT/row['script']).read_bytes()).hexdigest() == row['script_sha256']
    print(json.dumps({'status':'passed', 'reviewer':'/root/acceptance_39',
                      'reviewed_file_bindings':len(decision['reviewed_files']),
                      'distinct_component_review_bindings':len(decision['distinct_analytic_reviews']),
                      'primary_groups_previously_replayed':17,
                      'new_scientific_groups_from_this_binding_check':0,
                      'new_completion_credit':'0', 'reviewed_score':'1011/25'},sort_keys=True))


if __name__ == '__main__':
    main()
