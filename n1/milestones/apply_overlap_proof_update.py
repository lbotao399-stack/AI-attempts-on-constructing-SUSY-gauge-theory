#!/usr/bin/env python3
"""Prepare the reviewed overlap 11 -> 20 increment in a separate directory.

Issue311. This is a bounded application of two already published scientific
reviews, not a map revision. The original manager and route builder remain
unchanged. Offline verification binds the fetched commit/path/blob manifest
and its exact local source bytes; the caller supplies the actually observed
main commit/tree and evidence availability. No GitHub or coordinator write is
performed, and no prospective publication identifier is generated.
"""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKET = 'n1/research/overlap_adjoint_20261205/'
FIXTURE = HERE / 'test_fixtures/overlap20_20261205/published_inputs.json'
MANIFEST_SHA256 = '1202e53d48143aa113e06ecf94e59743d6103cc4e36e428673eb7f2d0e8b6533'
INPUT_COMMIT = 'cb21183508cb783bdaf09cd3ba66e7a25328bf19'
INPUT_BLOB = '678f1814ed73c84f22cbef4eb3eb9ef825e56fb0'
CHECKPOINT_COMMIT = '8c5e088f6f4712d30eaa44b1aa00a7413f8bbe3a'
FINAL_COMMIT = '82887f74aa304e60a705b9174eaff14353f9bd0f'
SIX = ('B04', 'B05', 'B06', 'C05', 'C06', 'C10')
WARD = ('E02', 'E04', 'E06')
NINE = SIX + WARD
ROUTES = ('native_original', 'native_corners', 'wilson_majorana', 'adjoint_overlap')


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


manager = module('overlap20_manager', HERE / 'manage.py')
baseline_builder = module('overlap20_baseline_builder', HERE / 'apply_overlap_route_revision.py')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def encoded(data):
    return (manager.exact_json(data) + '\n').encode()


def pinned(value, description):
    require(isinstance(value, str) and re.fullmatch('[0-9a-f]{40}', value)
            and len(set(value)) > 1, description + ' needs an observed full immutable SHA.')


def read_manifest():
    raw = FIXTURE.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == MANIFEST_SHA256,
            'The published-input manifest changed.')
    return json.loads(raw)


def frozen_baseline():
    """Reconstruct exactly the published eleven-point ledger, without a write."""
    manifest = read_manifest()
    result = baseline_builder.build(argparse.Namespace(**manifest['baseline']['builder_args']))
    require(blob(encoded(result)) == INPUT_BLOB,
            'The reconstructed overlap11 ledger differs from its published Git blob.')
    return result


def records(increment=0):
    return {route: manager.rational_record(increment if route == 'adjoint_overlap' else 0)
            for route in ROUTES}


def validate_review(ledger, review, expected_ids):
    """Check literal scientific scope, without treating a validator as a proof."""
    require(review['route'] == 'adjoint_overlap' and review['input_main'] == INPUT_COMMIT,
            'The scientific review belongs to another route or input.')
    require(review['reviewer'] not in review['authors'], 'A distinct scientific reviewer is required.')
    require(review['completed_atomic_ids'] == list(expected_ids), 'The reviewed atomic gate set changed.')
    require(review['baseline_score_rational'] == '11'
            and review['new_mathematical_increment_rational'] == str(len(expected_ids))
            and review['reviewed_checkpoint_score_rational'] == str(11 + len(expected_ids)),
            'The scientific review has inconsistent exact increments.')
    nodes = {item['id']: item for item in ledger['milestones']}
    rows = review['atomic_review']
    require([row['id'] for row in rows] == list(expected_ids), 'Review rows are missing, duplicated or reordered.')
    for row in rows:
        item = nodes[row['id']]
        acceptance_hash = hashlib.sha256(json.dumps(item['acceptance'], ensure_ascii=False,
                                                   separators=(',', ':')).encode()).hexdigest()
        require(row['acceptance'] == item['acceptance'] and row['acceptance_sha256'] == acceptance_hash,
                row['id'] + ': literal acceptance differs from the unchanged criterion.')
        require(row['dependencies_unchanged'] == item['dependencies'],
                row['id'] + ': proof dependencies changed.')
        require(item['weight'] == 1 and not item.get('credit_parts')
                and row['weight_rational'] == row['credit_rational'] == '1'
                and row['status'] == 'complete', row['id'] + ': an incomplete or reweighted gate cannot earn credit.')


def verified_documents(ledger, manifest, reader=None):
    canonical = (json.dumps(manifest, ensure_ascii=False, indent=2) + '\n').encode()
    require(hashlib.sha256(canonical).hexdigest() == MANIFEST_SHA256,
            'The published-input manifest changed.')
    reader = reader or (lambda path: (ROOT / path).read_bytes())
    documents = {}
    for pin in manifest['source_pins']:
        raw = reader(pin['local_path'])
        require(blob(raw) == pin['blob_sha'], 'Published source blob mismatch: ' + pin['path'])
        documents[pin['commit'], pin['path']] = raw
    reviews = {}
    for commit, expected in ((CHECKPOINT_COMMIT, SIX), (FINAL_COMMIT, NINE)):
        review = json.loads(documents[commit, PACKET + 'review20_acceptance.json'])
        validate_review(ledger, review, expected)
        for item in review['files']:
            raw = (documents[commit, PACKET + item['path']]
                   if (commit, PACKET + item['path']) in documents else reader(PACKET + item['path']))
            require(hashlib.sha256(raw).hexdigest() == item['sha256'] and len(raw) == item['bytes'],
                    'Reviewed file changed: ' + item['path'])
        reviews[commit] = review
    prior = reviews[FINAL_COMMIT]['six_gate_checkpoint']
    require(prior['commit'] == CHECKPOINT_COMMIT and prior['completed_atomic_ids'] == list(SIX),
            'The final scientific review lost the actual six-gate checkpoint.')
    for extension, key in (('md', 'review_md_sha256'), ('json', 'review_json_sha256')):
        require(hashlib.sha256(documents[CHECKPOINT_COMMIT, PACKET + 'review20_acceptance.' + extension]).hexdigest()
                == prior[key], 'The six-gate checkpoint review bytes changed.')
    return reviews


# These are scope descriptions, not revised milestone acceptance conditions.
GATE_INPUTS = {
    'B04': (('sources20_temporal_forms.md',), 'Sections1-4; full temporal insertion and reversible contact chart',
            'Complete original raw-minor algebra at m>=0; bounded actual normalized source forms on m>=mu>0; fixed even thermal extent.'),
    'B05': (('sources20_temporal_forms.md',), 'Equations6,6a-6c,18,21,31,32',
            'Fixed0<mu<=1, every m>=mu and beta>=0, using the proved min(m,1) inverse bound; every fixed-degree bounded-coefficient local physical source, reflected/time words and contacts; spacing factors explicit.'),
    'B06': (('sources20_temporal_forms.md',), 'Section5; actual common embeddings and overlap-dressed approximants',
            'Fixed thermal circle and local source support; actual nearby links, original seams, full contact/reflected approximation; distinct box expectations are not identified.'),
    'C05': (('uv20_exact_blocking.md',), 'Sections1-3; normalized actual joint blocking',
            'Complete fine Haar measure and original smooth gauge weight; normalized PLUS coarse Majorana kernel; all source coefficients and the entire coarse gauge image; no fine inverse assumed.'),
    'C06': (('uv20_exact_blocking.md',), 'Sections3-5; retained-scale composition and exact axial transport',
            'Repeated actual kernels with physical dilation and accumulated contacts; arbitrary original spectators and zero-vacuum sectors; full nonlinear axial source law retained.'),
    'C10': (('uv20_joint_density_norm.md', 'uv20_exact_blocking.md'), 'Complete joint density norm and its actual conditional map',
            'All generated even degrees and local sources on the full coarse image; explicit product, Gram contraction, conditional integration and rescaling bounds, including the declared extensive density cost.'),
    'E02': (('ward20_current_and_defect.md',), 'Sections1-4; full smeared fluctuating bare-current divergence',
            'Literal half-normalized overlap and PLUS action; original Wilson-plus-collar force; source minors and normalized m=0 endpoint include every kernel stratum and contributing saturation.'),
    'E04': (('ward20_source_derivative.md',), 'Complete source lift, differentiated minors and supported Haar identity',
            'Same-resolution covariant average and proved lift gap m+1/4; retained scalar Pfaffian, physical zero modes, row/average/resolvent derivatives and all0/2/4 minors; actual collar.'),
    'E06': (('ward20_current_and_defect.md', 'ward20_source_derivative.md'), 'Full untwisted variation and regulator Ward defect',
            'All four untwisted spinor components and arbitrary finite physical sources/parities; complete action, measure, source, frame, averaging and domain terms; nonzero defects remain.'),
}


def audit_increment(previous, candidate):
    """Reject any change outside the two append-only nine-gate awards."""
    require(blob(encoded(previous)) == INPUT_BLOB, 'Expected the exact published overlap11 baseline.')
    before = {item['id']: item for item in previous['milestones']}
    restored = copy.deepcopy(candidate)
    changed = []
    for item in restored['milestones']:
        old = before[item['id']]
        if item['routes']['adjoint_overlap'] != old['routes']['adjoint_overlap']:
            changed.append(item['id'])
            require(item['id'] in NINE and item['routes']['adjoint_overlap']['status'] == 'complete',
                    'Unreviewed overlap status change: ' + item['id'])
            require(item['evidence'][:len(old['evidence'])] == old['evidence'], 'Earlier node evidence changed.')
            item['routes']['adjoint_overlap'] = copy.deepcopy(old['routes']['adjoint_overlap'])
            item['evidence'] = copy.deepcopy(old['evidence'])
    require(tuple(changed) == NINE, 'Exactly the nine newly reviewed atoms must change.')
    for key in ('evidence', 'main_evidence_commits', 'assessment_updates'):
        require(candidate[key][:len(previous[key])] == previous[key], 'Earlier ' + key + ' changed.')
    require(candidate['review_scope'].startswith(previous['review_scope']), 'Earlier scientific review scope changed.')
    for route in ROUTES[:-1]:
        require(candidate['route_assessment_scopes'][route] == previous['route_assessment_scopes'][route],
                'Another route assessment scope changed.')
    for key, value in previous['route_assessment_scopes']['adjoint_overlap'].items():
        if key != 'assessed_main':
            require(candidate['route_assessment_scopes']['adjoint_overlap'].get(key) == value,
                    'An earlier overlap assessment-scope pin changed.')
    for key in ('assessed_main', 'assessed_main_tree', 'evidence', 'main_evidence_commits',
                'assessment_updates', 'review_scope', 'route_assessment_scopes'):
        restored[key] = copy.deepcopy(previous[key])
    require(restored == previous, 'An old route, criterion, dependency, weight, refinement or other frozen payload changed.')
    later = candidate['assessment_updates'][len(previous['assessment_updates']):]
    require(len(later) == 2, 'Exactly two distinct published proof updates are required.')
    for update, commit, identifiers, increment, prior in zip(
            later, (CHECKPOINT_COMMIT, FINAL_COMMIT), (SIX, WARD), (6, 3), (INPUT_COMMIT, CHECKPOINT_COMMIT)):
        require(update['commit'] == commit and update['previous_assessment'] == prior,
                'A proof update has an incorrect published commit or predecessor.')
        require(update['completed_route_atoms'] == ['adjoint_overlap:' + name for name in identifiers],
                'A proof update credits missing, duplicate or unreviewed atoms.')
        require(update['route_point_deltas_rational'] == records(increment)
                and update['accounting_only_point_deltas_rational'] == records(),
                'Only exact new mathematics6+3 with zero accounting award is permitted.')
    require(not manager.validate(candidate), 'Candidate manager validation failed: ' + '; '.join(manager.validate(candidate)))
    assessed = manager.assess(candidate)
    require(assessed['route_scores'] == dict(zip(ROUTES, (25, 26, Fraction(1012, 25), 20)))
            and [group['scores']['adjoint_overlap'] for group in assessed['categories']] == [9, 4, 4, 0, 3, 0]
            and (assessed['milestone_count'], assessed['atomic_gate_count'], assessed['total_points']) == (75, 86, 100),
            'The exact route/category totals or unchanged map budget disagree.')


def build(previous, *, assessed_main, assessed_main_tree, availability, manifest=None, reader=None):
    pinned(assessed_main, 'Assessed main'); pinned(assessed_main_tree, 'Assessed main tree')
    require(availability in ('assessed_main', 'open_pull_request'), 'Declare actual evidence availability.')
    require(not any(update['commit'] in (CHECKPOINT_COMMIT, FINAL_COMMIT)
                    for update in previous['assessment_updates']), 'The overlap20 proof increment is already applied.')
    require(blob(encoded(previous)) == INPUT_BLOB, 'Expected the exact published overlap11 baseline.')
    require(not manager.validate(previous), 'The eleven-point input fails the existing manager.')
    manifest = read_manifest() if manifest is None else manifest
    reviews = verified_documents(previous, manifest, reader)
    result = copy.deepcopy(previous)
    result['assessed_main'], result['assessed_main_tree'] = assessed_main, assessed_main_tree
    result['route_assessment_scopes']['adjoint_overlap'].update(
        assessed_main=assessed_main, latest_scope_review_commit=FINAL_COMMIT,
        six_gate_checkpoint_commit=CHECKPOINT_COMMIT)
    for pin in manifest['source_pins']:
        commit, path = pin['commit'], pin['path']
        result['evidence'].append({
            'id': commit + ':' + path, 'path': path, 'commit': commit, 'blob_sha': pin['blob_sha'],
            'availability': availability, 'pull_request': None if availability == 'assessed_main' else 310,
            'kind': pin['kind'], 'url': 'https://github.com/' + result['repository'] + '/blob/' + commit + '/' + path})
        if availability == 'assessed_main' and commit not in result['main_evidence_commits']:
            result['main_evidence_commits'].append(commit)
    rows = {row['id']: row for row in reviews[FINAL_COMMIT]['atomic_review']}
    for item in result['milestones']:
        if item['id'] not in NINE:
            continue
        identifier = item['id']
        commit = CHECKPOINT_COMMIT if identifier in SIX else FINAL_COMMIT
        paths, section, hypotheses = GATE_INPUTS[identifier]
        references = [{'source': commit + ':' + PACKET + path, 'sections': section,
                       'scope': rows[identifier]['decision_reason']} for path in paths]
        references.extend({'source': commit + ':' + PACKET + 'review20_acceptance.' + extension,
                           'sections': identifier + ': literal unchanged full acceptance review',
                           'scope': 'Distinct analytic review and exact replay; only the expressly accepted finite/massive scope.'}
                          for extension in ('md', 'json'))
        item['routes']['adjoint_overlap'] = {
            'status': 'complete', 'closure_note': rows[identifier]['decision_reason'],
            'closure_evidence': references, 'hypothesis_checks': [hypotheses],
            'excluded_claims': copy.deepcopy(reviews[FINAL_COMMIT]['excluded_claims']),
            'next_action': 'Use this finite-regulator theorem while proving the separate positivity, physical tuning, current-contact and continuum obligations.'}
        item['evidence'].extend(copy.deepcopy(references))
    for update, prior in zip(manifest['updates'], (INPUT_COMMIT, CHECKPOINT_COMMIT)):
        identifiers, increment = update['atomic_ids'], update['increment']
        result['assessment_updates'].append({
            'commit': update['commit'], 'previous_assessment': prior,
            'change_type': 'reviewed_overlap_' + '_'.join(identifiers) + '_new_mathematical_proofs',
            'summary': 'Issue311: unchanged map1.6.0; separately reviewed scientific checkpoint adds '
                       + str(increment) + ' for ' + ','.join(identifiers)
                       + '. Two published checkpoints supply overlap11->17->20; accounting-only increment0. '
                         'Native25/26 and Wilson1012/25 remain. This combined ledger publication does not claim an earlier scoring publication.',
            'route_point_deltas_rational': records(increment),
            'accounting_only_point_deltas_rational': records(),
            'completed_route_atoms': ['adjoint_overlap:' + name for name in identifiers]})
    result['review_scope'] += (' The independently reviewed December5 overlap temporal-source/blocking and Ward packets '
                              'supply exactly B04/B05/B06/C05/C06/C10/E02/E04/E06 under unchanged map1.6. '
                              'Their two actual scientific publication checkpoints add6+3 to overlap11, reaching20. '
                              'Joint positivity, massless uniform bounds, renormalized current contacts and continuum supersymmetry remain unproved.')
    audit_increment(previous, result)
    return result


def write_candidate(ledger, output):
    output = Path(output).resolve()
    require(output != ROOT and ROOT not in output.parents, 'Candidate output must be outside the repository.')
    require(not output.exists() or not any(output.iterdir()), 'Candidate output must be a new or empty directory.')
    products = {'ledger.json': manager.exact_json(ledger) + '\n', **manager.products(ledger)}
    output.mkdir(parents=True, exist_ok=True)
    for name, content in products.items():
        (output / name).write_text(content, encoding='utf-8')
    return {name: blob(content.encode()) for name, content in products.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input-ledger', type=Path, default=HERE / 'ledger.json')
    parser.add_argument('--assessed-main', required=True)
    parser.add_argument('--assessed-main-tree', required=True)
    parser.add_argument('--availability', choices=('assessed_main', 'open_pull_request'), required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    args = parser.parse_args()
    previous = json.loads(args.input_ledger.read_text(), parse_float=Fraction)
    result = build(previous, assessed_main=args.assessed_main, assessed_main_tree=args.assessed_main_tree,
                   availability=args.availability)
    outputs = write_candidate(result, args.output_dir)
    print(manager.exact_json({'route_scores': manager.assess(result)['route_scores'],
                              'output_directory': str(args.output_dir), 'git_blobs': outputs}))


if __name__ == '__main__':
    main()
