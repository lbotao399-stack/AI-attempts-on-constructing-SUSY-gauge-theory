#!/usr/bin/env python3
"""Rebuild map 1.6 from frozen map 1.5 and actually published overlap reviews.

This edits the scientific ledger only. Rendering and coordination publication
are separate commands. Commit arguments must refer to the real published files;
their GitHub identities are checked during integration, not guessed here.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKET = 'n1/research/overlap_adjoint_20261205/'
spec = importlib.util.spec_from_file_location('overlap_map_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)


def blob(path):
    raw = (ROOT / path).read_bytes()
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def build(args):
    previous = json.loads((HERE / 'history/map_1_5_0/ledger.json').read_text(), parse_float=Fraction)
    ledger = copy.deepcopy(previous)
    review = json.loads((ROOT / PACKET / 'overlap_baseline_review.json').read_text())
    if hashlib.sha256((ROOT / PACKET / 'overlap_baseline_review.json').read_bytes()).hexdigest() != (
            '3303bb0ac06fa451dcedf47779f7e4c74dbbc994cfcd2feb4cb6c57668033670'):
        raise ValueError('The separately reviewed ten-point baseline changed.')
    input_commit = review['assessed_research_commit']
    old_routes = [route['id'] for route in previous['routes']]
    all_routes = old_routes + ['adjoint_overlap']
    previous_scores = manager.assess(previous)['route_scores']
    baseline_scores = {**previous_scores, 'adjoint_overlap': Fraction(10)}
    zero = {route: manager.rational_record(0) for route in all_routes}
    accounting = {**zero, 'adjoint_overlap': manager.rational_record(10)}
    ledger['map_version'] = '1.6.0'
    ledger['assessment_date'] = '2026-12-05'
    ledger['assessment_timezone'] = 'Asia/Shanghai'
    ledger['scoring']['headline'] = 'Maximum of the coherent route totals, never their union.'
    ledger['assessed_main'] = args.assessed_main
    ledger['assessed_main_tree'] = args.assessed_main_tree
    ledger['routes'].append({
        'id': 'adjoint_overlap', 'title': 'Adjoint overlap',
        'description': review['regulator_scope'] + ' ' + review['physical_parameter_scope'],
    })
    ledger['route_assessment_scopes'] = {
        **{route: {'availability_basis': 'Preserved prior assessment; not a new main-only re-audit.',
                   'assessed_main': previous['assessed_main']} for route in old_routes},
        'adjoint_overlap': {'assessed_main': args.assessed_main,
                            'baseline_proof_commit': input_commit,
                            'baseline_scope_review_commit': args.baseline_review_commit},
    }
    source_ids = {source['id'] for source in ledger['evidence']}

    def add_source(commit, path, kind, availability=None, pinned_blob=None):
        source_id = commit + ':' + path
        if source_id in source_ids:
            return source_id
        availability = availability or args.availability
        ledger['evidence'].append({
            'id': source_id, 'path': path, 'commit': commit, 'blob_sha': pinned_blob or blob(path),
            'availability': availability,
            'pull_request': None if availability == 'assessed_main' else args.research_pr,
            'kind': kind,
            'url': 'https://github.com/' + ledger['repository'] + '/blob/' + commit + '/' + path,
        })
        source_ids.add(source_id)
        if availability == 'assessed_main' and commit not in ledger['main_evidence_commits']:
            ledger['main_evidence_commits'].append(commit)
        return source_id

    baseline_review = add_source(args.baseline_review_commit, PACKET + 'overlap_baseline_review.md', 'scope_review')
    review_ref = {'source': baseline_review, 'sections': 'Full independent 86-atom review',
                  'scope': 'Only the frozen old-evidence baseline A01-A08 and B01 is complete.'}
    for source in review['evidence_pins']:
        # These immutable input-main pins were checked by the frozen review.
        # A later README edit must not replace the historical source bytes.
        kind = 'scope_review' if 'review' in Path(source['path']).name else 'proof_note'
        add_source(source['commit'], source['path'], kind, 'assessed_main', source['git_blob_sha'])
    rows = {row['id']: row for row in review['atomic_review']}

    def add_route(item):
        row = rows.get(item['id'])
        reason = (row['decision_reason'] if row else
                  'The complete original physical tuning conjunction is unproved for this independent regulator; '
                  'every unchanged child condition and every alternative complete-proof option remains.')
        status = row['status'] if row else 'open'
        refs = copy.deepcopy(row.get('closure_evidence', [])) if row else []
        refs.append(copy.deepcopy(review_ref))
        state = {
            'status': status, 'closure_note': reason, 'closure_evidence': refs,
            'hypothesis_checks': [review['physical_parameter_scope'], review['regulator_scope']],
            'excluded_claims': ['No automatic Wilson/native transfer, interacting critical tuning, '
                                'joint positivity, continuum or supersymmetry completion.'],
            'next_action': ('Reuse only the proved full-criterion scope; no repeated award.' if status == 'complete'
                            else 'Supply a separately reviewed proof resolving the named remaining condition.'),
        }
        if status != 'complete':
            state['remaining_condition'] = reason
        item['routes']['adjoint_overlap'] = state
        if 'route_acceptance' in item:
            item['route_acceptance']['adjoint_overlap'] = copy.deepcopy(item['acceptance'])
        evidence = item.setdefault('evidence', [])
        for ref in refs:
            if ref not in evidence:
                evidence.append(copy.deepcopy(ref))
        for part in item.get('credit_parts', []):
            add_route(part)

    for milestone in ledger['milestones']:
        add_route(milestone)
    baseline_atoms = sorted(route + ':' + atom['id'] for milestone in ledger['milestones']
                            for atom, _ in manager.atomic_entries(milestone)
                            for route in all_routes if atom['routes'][route]['status'] == 'complete')
    ledger['scoring_revision_history'].append(copy.deepcopy(previous['scoring_revision']))
    reason = (
        'Map 1.6.0 adds only the independently assessed adjoint_overlap route. All 75 original milestones, '
        '86 atomic gates, acceptance clauses, dependencies and 100-point category budgets remain. '
        'Already-published overlap proofs support A01-A08 and B01: baseline10, with zero new mathematical '
        'increment from registration. The route was previously unassessed, not previously scored zero. '
        'Native25/26 and Wilson1012/25=40.48 retain their old route records and availability labels. '
        'Later proofs earn only unchanged complete gates on their own route; no union of scores is allowed.'
    )
    ledger['scoring_revision'] = {
        'from_map_version': '1.5.0', 'to_map_version': '1.6.0',
        'kind': 'independent_route_addition_with_old_evidence_baseline',
        'date': '2026-12-05', 'timezone': 'Asia/Shanghai', 'human_operator': 'Li Botao',
        'implementation_author': 'ChatGPT GPT-6 Astra Pro root',
        'scope_reviewer': 'ChatGPT GPT-6 Astra Pro /root/overlap_score_review',
        'user_request': 'Define an independent overlap score and continue research toward51; submit checkpoints.',
        'parent_commit': input_commit, 'previous_assessment_commit': input_commit,
        'previous_ledger_blob': '054ebaff99a26dfeb422657887209afeaa043915',
        'previous_assessment_blob': 'e253fdda1645619f74d8a6841bd0f99ff0d7bf1a',
        'previous_assessment_path': 'history/map_1_5_0/assessment.json',
        'original_map_version': '1.5.0', 'original_assessment_path': 'history/map_1_5_0/assessment.json',
        'original_route_scores': previous_scores,
        'previous_route_scores_rational': {r: manager.rational_record(v) for r, v in previous_scores.items()},
        'revised_accounting_baseline_rational': {r: manager.rational_record(v) for r, v in baseline_scores.items()},
        'no_new_proof_route_scores_rational': {r: manager.rational_record(v) for r, v in baseline_scores.items()},
        'new_mathematical_score_increment_rational': copy.deepcopy(zero),
        'accounting_only_score_increment_rational': accounting,
        'added_routes': ['adjoint_overlap'], 'previously_unassessed_routes': ['adjoint_overlap'],
        'old_to_new': {m['id']: [m['id']] for m in previous['milestones']},
        'baseline_completed_route_atoms': baseline_atoms,
        'atomic_gate_count': 86, 'category_budgets_unchanged': True,
        'accepted_revision_commit': args.baseline_review_commit,
        'review_status': 'accepted' if args.implementation_review_commit else 'pending',
        'review_evidence': [copy.deepcopy(review_ref)],
        'accounting_change_reason': reason,
    }
    ledger['assessment_updates'].append({
        'commit': args.baseline_review_commit, 'previous_assessment': input_commit,
        'change_type': 'independent_overlap_old_evidence_baseline',
        'summary': reason, 'route_point_deltas_rational': copy.deepcopy(zero),
        'accounting_only_point_deltas_rational': copy.deepcopy(accounting),
        'completed_route_atoms': ['adjoint_overlap:' + atom for atom in review['completed_atomic_ids']],
    })
    if args.mass_proof_commit:
        proof = add_source(args.mass_proof_commit, PACKET + 'density_continuation_mass_endpoint.md', 'proof_note')
        scope = add_source(args.mass_proof_commit, PACKET + 'density_continuation_mass_endpoint_review.md', 'scope_review')
        source_refs = [
            {'source': proof, 'sections': 'Complete theorem and explicit common mass trajectory',
             'scope': 'All microscopic source grades, actual unsquared denominators, gauge-dependent tests and saturated sectors.'},
            {'source': scope, 'sections': 'Full distinct unchanged-C08 scope review',
             'scope': 'One new point for C08 only; same-cutoff mass comparison, not critical tuning or continuum convergence.'},
        ]
        c08 = next(m for m in ledger['milestones'] if m['id'] == 'C08')
        c08['routes']['adjoint_overlap'] = {
            'status': 'complete',
            'closure_note': 'The complete finite Grassmann Gaussian derivative and the actual positive vacuum '
                            'anchor give normalized full-vector mass error at most12|Lambda|m exp(2S|Lambda|), '
                            'where S is the fully expanded prior microscopic expense. One source-independent '
                            'mass trajectory gives full-vector error12N^(4-N); every fixed polynomially bounded '
                            'smooth-row family has error at mostN^(-N/2) beyond its explicit family threshold.',
            'closure_evidence': source_refs,
            'hypothesis_checks': [
                'Complete original adjoint-overlap measure on even cubicN refinements at fixed physical period; '
                'arbitrary specified beta_N>=0 enters the explicit mass trajectory.',
                'Fixed finite source lists with polynomially bounded row norms, gauge-dependent coefficients, '
                'numbers of terms and physical rescaling factors; every zero-mode saturation is retained.',
                'C01 is an architectural dependency, not an assumed fine inverse in this direct polynomial proof.'],
            'excluded_claims': ['No interacting critical-mass trajectory, convergence between different spacings, '
                                'uniform infrared bound, joint positivity or ultraviolet induction.'],
            'next_action': 'Prove the separate B08/B09 physical trajectory and C14 normalized physical-source bounds.',
        }
        c08['evidence'].extend(copy.deepcopy(source_refs))
        ledger['assessment_updates'].append({
            'commit': args.mass_proof_commit, 'previous_assessment': args.baseline_review_commit,
            'change_type': 'reviewed_overlap_C08_new_mathematical_proof',
            'summary': 'Under unchanged map1.6.0, the separately reviewed full-source auxiliary-mass theorem '
                       'completes only adjoint_overlap:C08. New mathematics adds1: overlap10->11. '
                       'Accounting-only increment0; native25/26 and Wilson40.48 remain.',
            'route_point_deltas_rational': {**zero, 'adjoint_overlap': manager.rational_record(1)},
            'accounting_only_point_deltas_rational': copy.deepcopy(zero),
            'completed_route_atoms': ['adjoint_overlap:C08'],
        })
    if args.implementation_review_commit:
        sid = add_source(args.implementation_review_commit, PACKET + 'overlap_scoring_implementation_review.md', 'scope_review')
        ledger['scoring_revision']['review_evidence'].append({
            'source': sid, 'sections': 'Actual implementation and output preservation review',
            'scope': 'Distinct internal AI review of validator, builder, generated exact accounting and unchanged old routes.'})
    ledger['review_scope'] += (' The map1.6 overlap addition has a separately attributed full86-atom scientific '
                               'scope review. Earlier route records and availability labels are preserved; '
                               'this is not a re-audit of their main-only availability. Registration recognizes '
                               'the old-evidence ten-point baseline. C08 is credited only when its separate '
                               'published new proof and distinct scope review are bound.')
    ledger['priority_queue'].extend([
        {'milestone': 'A09', 'route': 'adjoint_overlap',
         'deliverable': 'Complete the external center-background and all-admitted mixed axial response.',
         'reason': 'Even index and fixed smooth-family index bridges do not give the required full-domain law.'},
        {'milestone': 'B02', 'route': 'adjoint_overlap',
         'deliverable': 'Prove actual normalized full-source positive comparison or joint reflected positivity.',
         'reason': 'The full microscopic source density exists; gauge-only positivity does not supply this gate.'},
        {'milestone': 'C01', 'route': 'adjoint_overlap',
         'deliverable': 'Specify the actual complete adjoint-overlap fine block and prove its fluctuation gap.',
         'reason': 'The donor kernelH gap is not the missing physical fine-fluctuation inverse.'},
    ])
    errors = manager.validate(ledger)
    if errors:
        raise ValueError('\n'.join(errors))
    return ledger


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline-review-commit', required=True)
    parser.add_argument('--mass-proof-commit')
    parser.add_argument('--implementation-review-commit')
    parser.add_argument('--assessed-main', required=True)
    parser.add_argument('--assessed-main-tree', required=True)
    parser.add_argument('--research-pr', type=int, default=308)
    parser.add_argument('--availability', choices=['assessed_main', 'open_pull_request'], default='open_pull_request')
    args = parser.parse_args()
    ledger = build(args)
    (HERE / 'ledger.json').write_text(manager.exact_json(ledger) + '\n')
    print(manager.exact_json({'map_version': ledger['map_version'],
                             'route_scores': manager.assess(ledger)['route_scores'],
                             'review_status': ledger['scoring_revision']['review_status']}))


if __name__ == '__main__':
    main()
