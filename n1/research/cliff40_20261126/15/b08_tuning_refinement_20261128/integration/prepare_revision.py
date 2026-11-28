#!/usr/bin/env python3
"""Apply the reviewed, total-preserving B08.3 revision at real immutable pins.

The original records and input assessment are read from the frozen map1.3
snapshot. This script does not publish a branch or invent an evidence SHA.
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

ROOT = Path(__file__).resolve().parents[6]
PACKET = Path(__file__).resolve().parents[1]
RELATIVE = str(PACKET.relative_to(ROOT))
INPUT = '1f014a7797c1b7c8b9208652b4343c710bf8ae8f'
REPOSITORY = 'lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory'
INPUT_LEDGER = '4a0f975695c375749f5ec003b4810b16af37dee8'
INPUT_ASSESSMENT = '6129dd40cc2124f3e68b995aec6caff7312fae50'
PROPOSAL_SHA256 = 'dde53127f737c1ee84cf5d5475828fea68f5f2184a05fbf70eccdaebd624d942'


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def read(path):
    return json.loads(path.read_text(), parse_float=Fraction)


def rational(value):
    value = Fraction(value)
    return {'numerator': value.numerator, 'denominator': value.denominator}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--science-commit', required=True)
    parser.add_argument('--science-tree-json', required=True, type=Path)
    parser.add_argument('--apply', action='store_true', help='Write canonical milestone files after all checks.')
    args = parser.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', args.science_commit), 'A real full science commit is required.'
    assert args.science_commit != INPUT
    tree = read(args.science_tree_json)
    assert tree.get('commit') == args.science_commit, 'The fetched tree must identify the supplied science commit.'
    assert tree.get('commit_object', {}).get('sha') == args.science_commit, 'Missing observed commit object.'
    assert tree['commit_object']['tree']['sha'] == tree.get('sha'), 'The commit and fetched tree disagree.'
    assert tree.get('truncated') is False, 'Use a complete fetched tree.'
    entries = {entry['path']: entry for entry in tree['tree'] if entry['type'] == 'blob'}
    pinned = read(PACKET / 'integration/input_blobs.json')
    assert pinned['input_commit'] == INPUT
    frozen = ROOT / 'n1/milestones/history/map_1_3_0'
    assert blob((frozen / 'ledger.json').read_bytes()) == INPUT_LEDGER
    assert blob((frozen / 'assessment.json').read_bytes()) == INPUT_ASSESSMENT
    proposal_path = PACKET / 'refinement/proposed_B08_3_children.json'
    assert hashlib.sha256(proposal_path.read_bytes()).hexdigest() == PROPOSAL_SHA256
    proposal = read(proposal_path)
    ledger = read(frozen / 'ledger.json')
    original = copy.deepcopy(ledger)
    parent = next(m for m in ledger['milestones'] if m['id'] == 'B08')['credit_parts'][2]
    assert parent == proposal['retained_parent_snapshot']
    spec = importlib.util.spec_from_file_location('reviewed_milestone_manager', ROOT / 'n1/milestones/manage.py')
    manager = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(manager)
    assert manager.validate(original) == []

    def evidence(path, commit, kind, description):
        assert path in entries, path
        if commit == INPUT:
            assert entries[path]['sha'] == pinned['blobs'][path], 'Input proof changed: ' + path
        local = ROOT / path
        assert local.is_file() and blob(local.read_bytes()) == entries[path]['sha'], path
        identifier = commit + ':' + path
        record = {'id': identifier, 'path': path, 'commit': commit,
                  'blob_sha': entries[path]['sha'], 'availability': 'open_pull_request',
                  'pull_request': 166, 'kind': kind,
                  'url': f'https://github.com/{REPOSITORY}/blob/{commit}/{path}'}
        matches = [item for item in ledger['evidence'] if item['id'] == identifier]
        if matches:
            assert matches == [record]
        else:
            ledger['evidence'].append(record)
        return {'source': identifier, 'sections': 'Complete stated scope, proof and review boundary',
                'scope': description}

    scientific_review = evidence(
        RELATIVE + '/refinement/scientific_scope_review.md', args.science_commit, 'scope_review',
        'Distinct review of the unchanged-parent conjunction, common-family requirement, exact old-evidence '
        'application and no duplicate B08.1/B08.2 credit. Accepts only two earlier actual-model theorems.')
    implementation_review = evidence(
        RELATIVE + '/integration/implementation_design_review.md', args.science_commit, 'scope_review',
        'Distinct static review of the absolute child weights, accounting-only anchor, retained original '
        'records and publication plan. Actual candidate execution and tree verification are recorded separately.')
    evidence(RELATIVE + '/refinement/B08_refinement_1_4.md', args.science_commit, 'status_note',
             'Frozen authorized proposal; same-input score recognition is separate from new proof credit.')
    evidence(RELATIVE + '/refinement/criterion_preservation_and_nonoverlap_audit.md',
             args.science_commit, 'scope_review',
             'Proposal-author design audit, explicitly not an independent acceptance of its own proposal.')

    children = []
    for candidate in proposal['credit_parts']:
        child = {key: copy.deepcopy(candidate[key]) for key in
                 ('id', 'title', 'credit_units', 'acceptance', 'scope_boundary',
                  'depends_on_parts', 'route_acceptance')}
        refs = []
        for index, path in enumerate(candidate['candidate_evidence']):
            refs.append(evidence(path, INPUT, 'proof_note' if index == 0 else 'scope_review', candidate['novelty']))
        child['evidence'] = refs + [scientific_review]
        child['routes'] = {}
        for route in ('native_original', 'native_corners', 'wilson_majorana'):
            complete = route == 'wilson_majorana' and candidate['id'] in ('B08.3.1', 'B08.3.2')
            note = (candidate['novelty'] if complete else candidate['remaining_condition'])
            if route != 'wilson_majorana':
                note = ('No whole original B08.3 proof is supplied for this native route. '
                        'This Wilson-specific refinement transfers no intermediate native credit.')
            child['routes'][route] = {
                'status': 'complete' if complete else 'open',
                'closure_note': note,
                'closure_evidence': refs + [scientific_review] if complete else [],
                'hypothesis_checks': ([
                    'Original theta-zero Wilson gauge and Majorana law, four spinor outputs, full clovers, '
                    'physical signed partition, both thermal images and independent integrated products.',
                    'The whole signed mass cap and original t=N/3 at every N>=36 divisible by three; beta>=4.',
                    'Existing proof and distinct analytic review match every new leaf clause; '
                    'no actual critical zero or running-family residual is inferred.',
                    'This theorem predates the revision and was not previously an awarded atom; '
                    'its recognition is accounting-only under map 1.4.0.'
                ] if complete else []),
                'excluded_claims': ['No actual tuning, endpoint sign, critical trajectory, '
                                    'renormalized source identification or general-theta score.'],
                'remaining_condition': '' if complete else note,
                'next_action': ('Use the theorem in the still-unproved actual tuning argument.' if complete
                                else 'Prove this full actual physical supplier on the common declared family '
                                     'or supply a complete alternative original B08.3 proof.')}
        children.append(child)
    parent['credit_divisor'] = 100
    parent['credit_parts'] = children
    parent['credit_conjunction'] = proposal['credit_conjunction']
    parent['common_witness_rule'] = proposal['common_witness_rule']
    assert sum(Fraction(child['credit_units'], 100) for child in children) == Fraction(1, 5)
    restored = {key: value for key, value in parent.items()
                if key not in ('credit_divisor', 'credit_parts', 'credit_conjunction', 'common_witness_rule')}
    assert restored == proposal['retained_parent_snapshot']

    routes = ('native_original', 'native_corners', 'wilson_majorana')
    previous = dict(zip(routes, (25, 26, Fraction(202, 5))))
    baseline = dict(zip(routes, (25, 26, Fraction(2021, 50))))
    zeros = {route: rational(0) for route in routes}
    accounting = {route: rational(baseline[route] - previous[route]) for route in routes}
    reason = ('Map 1.4.0 preserves the whole B08.3 one-fifth acceptance and all earlier credit. '
              'Two separately reviewed actual-model theorems already present at the input now receive '
              'one hundredth each: complete common-zero/pole geometry and complete real electric/magnetic '
              'response strictness. This is an authorized accounting-only recognition of 1/50, '
              'from frozen map 1.3.0 Wilson 202/5=40.40 to same-evidence map 1.4.0 Wilson 2021/50=40.42. '
              'The new mathematical score increment is 0. The remaining 5/100+5/100+8/100=9/50 '
              'require actual paired physical signs and admissible tuning or a complete alternative '
              'original proof. B08.3 and original B08 remain incomplete. Native 25/26 are unchanged; '
              'general theta is unassessed. The requested 40.60 is not established.')
    ledger['scoring_revision_history'].append(copy.deepcopy(ledger['scoring_revision']))
    ledger['map_version'] = '1.4.0'
    ledger['assessment_date'] = '2026-11-27'
    ledger['assessment_timezone'] = 'America/Los_Angeles'
    ledger['scoring_revision'] = {
        'from_map_version': '1.3.0', 'to_map_version': '1.4.0',
        'kind': 'total_preserving_hundredth_unit_refinement_with_prior_evidence_recognition',
        'date_utc': '2026-11-28', 'client_date': '2026-11-27', 'timezone': 'America/Los_Angeles',
        'human_operator': 'Li Botao',
        'proposal_author': 'ChatGPT, GPT-6 Astra Pro, /root/acceptance_audit',
        'implementation_author': 'ChatGPT, GPT-6 Astra Pro, /root',
        'user_request': 'continue to work until you reach 40.60. you can split this definition of score from 40.40 to 40.60 into 0.01',
        'parent_commit': INPUT, 'previous_assessment_commit': INPUT,
        'previous_ledger_blob': INPUT_LEDGER, 'previous_assessment_blob': INPUT_ASSESSMENT,
        'previous_assessment_path': 'history/map_1_3_0/assessment.json',
        'previous_milestone_tree': '08691f09f9d764616d18457665b66746304329f2',
        'original_map_version': '1.0.0', 'original_assessment_path': 'history/map_1_0_0/assessment.json',
        'original_route_scores': {'native_original': 25, 'native_corners': 26, 'wilson_majorana': 40},
        'old_to_new': {'B08.3': [child['id'] for child in children]},
        'preserved_original_milestones': 75, 'preserved_original_route_records': 225,
        'preserved_prior_part_records': 9, 'preserved_prior_part_route_records': 27,
        'preserved_prior_evidence_objects': len(original['evidence']), 'atomic_gate_count': 85,
        'category_budgets_unchanged': True,
        'previous_route_scores_rational': {route: rational(value) for route, value in previous.items()},
        'revised_accounting_baseline_rational': {route: rational(value) for route, value in baseline.items()},
        'no_new_proof_route_scores_rational': {route: rational(value) for route, value in baseline.items()},
        'new_mathematical_score_increment_rational': zeros,
        'accounting_only_score_increment_rational': accounting,
        'accounting_change_reason': reason, 'review_status': 'accepted',
        'review_evidence': [scientific_review, implementation_review],
        'accepted_revision_commit': args.science_commit,
        'baseline_completed_route_atoms': sorted(
            route + ':' + atom['id'] for milestone in ledger['milestones']
            for atom, _ in manager.atomic_entries(milestone) for route in routes
            if atom['routes'][route]['status'] == 'complete'),
        'reassessed_proof_commit': INPUT,
        'publication_condition': 'The branch is published only after a distinct actual-output preservation '
                                 'audit, exact source-tree verification and non-forced expected-head update.'}
    ledger['assessment_updates'].append({
        'commit': args.science_commit, 'previous_assessment': INPUT,
        'change_type': 'reviewed_map_1_4_prior_evidence_accounting_recognition',
        'summary': reason, 'route_point_deltas_rational': zeros,
        'accounting_only_point_deltas_rational': accounting,
        'completed_route_atoms': ['wilson_majorana:B08.3.1', 'wilson_majorana:B08.3.2'],
        'reassessed_proof_commit': INPUT,
        'completed_conjunctions_without_extra_credit': [],
        'previous_current_pr_evidence': {'pull_request': 166, 'commit': INPUT, 'state_at_assessment': 'open'}})
    ledger['review_scope'] += (' The map 1.4.0 refinement has a distinct scientific-conjunction and '
                              'nonoverlap review and a separate implementation review. It recognizes two '
                              'earlier proved obligations for 1/50 accounting-only credit. No original '
                              'acceptance, prior route record or previous proof credit is replaced. '
                              'Actual tuning remains open and new supporting calculations receive no '
                              'additional completion credit.')
    errors = manager.validate(ledger)
    assert not errors, errors
    result = manager.assess(ledger)
    assert result['route_scores'] == baseline
    assert result['atomic_gate_count'] == 85
    assert result['assessment_updates'] == []
    assert ledger['evidence'][:len(original['evidence'])] == original['evidence']
    for before, after in zip(original['milestones'], ledger['milestones']):
        clean = copy.deepcopy(after)
        if before['id'] == 'B08':
            clean['credit_parts'][2] = restored
        assert clean == before, before['id']
    products = manager.products(ledger)
    report = {'science_commit': args.science_commit, 'map_version': '1.4.0',
              'route_scores_rational': result['route_scores_rational'],
              'accounting_only_increment': accounting, 'new_mathematical_score_increment': zeros,
              'atomic_gates': 85, 'preserved_prior_evidence': len(original['evidence']),
              'new_evidence_records': len(ledger['evidence']) - len(original['evidence']),
              'prior_original_records_reconstructed_exactly': True,
              'native_scores_unchanged': True, 'applied': args.apply}
    if args.apply:
        target = ROOT / 'n1/milestones'
        new_ledger = (manager.exact_json(ledger) + '\n').encode()
        assert blob((target / 'ledger.json').read_bytes()) in (INPUT_LEDGER, blob(new_ledger)), \
            'The live local ledger changed; preserve and integrate it before retrying.'
        (target / 'ledger.json').write_bytes(new_ledger)
        for name, content in products.items():
            (target / name).write_text(content)
        for name, appendix in [('workflow.md', 'workflow_appendix_draft.md'),
                               ('revisions.md', 'revisions_entry_draft.md')]:
            (target / name).write_bytes((frozen / name).read_bytes() + b'\n\n' +
                                       (PACKET / 'refinement' / appendix).read_bytes())
        accepted = ('# Map 1.4.0 adoption record\n\n'
                    '**Accepted after distinct scientific and implementation review.** '
                    'The same-evidence Wilson baseline is 2021/50=40.42; accounting recognition 1/50, '
                    'new mathematical score increment 0. Original B08.3 remains partial.\n\n'
                    f'[Immutable review and proposal](https://github.com/{REPOSITORY}/tree/'
                    f'{args.science_commit}/{RELATIVE}/refinement). '
                    'The frozen pending proposal below records what was reviewed; its pending labels '
                    'are retained as historical text.\n\n---\n\n')
        (target / 'B08_refinement_1_4.md').write_text(accepted +
            (PACKET / 'refinement/B08_refinement_1_4.md').read_text())
        (PACKET / 'integration/accounting_application_receipt.json').write_text(
            json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
