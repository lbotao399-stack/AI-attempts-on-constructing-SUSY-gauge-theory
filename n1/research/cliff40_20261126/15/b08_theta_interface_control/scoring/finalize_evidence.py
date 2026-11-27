#!/usr/bin/env python3
"""Apply one reviewed absolute-anchor completion at a real verified science pin.

No remote writes. The actual science tree must already contain the pending
candidate, proof, analytic review, criterion review and implementation review.
The full prior evidence and every other scientific route record are retained.
"""
from __future__ import annotations
import argparse
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re

STAGE = Path(__file__).resolve().parent
PACKET = STAGE.parent / 'b08-next40p32'
HERE = STAGE / 'work/n1/milestones'
PREFIX = 'n1/research/cliff40_20261126/15/b08_theta_interface_control/'
REPO = 'lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory'
PARENT = '9b4dac37de58729ce0734963ab47e287e1cfee33'
REQUIRED = {
    'scope/absolute_original_determinant_anchor.md': 'proof_note',
    'response/reviews/absolute_determinant_anchor_review.md': 'scope_review',
    'reviews/absolute_anchor_scope_review.md': 'scope_review',
    'reviews/absolute_anchor_implementation_review.md': 'scope_review'
}
ALLOWED_KINDS = {'proof_note', 'scope_review', 'finite_certificate', 'verification_script',
                 'verification_record', 'status_note'}


def digest(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--science-commit', required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.science_commit), 'Invalid actual commit identifier')
    verified = json.loads((STAGE / 'science_tree_verified.json').read_text())
    require(verified.get('verified') is True and verified['commit'] == args.science_commit
            and verified['parent_commit'] == PARENT, 'Actual science commit and parent not verified')
    files = verified['files']
    require(files.get(PREFIX + 'scoring/finalize_evidence.py') == digest(Path(__file__).read_bytes())['git_blob'],
            'Finalization helper differs from its reviewed science-tree blob')
    manifest_raw = (PACKET / 'evidence_manifest.json').read_bytes()
    require(files.get(PREFIX + 'evidence_manifest.json') == digest(manifest_raw)['git_blob'],
            'The evidence manifest is not the actual science-tree blob')
    manifest = json.loads(manifest_raw)
    require(manifest['scientific_parent'] == PARENT and manifest['repository_prefix'] == PREFIX,
            'Wrong evidence packet')
    rows = manifest['evidence']
    require(isinstance(rows, list) and rows, 'Empty evidence manifest')
    checked = {}
    for row in rows:
        path = PurePosixPath(row['path'])
        require(not path.is_absolute() and '..' not in path.parts
                and path.as_posix() == row['path'] and '\\' not in row['path'], 'Invalid evidence path')
        require(row['path'] not in checked and row['kind'] in ALLOWED_KINDS, 'Duplicate path or unknown evidence kind')
        require(isinstance(row['scope'], str) and row['scope'].strip(), 'Missing evidence scope')
        require(set(row['attach_to']) <= {'B08', 'B08.2', 'B08.2.2', 'B08.2.2.1'}
                and 'B08' in row['attach_to'] and len(set(row['attach_to'])) == len(row['attach_to']),
                'Unexpected evidence attachment')
        actual = digest((PACKET / row['path']).read_bytes())
        require(all(row[k] == actual[k] for k in ('bytes', 'sha256', 'git_blob')),
                'Local evidence changed: ' + row['path'])
        require(files.get(PREFIX + row['path']) == actual['git_blob'],
                'Actual science evidence mismatch: ' + row['path'])
        checked[row['path']] = row
    for path, kind in REQUIRED.items():
        require(path in checked and checked[path]['kind'] == kind, 'Missing required proof or distinct review')
    raw = (HERE / 'ledger.json').read_bytes()
    require(files.get('n1/milestones/ledger.json') == digest(raw)['git_blob'],
            'Current ledger is not the actual published pending candidate')
    data = json.loads(raw, parse_float=Fraction)
    pending = copy.deepcopy(data)
    require(data['map_version'] == '1.3.0' and data['scoring_revision']['review_status'] == 'pending'
            and len(data['evidence']) == 700, 'Candidate state or evidence count changed')
    b08 = next(m for m in data['milestones'] if m['id'] == 'B08')
    wellposed = b08['credit_parts'][1]
    condition = wellposed['credit_parts'][1]
    anchor = condition['credit_parts'][0]
    require(anchor['id'] == 'B08.2.2.1' and condition['credit_parts'][1]['id'] == 'B08.2.2.2',
            'Unexpected criterion structure')
    targets = {r['id']: r for r in (b08, wellposed, condition, anchor)}
    prior_lengths = {key: len(value.get('evidence', [])) for key, value in targets.items()}
    references = {}
    for row in rows:
        repository_path = PREFIX + row['path']
        source = args.science_commit + ':' + repository_path
        data['evidence'].append({
            'id': source, 'path': repository_path, 'commit': args.science_commit,
            'blob_sha': row['git_blob'], 'availability': 'open_pull_request', 'pull_request': 166,
            'kind': row['kind'], 'url': f'https://github.com/{REPO}/blob/{args.science_commit}/{repository_path}'
        })
        ref = {'source': source, 'sections': row.get('sections', 'Complete stated proof and verification boundary'),
               'scope': row['scope']}
        references[row['path']] = ref
        for target in row['attach_to']:
            targets[target]['evidence'].append(copy.deepcopy(ref))
    old_anchor_state = copy.deepcopy(anchor['routes']['wilson_majorana'])
    require(old_anchor_state['status'] == 'partial', 'Anchor was already scored')
    anchor['routes']['wilson_majorana'] = {
        'status': 'complete',
        'closure_note': 'The separately reviewed exact leading mass coefficient and complete charged-line transfer bound give an explicit positive absolute lower bound for the original normalized Ward determinant on explicit-width admitted subintervals at every required cutoff of one allowed simultaneous running family. The stronger theorem holds at every beta at least four and therefore removes the old exceptional-coupling condition. This closes only absolute physical calibration; it does not place an actual critical mass in those intervals or show sufficient conditioning for tuning.',
        'closure_evidence': [copy.deepcopy(references[path]) for path in REQUIRED],
        'hypothesis_checks': [
            'Original theta-zero compact Wilson gauge law and physical adjoint Majorana field, complete clovers, original spinor/color positions and independent integrated histories are retained.',
            'Three divides N, N at least 36, t=N/3, beta at least4 and the full signed mass cap |m| at most1/2592.',
            'The normalized margin includes the original physical Z_N squared, with explicit cutoff and coupling dependence and no unknown interacting determinant value.',
            'One fixed positive allowed running constant is used at all sufficiently large required periods; the proof holds for every such fixed constant.',
            'Distinct analytic and scientific criterion reviews accept this finite absolute-calibration scope. Finite symbolic checks alone are not used as the analytic supplier.'
        ],
        'excluded_claims': [
            'No actual tuned-mass inclusion or sufficient conditioning on its critical domain.',
            'No numerator sign, physical residual limit, compatible critical trajectory or renormalized full-source norm.',
            'No physical mass gap, cutoff-independent determinant floor, power-law signal, native-route transfer or general-theta construction score.'
        ],
        'remaining_condition': '',
        'next_action': 'Use the absolute calibration to address the actual-domain applicability and sufficient losses retained in B08.2.2.2; construct the original tuning and trajectory under B08.3-B08.5.'
    }
    revision = data['scoring_revision']
    revision.update({
        'kind': 'total_preserving_refinement_with_new_absolute_calibration_credit',
        'review_status': 'accepted',
        'review_evidence': [copy.deepcopy(references[path]) for path in REQUIRED if REQUIRED[path] == 'scope_review'],
        'accepted_proof_commit': args.science_commit,
        'accepted_proof_evidence': [copy.deepcopy(references['scope/absolute_original_determinant_anchor.md'])],
        'finalization_author': 'ChatGPT, GPT-6 Astra Pro, /root',
        'new_mathematical_score_increment_rational': {
            r: {'numerator': int(r == 'wilson_majorana'), 'denominator': 50 if r == 'wilson_majorana' else 1}
            for r in ('native_original', 'native_corners', 'wilson_majorana')
        },
        'accounting_change_reason': 'Map 1.3.0 preserves the complete B08.2.2 tenth and all earlier scientific criteria. Old evidence under the new subdivision remains exactly Wilson 403/10=40.3, so accounting alone adds zero. The newly proved and separately reviewed quantitative absolute calibration completes only Wilson B08.2.2.1, adding 1/50 and giving 1008/25=40.32. The residual actual-domain leaf B08.2.2.2 stays partial. Original B08 stays open, and actual critical-domain adequacy, tuning, trajectory and renormalized source obligations remain unproved. Native 25/26 remain unchanged; the general-theta family is unassessed.',
        'publication_condition': 'The complete proof, distinct analytic and scientific-conjunction reviews, implementation review and exact pending candidate are pinned at actual science commit ' + args.science_commit + '. This evidence application requires a further distinct actual-output audit before the branch is submitted.'
    })
    data['evidence_branches'].append({'pull_request': 166, 'commit': args.science_commit, 'state_at_assessment': 'open'})
    data['assessment_updates'].append({
        'commit': args.science_commit, 'previous_assessment': PARENT,
        'change_type': 'reviewed_absolute_calibration_with_total_preserving_map_refinement',
        'summary': revision['accounting_change_reason'],
        'route_point_deltas_rational': copy.deepcopy(revision['new_mathematical_score_increment_rational']),
        'accounting_only_point_deltas_rational': copy.deepcopy(revision['accounting_only_score_increment_rational']),
        'completed_route_atoms': ['wilson_majorana:B08.2.2.1']
    })
    data['review_scope'] += (' The absolute-anchor packet at ' + args.science_commit +
        ' has distinct internal AI analytic, criterion and implementation reviews. Only the newly quantified absolute calibration is credited as B08.2.2.1. Candidate intervals do not locate actual critical masses. The complete theta-interface source estimates are supporting unscored results. No external human refereeing or formal proof verification is claimed.')
    restored = copy.deepcopy(data)
    restored['evidence'] = restored['evidence'][:700]
    restored['scoring_revision'] = pending['scoring_revision']
    restored['evidence_branches'].pop()
    restored['assessment_updates'].pop()
    restored['review_scope'] = pending['review_scope']
    rb = next(m for m in restored['milestones'] if m['id'] == 'B08')
    rw = rb['credit_parts'][1]; rc = rw['credit_parts'][1]; ra = rc['credit_parts'][0]
    ra['routes']['wilson_majorana'] = old_anchor_state
    for record in (rb, rw, rc, ra):
        record['evidence'] = record['evidence'][:prior_lengths[record['id']]]
    require(restored == pending, 'Undeclared scientific or metadata mutation')
    require(files.get('n1/milestones/manage.py') == digest((HERE / 'manage.py').read_bytes())['git_blob'],
            'Milestone manager differs from its reviewed science-tree blob')
    spec = importlib.util.spec_from_file_location('final_absolute_anchor_manager', HERE / 'manage.py')
    manager = importlib.util.module_from_spec(spec); spec.loader.exec_module(manager)
    require(manager.validate(data) == [], 'Final ledger validation failed: ' + repr(manager.validate(data)))
    result = manager.assess(data)
    require(result['route_scores'] == {'native_original': 25, 'native_corners': 26, 'wilson_majorana': Fraction(1008, 25)}
            and result['atomic_gate_count'] == 81, 'Unexpected exact assessed score or count')
    proposal = (HERE / 'B08_refinement_1_3.md').read_text()
    require(files.get('n1/milestones/B08_refinement_1_3.md') == digest(proposal.encode())['git_blob'], 'Proposal differs from actual reviewed pin')
    old_status = ('**Status: pending distinct scientific and implementation review; no new\ncompletion credit.** The pending assessment remains Wilson\n\\(403/10=40.3\\), native original 25 and native corners 26.')
    require(proposal.count(old_status) == 1, 'Pending status paragraph changed')
    proposal = proposal.replace(old_status, '**Status: accepted after distinct analytic, scientific-conjunction and implementation review.** Only Wilson B08.2.2.1 is newly complete. The exact score is \\(1008/25=40.32\\); native scores remain 25 and 26. The pending proposal and its 40.3 baseline below are preserved as the publication history.')
    proposal += ('\n\n## 6. Accepted evidence application\n\nThe exact pending candidate, complete determinant theorem and separately attributed reviews are published at actual commit ' + args.science_commit + '. Only Wilson B08.2.2.1 is changed to complete.\n\n')
    for path in REQUIRED:
        proposal += '- [' + path + '](https://github.com/' + REPO + '/blob/' + args.science_commit + '/' + PREFIX + path + ')\n'
    proposal += '\nThe exact accounting is 403/10 + 1/50 = 1008/25 = 40.32; accounting-only credit is zero. All 700 prior evidence objects and every prior route record remain. B08.2.2.2 and both conditioning parents remain partial; original B08 remains open. No actual critical-domain inclusion or general-theta score is inferred. The separate output audit is recorded with the published assessment.\n'
    (HERE / 'ledger.json').write_text(manager.exact_json(data) + '\n')
    for name, text in manager.products(data).items():
        (HERE / name).write_text(text)
    (HERE / 'B08_refinement_1_3.md').write_text(proposal)
    receipt = {
        'author': 'ChatGPT, GPT-6 Astra Pro, /root', 'scientific_parent': PARENT,
        'actual_science_commit': args.science_commit, 'actual_science_tree': verified['tree_sha'],
        'pending_ledger': digest(raw), 'evidence_manifest': digest(manifest_raw),
        'retained_prior_evidence': 700, 'added_evidence': len(rows),
        'old_pending_candidate_recovered_exactly': True, 'completed_atom': 'wilson_majorana:B08.2.2.1',
        'route_scores_rational': result['route_scores_rational'],
        'accounting_only_increment_rational': revision['accounting_only_score_increment_rational'],
        'output_files': {p.name: digest(p.read_bytes()) for p in
                         [HERE / name for name in ['ledger.json', 'assessment.json', 'README.md', 'catalog.md', 'B08_refinement_1_3.md']]},
        'scope': 'Actual execution receipt. Distinct output and remote-tree audit still required before submission.'
    }
    (STAGE / 'evidence_finalization_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'finalized': True, 'actual_science_commit': args.science_commit,
                      'evidence_count': len(data['evidence']), 'score': '1008/25', 'decimal': '40.32'}))


if __name__ == '__main__':
    main()
