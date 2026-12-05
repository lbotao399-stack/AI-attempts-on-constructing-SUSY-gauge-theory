"""Reproduce the A09 and E01 assessment from the reviewed merge of PR 316."""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import manage

BASE = '16b339afb085c1c1a8dfa6ca6f02ec49f55d221f'
PROOF = 'dfa1742ec9a35b53182ff7d5ee7d0a2a3bdd17c7'
LEDGER = '00146e898eef008eeaa0c99a22bff5063f11e864'
ROUTE = 'adjoint_overlap'
PACKET = 'n1/research/overlap_adjoint_20261205/'
GATES = {
    'A09': {
        'files': [
            ('nonabelian_center_index.md', 'proof_note', 'Sections 1–5', 'Index-preserving subdivision, center obstruction and full Ward law.'),
            ('onsite_axial_sources.md', 'proof_note', 'Full polynomial identity', 'Exact onsite axial character with invertible contact and zero-mode saturation.'),
            ('nonabelian_index_review.md', 'scope_review', 'Items 1–4', 'Independent full-collar, thermal, source and topological acceptance.'),
        ],
        'conclusion': 'On every admitted center-twisted field the adjoint index modulo four is the Pontryagin square of the binary flux. The exact source transformation retains its mass term, contacts and saturation.',
        'hypotheses': ['Each full round starts with represented defect at most 1/60. Intermediate directional splits stay at or below 1/48 and preserve the kernel gap.', 'The temporal spin line is separate from the oriented colour bundle. The flux response holds for undivided coefficients even at zero vacuum Pfaffian.'],
        'next': 'Use the all-field sign in the interacting mass and local current estimates.',
    },
    'E01': {
        'files': [
            ('e01_symmetry_audit.md', 'proof_note', 'Rotation group, operator basis and quotient', 'All thermal rectangular spatial period patterns and current-breaking jets through dimension nine halves.'),
            ('e01_rectangular_review.md', 'scope_review', 'Character and variational checks', 'Independent Clifford, symmetry, contact and canonical jet quotient review.'),
        ],
        'conclusion': 'The exact thermal symmetry and axial source law classify all finite-jet spinor mixing channels through dimension nine halves, including divergences and variational terms. The residual spaces have dimensions 16, 8 and 2.',
        'hypotheses': ['Axis reflections preserve the seam and only equal spatial periods can permute. All three cases and the actual source parity enter the count.', 'The A09 contact-conjugated axial law fixes the massless selection. The canonical target equations are used only for the stated formal jet quotient.'],
        'next': 'Bound the corresponding coefficients in the renormalized physical supercurrent Ward identity.',
    },
}


def git(*args):
    return subprocess.check_output(['git', *args], cwd=HERE)


def build():
    tree = git('rev-parse', BASE+'^{tree}').decode().strip()
    if git('rev-parse', BASE+':n1/milestones/ledger.json').decode().strip() != LEDGER:
        raise ValueError('Unexpected assessment input')
    data = json.loads(git('cat-file', 'blob', LEDGER), parse_float=Fraction)
    before = manage.assess(data)
    if before['route_scores'][ROUTE] != 28 or manage.validate(data):
        raise ValueError('Invalid baseline')
    if subprocess.run(['git', 'merge-base', '--is-ancestor', PROOF, BASE], cwd=HERE).returncode:
        raise ValueError('Evidence is absent from assessed main')
    for gate, packet in GATES.items():
        row = next(row for row in data['milestones'] if row['id'] == gate)
        if row['weight'] != 1 or row['routes'][ROUTE]['status'] == 'complete':
            raise ValueError('Cannot award '+gate)
        refs = []
        for filename, kind, sections, scope in packet['files']:
            path = PACKET+filename
            ref = PROOF+':'+path
            blob = git('rev-parse', ref).decode().strip()
            if blob != git('rev-parse', BASE+':'+path).decode().strip():
                raise ValueError('Evidence differs from merged bytes: '+filename)
            data['evidence'].append(dict(id=ref, path=path, commit=PROOF, blob_sha=blob,
                availability='assessed_main', pull_request=316, kind=kind,
                url='https://github.com/'+data['repository']+'/blob/'+PROOF+'/'+path))
            refs.append(dict(source=ref, sections=sections, scope=scope))
        row['routes'][ROUTE] = dict(status='complete', closure_note=packet['conclusion'],
            closure_evidence=refs, hypothesis_checks=packet['hypotheses'],
            excluded_claims=['Critical source bounds, renormalized mass and continuum supersymmetry remain open.'],
            next_action=packet['next'])
        row['evidence'].extend(refs)
    data['priority_queue'] = [item for item in data['priority_queue']
                              if (item['route'], item['milestone']) != (ROUTE, 'A09')]
    data['main_evidence_commits'].append(PROOF)
    data.update(assessed_main=BASE, assessed_main_tree=tree)
    data['route_assessment_scopes'][ROUTE].update(assessed_main=BASE, latest_scope_review_commit=PROOF)
    data['assessment_updates'].append(dict(commit=PROOF, previous_assessment=BASE,
        change_type='reviewed_overlap_center_index_and_rectangular_mixing',
        summary='PR 316 proves the all-admitted overlap center index and thermal rectangular current-jet classification. Concurrent PR 268 index evidence concerns the same A09 award.',
        route_point_deltas_rational={r:manage.rational_record(2 if r==ROUTE else 0) for r in before['route_scores']},
        accounting_only_point_deltas_rational={r:manage.rational_record(0) for r in before['route_scores']},
        completed_route_atoms=[ROUTE+':'+gate for gate in GATES]))
    data['review_scope'] += ' The full-collar center-axial law and rectangular current mixing classification in merged PR 316 complete overlap A09 and E01 under the original criteria.'
    errors = manage.validate(data)
    if errors:
        raise ValueError(errors)
    out = manage.assess(data)
    if out['route_scores'] != (before['route_scores'] | {ROUTE:30}) or out['main_only_route_scores'] != (before['main_only_route_scores'] | {ROUTE:22}):
        raise ValueError('Assessment mismatch')
    return data


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('output_directory', type=Path)
    output = parser.parse_args().output_directory
    output.mkdir(parents=True, exist_ok=True)
    ledger = build()
    for name, content in {'ledger.json':manage.exact_json(ledger)+'\n', **manage.products(ledger)}.items():
        (output/name).write_text(content, encoding='utf-8')
