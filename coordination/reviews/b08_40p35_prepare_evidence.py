#!/usr/bin/env python3
"""Append reviewed theta-continuation evidence at a verified science commit.

This is an evidence-only update. The historical theta-zero map, every
criterion and route record, and the exact assessment bytes are preserved.
The enlarged theta-dependent family remains unassessed; no 40.35 is claimed.
Run only after science_tree_verified.json records the actual new commit.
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
import subprocess
import sys

ROOT = Path('/workspace/scratch/ce0394b0c606')
STAGE = ROOT / 'submission40p35'
PACKET = ROOT / 'b08-next40p35'
WORK = STAGE / 'work'
MILESTONES = WORK / 'n1/milestones'
PREFIX = 'n1/research/cliff40_20261126/15/b08_theta_family/'
PARENT = '441e3e58991506885146b25f1708432528c0c093'
PARENT_TREE = 'e662dc5aba0c85ba995213b81be9b49ce498dc6e'
REPOSITORY = 'lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory'
PRIOR_EVIDENCE_COUNT = 685
PARENT_BLOB_COUNT = 1731
ALLOWED_TARGETS = {'B08', 'B08.2', 'B08.2.2', 'B08.3', 'B08.5'}
DEFAULT_TARGETS = ['B08', 'B08.2', 'B08.2.2']
ALLOWED_KINDS = {'proof_note', 'verification_script', 'finite_certificate',
                 'scope_review', 'status_note', 'verification_record'}
DEFAULT_SCOPE = (
    'Reviewed bounded continuation: an exact integer theta family retaining '
    'all original fields and sources, a joint normalized source domain '
    'including a polynomial negative N^-4 mass tube, the complete charge-interface '
    'Ward contribution, and conditional transport of an existing original '
    'determinant margin. This supplies no absolute determinant lower anchor '
    'or actual tuned critical domain. The historical theta-zero Wilson '
    'assessment remains 403/10; the enlarged theta family is unassessed. '
    'No new milestone completion or 40.35 score is claimed.'
)


def require(value, message):
    if not value:
        raise RuntimeError(message)


def digest(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(
                b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()}


def b08_targets(ledger):
    b08 = next(m for m in ledger['milestones'] if m['id'] == 'B08')
    targets = {'B08': b08}
    for part in b08['credit_parts']:
        targets[part['id']] = part
        for child in part.get('credit_parts', []):
            targets[child['id']] = child
    require(ALLOWED_TARGETS <= targets.keys(), 'A declared B08 evidence target is absent.')
    return targets


def read_manifest():
    raw = (STAGE / 'evidence_manifest.json').read_bytes()
    manifest = json.loads(raw)
    require(isinstance(manifest, dict), 'The evidence manifest must be an object.')
    require(manifest.get('scientific_parent') == PARENT
            and manifest.get('repository_prefix') == PREFIX,
            'The evidence manifest targets a different input or packet.')
    rows = manifest.get('evidence')
    require(isinstance(rows, list) and rows, 'The evidence manifest must contain entries.')
    seen = set()
    normalized = []
    for row in rows:
        require(isinstance(row, dict), 'Every evidence entry must be an object.')
        require(set(row) <= {'path', 'kind', 'scope', 'sections', 'attach_to',
                             'sha256', 'git_blob', 'bytes'},
                'Unknown evidence-entry field: ' + repr(set(row)))
        relative = row.get('path')
        require(isinstance(relative, str) and relative,
                'Every evidence entry needs a relative path.')
        path = PurePosixPath(relative)
        require(not path.is_absolute() and '..' not in path.parts
                and path.as_posix() == relative and '\\' not in relative,
                'Invalid relative evidence path: ' + relative)
        require(relative not in seen, 'Duplicate evidence path: ' + relative)
        seen.add(relative)
        require(row.get('kind') in ALLOWED_KINDS,
                'Unknown evidence kind for ' + relative)
        targets = row.get('attach_to', DEFAULT_TARGETS)
        require(isinstance(targets, list) and targets
                and all(isinstance(item, str) for item in targets)
                and len(targets) == len(set(targets))
                and set(targets) <= ALLOWED_TARGETS and 'B08' in targets,
                'Evidence attachments may only append the declared B08 arrays: ' + relative)
        scope = row.get('scope', DEFAULT_SCOPE)
        sections = row.get('sections', 'Complete stated scope and verification boundary')
        require(isinstance(scope, str) and scope.strip()
                and isinstance(sections, str) and sections.strip(),
                'Evidence scope and sections must be nonempty text: ' + relative)
        normalized.append({**row, 'attach_to': list(targets),
                           'scope': scope, 'sections': sections})
    require(any(row['kind'] == 'proof_note' for row in normalized)
            and any(row['kind'] == 'scope_review' for row in normalized),
            'The bounded packet must retain proof and distinct scope-review evidence.')
    return raw, normalized


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--science-commit', required=True)
    args = parser.parse_args()
    commit = args.science_commit
    require(re.fullmatch('[0-9a-f]{40}', commit) and commit != PARENT,
            'An actual newly created and verified science commit is required.')

    baseline_raw = (STAGE / 'parent_tree_verified.json').read_bytes()
    baseline = json.loads(baseline_raw)
    require(baseline.get('verified') is True and baseline.get('commit') == PARENT
            and baseline.get('tree_sha') == PARENT_TREE
            and isinstance(baseline.get('files'), dict)
            and len(baseline['files']) == PARENT_BLOB_COUNT,
            'The baseline is not the verified complete actual input tree.')
    publication_raw = (STAGE / 'science_tree_verified.json').read_bytes()
    publication = json.loads(publication_raw)
    require(publication.get('verified') is True
            and publication.get('commit') == commit
            and publication.get('parent_commit') == PARENT
            and isinstance(publication.get('files'), dict)
            and re.fullmatch('[0-9a-f]{40}', publication.get('tree_sha', '')),
            'Wrong or incomplete actual science publication receipt.')
    require(all(publication['files'].get(path) == blob
                for path, blob in baseline['files'].items()),
            'Science publication changed or omitted an inherited blob.')
    added_paths = set(publication['files']) - set(baseline['files'])
    require(added_paths and all(path.startswith(PREFIX) for path in added_paths)
            and not any(path.startswith(PREFIX) for path in baseline['files']),
            'Science publication is not an additive packet in the declared new directory.')

    manifest_raw, evidence = read_manifest()
    guarded_names = ('ledger.json', 'assessment.json', 'manage.py',
                     'README.md', 'catalog.md', 'obstructions.md')
    guarded = {}
    for name in guarded_names:
        raw = (MILESTONES / name).read_bytes()
        require(digest(raw)['git_blob'] == baseline['files']['n1/milestones/' + name],
                'Staged canonical file differs from the exact input: ' + name)
        guarded[name] = raw
    before = json.loads(guarded['ledger.json'], parse_float=Fraction)
    require(before['map_version'] == '1.2.0'
            and len(before['evidence']) == PRIOR_EVIDENCE_COUNT,
            'Unexpected reviewed assessment baseline.')
    after = copy.deepcopy(before)

    spec = importlib.util.spec_from_file_location(
        'b08_theta_bounded_evidence_manager', MILESTONES / 'manage.py')
    manager = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(manager)
    require(not manager.validate(before), 'The exact canonical input does not validate.')
    old_assessment = guarded['assessment.json']
    assessed_before = manager.assess(before)
    require(assessed_before['route_scores'] == {
                'native_original': 25, 'native_corners': 26,
                'wilson_majorana': Fraction(403, 10)}
            and assessed_before['milestone_count'] == 75
            and assessed_before['atomic_gate_count'] == 80,
            'The historical reviewed route totals or gate counts changed.')
    require(manager.products(before)['assessment.json'].encode('utf-8') == old_assessment,
            'The input assessment does not reproduce its exact bytes.')

    targets = b08_targets(after)
    appended_refs = {key: [] for key in ALLOWED_TARGETS}
    pins = []
    old_ids = {item['id'] for item in before['evidence']}
    for row in evidence:
        relative, kind = row['path'], row['kind']
        local = PACKET / relative
        require(local.is_file() and not local.is_symlink(),
                'Evidence must be an actual local packet file: ' + relative)
        data = local.read_bytes()
        pin = digest(data)
        for field in ('bytes', 'sha256', 'git_blob'):
            require(field not in row or row[field] == pin[field],
                    'Manifest content pin differs: ' + relative + ' / ' + field)
        path = PREFIX + relative
        require(path in added_paths and publication['files'].get(path) == pin['git_blob'],
                'Evidence differs from the actual published science tree: ' + relative)
        source = commit + ':' + path
        require(source not in old_ids, 'Evidence already exists in the baseline: ' + source)
        after['evidence'].append({
            'id': source, 'path': path, 'commit': commit,
            'blob_sha': pin['git_blob'], 'availability': 'open_pull_request',
            'pull_request': 166, 'kind': kind,
            'url': 'https://github.com/' + REPOSITORY + '/blob/' + commit + '/' + path})
        reference = {'source': source, 'sections': row['sections'], 'scope': row['scope']}
        for target in row['attach_to']:
            targets[target]['evidence'].append(copy.deepcopy(reference))
            appended_refs[target].append(copy.deepcopy(reference))
        pins.append({'path': path, 'kind': kind, 'attach_to': row['attach_to'], **pin})

    input_note = (
        'PR166 theta continuation at ' + commit + ' supplies an explicitly declared '
        'integer theta extension retaining the complete original fields and sources, '
        'its finite Fourier and flat-center/parity identities, a joint zero-free '
        'mass/coupling/theta domain and all-source coefficient bounds with polynomial '
        'prices on a negative N^-4 mass tube, the full charge-interface Ward term, '
        'and conditional transport of a previously supplied original determinant '
        'margin. The actual critical domain and an absolute Ward determinant '
        'lower anchor remain missing. The new theta family requires its own '
        'rough-field locality, anomaly and interacting-continuum assessment. '
        'The historical theta-zero map 1.2.0 Wilson assessment is still 403/10 = '
        '40.3, with native scores 25 and 26. Those scores are not an assessment '
        'of the enlarged theta family. No new gate or requested 40.35 is established.')
    targets['B08']['input_notes'].append(input_note)
    zero = {route: {'numerator': 0, 'denominator': 1}
            for route in ('native_original', 'native_corners', 'wilson_majorana')}
    after['assessment_updates'].append({
        'commit': commit, 'previous_assessment': PARENT,
        'summary': (
            'Reviewed bounded theta-continuation evidence and complete-source '
            'estimates are appended without changing the historical theta-zero '
            'assessment. Exact charge completion, the polynomial negative N^-4 '
            'source tube, charge-interface Ward terms and conditional determinant '
            'transport do not establish the absolute determinant anchor on an '
            'actual tuned domain. The enlarged theta-dependent family is unassessed. '
            'All 75 original criteria, 80 atomic gates, route records and prior '
            '685 evidence objects are preserved. Map 1.2.0 and exact historical '
            'scores 25, 26, 403/10 remain unchanged; no 40.35 is claimed.'),
        'change_type': 'reviewed_bounded_evidence_only',
        'route_point_deltas_rational': zero,
        'new_mathematical_point_deltas_rational': copy.deepcopy(zero),
        'accounting_only_point_deltas_rational': copy.deepcopy(zero),
        'completed_route_atoms': [], 'proof_and_review_commit': commit,
    })

    # Remove exactly the recorded append operations and compare the whole
    # ledger, not a selected list of criteria or scores. Every route field,
    # earlier evidence object, acceptance and revision must survive unchanged.
    restored = copy.deepcopy(after)
    require(restored['evidence'][:PRIOR_EVIDENCE_COUNT] == before['evidence'],
            'Earlier evidence objects were modified.')
    del restored['evidence'][PRIOR_EVIDENCE_COUNT:]
    restored['assessment_updates'].pop()
    restored_targets = b08_targets(restored)
    restored_targets['B08']['input_notes'].pop()
    for key, refs in appended_refs.items():
        if refs:
            require(restored_targets[key]['evidence'][-len(refs):] == refs,
                    'An evidence suffix differs from the declared append: ' + key)
            del restored_targets[key]['evidence'][-len(refs):]
    require(restored == before, 'An undeclared ledger field was modified.')
    errors = manager.validate(after)
    require(not errors, 'Canonical validation failed: ' + repr(errors))
    new_products = manager.products(after)
    require(new_products['assessment.json'].encode('utf-8') == old_assessment,
            'Evidence-only preparation changed the exact assessment bytes.')
    require(new_products['obstructions.md'].encode('utf-8') == guarded['obstructions.md'],
            'Evidence-only preparation changed the obstruction register.')
    output = {'ledger.json': (manager.exact_json(after, indent=2) + '\n').encode('utf-8')}
    output.update({name: content.encode('utf-8') for name, content in new_products.items()})
    require(set(output) <= set(guarded), 'The manager would write an unguarded file.')
    # All proof, scope, full-ledger and byte-preservation guards run before
    # the first staged write. Restore the original staged bytes on failure.
    try:
        for name, raw in output.items():
            (MILESTONES / name).write_bytes(raw)
        result = subprocess.run(
            [sys.executable, '-I', '-B', str(MILESTONES / 'manage.py'), 'check'],
            cwd=WORK, text=True, capture_output=True)
        require(result.returncode == 0, result.stdout + result.stderr)
        require((MILESTONES / 'assessment.json').read_bytes() == old_assessment,
                'The actual output assessment differs from the input.')
    except BaseException:
        for name in output:
            (MILESTONES / name).write_bytes(guarded[name])
        raise

    changed = [name for name, raw in output.items() if raw != guarded[name]]
    require(set(changed) <= {'ledger.json', 'README.md', 'catalog.md'},
            'An undeclared canonical output changed.')
    receipt = {
        'input_commit': PARENT, 'science_commit': commit,
        'prior_evidence_count': PRIOR_EVIDENCE_COUNT,
        'new_evidence_count': len(evidence), 'total_evidence_count': len(after['evidence']),
        'whole_original_ledger_restored_after_removing_declared_appends': True,
        'assessment_byte_identical': True,
        'assessment_git_blob': digest(old_assessment)['git_blob'],
        'historical_assessment_scope': 'Original theta-zero routes only.',
        'expanded_theta_family_assessment': 'unassessed',
        'requested_40_35_established': False,
        'route_scores_rational': manager.assess(after)['route_scores_rational'],
        'all_criteria_weights_route_records_unchanged': True,
        'appended_reference_counts': {key: len(value) for key, value in sorted(appended_refs.items())},
        'evidence_manifest_pin': digest(manifest_raw),
        'baseline_receipt_pin': digest(baseline_raw),
        'science_receipt_pin': digest(publication_raw),
        'helper_pin': digest(Path(__file__).read_bytes()),
        'evidence_pins': pins, 'manager_check_stdout': result.stdout.strip(),
        'changed_canonical_files': changed,
    }
    (STAGE / 'evidence_update_receipt.json').write_text(
        json.dumps(receipt, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'valid': True, 'new_evidence': len(evidence),
                      'assessment_unchanged': True,
                      'expanded_theta_family': 'unassessed',
                      'changed_canonical_files': changed}))


if __name__ == '__main__':
    main()
