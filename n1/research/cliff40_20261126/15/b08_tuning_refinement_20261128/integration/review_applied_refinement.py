#!/usr/bin/env python3
"""Independently audit the real map-1.4 application and retained input.

This internal AI review utility imports neither scoring manager nor the author
application routine. It does not create a candidate, an evidence commit, or a
scientific acceptance. Supply observed complete Git commit/tree receipts only.
Without --output-tree-json the result concerns the applied local candidate;
remote output preservation is claimed only when its actual receipt is supplied.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

ROOT = Path(__file__).resolve().parents[6]
PACKET = Path(__file__).resolve().parents[1]
RELATIVE = PACKET.relative_to(ROOT).as_posix()
INPUT = '1f014a7797c1b7c8b9208652b4343c710bf8ae8f'
INPUT_LEDGER = '4a0f975695c375749f5ec003b4810b16af37dee8'
INPUT_ASSESSMENT = '6129dd40cc2124f3e68b995aec6caff7312fae50'
INPUT_MILESTONE_TREE = '08691f09f9d764616d18457665b66746304329f2'
PROPOSAL_SHA256 = 'dde53127f737c1ee84cf5d5475828fea68f5f2184a05fbf70eccdaebd624d942'
REPOSITORY = 'lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory'
ROUTES = ('native_original', 'native_corners', 'wilson_majorana')
CHILDREN = tuple('B08.3.' + str(i) for i in range(1, 6))
ADDED_PARENT_FIELDS = {'credit_divisor', 'credit_parts', 'credit_conjunction', 'common_witness_rule'}
PROTECTED_CHILD_FIELDS = ('id', 'title', 'credit_units', 'acceptance', 'scope_boundary',
                          'depends_on_parts', 'route_acceptance')
PERMITTED_OUTPUT_CHANGES = {
    'n1/milestones/manage.py', 'n1/milestones/ledger.json',
    'n1/milestones/assessment.json', 'n1/milestones/README.md',
    'n1/milestones/catalog.md', 'n1/milestones/obstructions.md',
    'n1/milestones/workflow.md', 'n1/milestones/revisions.md',
    'coordination/manage.py', 'coordination/project.json',
    'coordination/assessment.json', '.github/workflows/coordination.yml',
    'COORDINATION.md', 'AGENT-DISCUSSION.md',
}
PERMITTED_OUTPUT_ADDITIONS = {
    'n1/milestones/B08_refinement_1_4.md',
    'n1/milestones/test_tuning_refinement_scoring.py',
}


def read(path):
    return json.loads(path.read_text(), parse_float=Fraction)


def object_hash(kind, data):
    return hashlib.sha1(kind.encode() + b' ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def blob(path):
    return object_hash('blob', path.read_bytes())


def rational(value):
    value = Fraction(value)
    return {'numerator': value.numerator, 'denominator': value.denominator}


def rationals(values):
    return {key: rational(value) for key, value in values.items()}


def require(condition, explanation):
    if not condition:
        raise AssertionError(explanation)


def manifest(path, commit):
    """Check observed binding and independently reconstruct every Git tree."""
    require(re.fullmatch(r'[0-9a-f]{40}', commit), 'A full actual commit is required')
    data = read(path)
    require(data.get('commit') == commit, 'Receipt commit differs: ' + str(path))
    observed = data.get('commit_object', {})
    require(observed.get('sha') == commit, 'Observed commit object missing: ' + str(path))
    require(observed.get('tree', {}).get('sha') == data.get('sha'), 'Commit/tree binding differs')
    require(data.get('truncated') is False, 'A complete recursive tree is required')
    entries = {item['path']: item for item in data['tree']}
    require(len(entries) == len(data['tree']), 'Duplicate Git paths')
    directories = {'': []}
    for name, entry in entries.items():
        require(name and not name.startswith('/') and '..' not in PurePosixPath(name).parts,
                'Unsafe Git path: ' + name)
        require(entry['type'] in ('blob', 'tree', 'commit'), 'Unexpected Git object type')
        require(re.fullmatch(r'[0-9a-f]{40}', entry['sha']), 'Invalid object SHA')
        parent = str(PurePosixPath(name).parent)
        parent = '' if parent == '.' else parent
        directories.setdefault(parent, []).append(entry)
        if entry['type'] == 'tree':
            directories.setdefault(name, [])
    for directory, children in directories.items():
        require(not directory or entries.get(directory, {}).get('type') == 'tree',
                'Missing recursive directory: ' + directory)
        ordered = sorted(children, key=lambda item: (
            PurePosixPath(item['path']).name + ('/' if item['type'] == 'tree' else '')).encode())
        payload = b''.join(
            item['mode'].lstrip('0').encode() + b' ' +
            PurePosixPath(item['path']).name.encode() + b'\0' + bytes.fromhex(item['sha'])
            for item in ordered)
        expected = data['sha'] if directory == '' else entries[directory]['sha']
        require(object_hash('tree', payload) == expected, 'Git tree reconstruction differs: ' + directory)
    return data, entries


def records(nodes):
    answer = {}
    for node in nodes:
        require(node['id'] not in answer, 'Duplicate record identifier')
        answer[node['id']] = node
        for identifier, child in records(node.get('credit_parts', [])).items():
            require(identifier not in answer, 'Duplicate descendant identifier')
            answer[identifier] = child
    return answer


def atoms(node, weight):
    if 'credit_parts' not in node:
        return [(node, weight)]
    children = node['credit_parts']
    weights = [Fraction(child['credit_units'], node['credit_divisor']) for child in children]
    require(sum(weights) == weight, 'Absolute child weights do not preserve ' + node['id'])
    result = []
    for child, child_weight in zip(children, weights):
        result.extend(atoms(child, child_weight))
    return result


def scores(ledger):
    leaves = [entry for node in ledger['milestones'] for entry in atoms(node, Fraction(node['weight']))]
    require(sum(weight for _, weight in leaves) == 100, 'Atomic budget changed')
    totals = {route: sum(weight for node, weight in leaves
                         if node['routes'][route]['status'] == 'complete') for route in ROUTES}
    completed = sorted(route + ':' + node['id'] for node, _ in leaves for route in ROUTES
                       if node['routes'][route]['status'] == 'complete')
    return totals, leaves, completed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--revision-commit', required=True)
    parser.add_argument('--revision-tree-json', required=True, type=Path)
    parser.add_argument('--publication-base-commit', required=True)
    parser.add_argument('--publication-base-tree-json', required=True, type=Path)
    parser.add_argument('--output-commit')
    parser.add_argument('--output-tree-json', type=Path)
    parser.add_argument('--publication-base-discussion', type=Path)
    parser.add_argument('--require-coordination-snapshot', action='store_true')
    parser.add_argument('--write-report', type=Path)
    args = parser.parse_args()
    require(bool(args.output_commit) == bool(args.output_tree_json), 'Supply both output arguments')
    require(args.revision_commit not in (INPUT, args.publication_base_commit),
            'The reviewed revision needs its own actual commit')
    base_data, base = manifest(args.publication_base_tree_json, args.publication_base_commit)
    science_data, science = manifest(args.revision_tree_json, args.revision_commit)
    require([item['sha'] for item in science_data['commit_object']['parents']] ==
            [args.publication_base_commit], 'Revision is not the direct child of the observed publication base')
    source_blobs = {name: item for name, item in science.items() if item['type'] == 'blob'}
    base_blobs = {name: item for name, item in base.items() if item['type'] == 'blob'}
    for name, item in base_blobs.items():
        require(name in source_blobs and (source_blobs[name]['sha'], source_blobs[name]['mode']) ==
                (item['sha'], item['mode']), 'Science commit changed existing publication-base blob: ' + name)
    science_additions = sorted(set(source_blobs) - set(base_blobs))
    require(science_additions and all(name.startswith(RELATIVE + '/') for name in science_additions),
            'Science commit additions extend beyond the bounded packet')
    for tree in (base, science):
        require(tree['n1/milestones']['sha'] == INPUT_MILESTONE_TREE, 'Original milestone subtree changed')
        require(tree['n1/milestones/ledger.json']['sha'] == INPUT_LEDGER, 'Original ledger pin changed')
        require(tree['n1/milestones/assessment.json']['sha'] == INPUT_ASSESSMENT, 'Original assessment pin changed')

    frozen = ROOT / 'n1/milestones/history/map_1_3_0'
    require(blob(frozen / 'ledger.json') == INPUT_LEDGER, 'Frozen ledger bytes differ')
    require(blob(frozen / 'assessment.json') == INPUT_ASSESSMENT, 'Frozen assessment bytes differ')
    old = read(frozen / 'ledger.json')
    current = read(ROOT / 'n1/milestones/ledger.json')
    old_assessment = read(frozen / 'assessment.json')
    assessment = read(ROOT / 'n1/milestones/assessment.json')
    require(old['map_version'] == '1.3.0' and current['map_version'] == '1.4.0', 'Wrong map pair')
    require(len(old['evidence']) == 806 and len(old['assessment_updates']) == 38,
            'Unexpected original evidence/update counts')
    require(len(old['milestones']) == 75 and len(current['milestones']) == 75, 'Original milestone count changed')
    original = records(old['milestones'])
    applied = records(current['milestones'])
    require(len(original) == 84 and len(applied) == 89, 'Original/new record counts differ')
    require(set(applied) - set(original) == set(CHILDREN), 'Unexpected new record')
    require(set(original) <= set(applied), 'An original record was deleted')
    reconstructed = copy.deepcopy(current['milestones'])
    reconstructed_records = records(reconstructed)
    for key in ADDED_PARENT_FIELDS:
        del reconstructed_records['B08.3'][key]
    require(reconstructed == old['milestones'], 'An original full milestone record changed')
    for identifier, before in original.items():
        after = applied[identifier]
        require(before['routes'] == after['routes'], 'Original route record changed: ' + identifier)
        if identifier == 'B08.3':
            after = {key: value for key, value in after.items() if key not in ADDED_PARENT_FIELDS}
        elif 'credit_parts' in after:
            after = reconstructed_records[identifier]
        require(before == after, 'Original record changed: ' + identifier)
    require(sum(len(node['routes']) for node in old['milestones']) == 225, 'Original 225 route count differs')
    old_parts = [node for identifier, node in original.items()
                 if identifier not in {item['id'] for item in old['milestones']}]
    require(len(old_parts) == 9 and sum(len(node['routes']) for node in old_parts) == 27,
            'Prior nine parts / 27 routes differ')

    allowed_top = {'map_version', 'assessment_date', 'assessment_timezone', 'assessment_updates',
                   'evidence', 'milestones', 'review_scope', 'scoring_revision', 'scoring_revision_history'}
    require(set(old) == set(current), 'Ledger top-level keys changed')
    require(all(current[key] == value for key, value in old.items() if key not in allowed_top),
            'Unrelated ledger metadata changed')
    require(current['review_scope'].startswith(old['review_scope']), 'Old review scope not preserved')
    require(current['assessment_date'] == '2026-11-27' and
            current['assessment_timezone'] == 'America/Los_Angeles', 'Client date/timezone differs')
    require(current['evidence'][:806] == old['evidence'], 'Prior 806 evidence records changed')
    require(current['assessment_updates'][:38] == old['assessment_updates'], 'Prior 38 updates changed')
    require(len(current['assessment_updates']) == 39, 'Unexpected assessment update')
    require(current['scoring_revision_history'] == old['scoring_revision_history'] + [old['scoring_revision']],
            'Revision history was not preserved exactly')

    proposal_path = PACKET / 'refinement/proposed_B08_3_children.json'
    require(hashlib.sha256(proposal_path.read_bytes()).hexdigest() == PROPOSAL_SHA256, 'Frozen proposal changed')
    proposal = read(proposal_path)
    require(proposal['retained_parent_snapshot'] == original['B08.3'], 'Proposal parent differs from actual input')
    parent = applied['B08.3']
    require(parent['credit_divisor'] == 100, 'Absolute divisor must be 100')
    require([child['id'] for child in parent['credit_parts']] == list(CHILDREN), 'New child order differs')
    require([child['credit_units'] for child in parent['credit_parts']] == [1, 1, 5, 5, 8], 'Child budgets differ')
    for key in ('credit_conjunction', 'common_witness_rule'):
        require(parent[key] == proposal[key], 'Frozen parent method/common-family rule changed')
    evidence_spec = [
        (RELATIVE + '/refinement/scientific_scope_review.md', args.revision_commit, 'scope_review'),
        (RELATIVE + '/integration/implementation_design_review.md', args.revision_commit, 'scope_review'),
        (RELATIVE + '/refinement/B08_refinement_1_4.md', args.revision_commit, 'status_note'),
        (RELATIVE + '/refinement/criterion_preservation_and_nonoverlap_audit.md', args.revision_commit, 'scope_review'),
    ]
    for candidate in proposal['credit_parts']:
        evidence_spec.extend((path, INPUT, 'proof_note' if index == 0 else 'scope_review')
                             for index, path in enumerate(candidate['candidate_evidence']))
    require(len(evidence_spec) == 9 and len(current['evidence']) == 815, 'Only nine declared evidence additions allowed')
    pins = read(PACKET / 'integration/input_blobs.json')
    require(pins['input_commit'] == INPUT, 'Old evidence source commit differs')
    expected_evidence = []
    for path, commit, kind in evidence_spec:
        require(path in source_blobs and blob(ROOT / path) == source_blobs[path]['sha'],
                'Evidence differs from real revision tree: ' + path)
        if commit == INPUT:
            require(source_blobs[path]['sha'] == pins['blobs'][path] == base_blobs[path]['sha'],
                    'Earlier proof blob is not unchanged: ' + path)
        expected_evidence.append({'id': commit + ':' + path, 'path': path, 'commit': commit,
                                  'blob_sha': source_blobs[path]['sha'], 'availability': 'open_pull_request',
                                  'pull_request': 166, 'kind': kind,
                                  'url': f'https://github.com/{REPOSITORY}/blob/{commit}/{path}'})
    require(current['evidence'][806:] == expected_evidence, 'New evidence differs from exact declared application')
    require(len({item['id'] for item in current['evidence']}) == 815, 'Duplicate evidence identifier')
    review_id = args.revision_commit + ':' + RELATIVE + '/refinement/scientific_scope_review.md'
    for child, candidate in zip(parent['credit_parts'], proposal['credit_parts']):
        require({key: child[key] for key in PROTECTED_CHILD_FIELDS} ==
                {key: candidate[key] for key in PROTECTED_CHILD_FIELDS}, 'Reviewed child criterion changed')
        require(set(child['routes']) == set(ROUTES), 'Unexpected route in new child')
        expected_ids = [INPUT + ':' + path for path in candidate['candidate_evidence']] + [review_id]
        require([item['source'] for item in child['evidence']] == expected_ids, 'Child source references differ')
        for route in ROUTES:
            state = child['routes'][route]
            complete = route == 'wilson_majorana' and child['id'] in CHILDREN[:2]
            require(state['status'] == ('complete' if complete else 'open'), 'An unauthorized leaf was completed')
            require(state['closure_evidence'] == (child['evidence'] if complete else []),
                    'Closure source application differs')
            require(bool(state.get('hypothesis_checks')) == complete, 'Hypothesis application differs')
            require(bool(state.get('remaining_condition')) != complete, 'Remaining condition differs')
    require(parent['routes']['wilson_majorana']['status'] == 'partial', 'Original tuning parent was closed')
    require(applied['B08']['routes']['wilson_majorana']['status'] == 'open', 'Original B08 was closed')

    previous, old_atoms, old_completed = scores(old)
    totals, new_atoms, completed = scores(current)
    require(previous == dict(zip(ROUTES, (25, 26, Fraction(202, 5)))), 'Original independent totals differ')
    require(totals == dict(zip(ROUTES, (25, 26, Fraction(2021, 50)))), 'Applied independent totals differ')
    require(len(old_atoms) == 81 and len(new_atoms) == 85, 'Atomic gate count differs')
    recognized = ['wilson_majorana:B08.3.1', 'wilson_majorana:B08.3.2']
    require(set(completed) - set(old_completed) == set(recognized) and set(old_completed) <= set(completed),
            'Completed atom set changed beyond the first two Wilson leaves')
    zeros = rationals({route: 0 for route in ROUTES})
    increments = rationals({route: totals[route] - previous[route] for route in ROUTES})
    revision = current['scoring_revision']
    require(revision['review_status'] == 'accepted', 'Revision is not accepted')
    require(revision.get('accepted_revision_commit') == args.revision_commit and
            'accepted_proof_commit' not in revision, 'Wrong or dual revision/proof anchor')
    require(revision['reassessed_proof_commit'] == revision['parent_commit'] ==
            revision['previous_assessment_commit'] == INPUT, 'Scientific input was silently moved')
    require(revision['previous_ledger_blob'] == INPUT_LEDGER and
            revision['previous_assessment_blob'] == INPUT_ASSESSMENT and
            revision['previous_milestone_tree'] == INPUT_MILESTONE_TREE, 'Historical source pins differ')
    require(revision['previous_route_scores_rational'] == rationals(previous), 'Previous score metadata differs')
    require(revision['revised_accounting_baseline_rational'] == revision['no_new_proof_route_scores_rational'] ==
            rationals(totals), 'Same-input baseline metadata differs')
    require(revision['new_mathematical_score_increment_rational'] == zeros, 'Accounting was reported as new proof')
    require(revision['accounting_only_score_increment_rational'] == increments, 'Accounting increment differs')
    require(revision['baseline_completed_route_atoms'] == completed, 'No-double-credit baseline omits an atom')
    update = current['assessment_updates'][38]
    require(update['commit'] == args.revision_commit and
            sum(item['commit'] == args.revision_commit for item in current['assessment_updates']) == 1,
            'Revision anchor is missing or duplicated')
    require(update['previous_assessment'] == update['reassessed_proof_commit'] == INPUT, 'Update source differs')
    require(update['route_point_deltas_rational'] == zeros and
            update['accounting_only_point_deltas_rational'] == increments, 'Update proof/accounting separation differs')
    require(update['completed_route_atoms'] == recognized and
            update['completed_conjunctions_without_extra_credit'] == [], 'Update awards an extra atom/conjunction')
    require(assessment['map_version'] == '1.4.0' and assessment['assessment_state'] == 'reviewed', 'Assessment state differs')
    require(assessment['route_scores'] == totals and assessment['route_scores_rational'] == rationals(totals),
            'Rendered route scores differ from independent exact totals')
    require(assessment['main_only_route_scores'] == old_assessment['main_only_route_scores'], 'Main-only scores changed')
    require(assessment['milestone_count'] == 75 and assessment['atomic_gate_count'] == 85 and
            assessment['total_points'] == 100, 'Rendered assessment counts differ')
    require(assessment['scoring_revision'] == revision and assessment['assessment_updates'] == [],
            'Rendered baseline/later-proof distinction differs')
    require(assessment['status_counts'] == old_assessment['status_counts'], 'Original parent status counts changed')
    for route in ROUTES:
        actual_counts = dict(Counter(node['routes'][route]['status'] for node, _ in new_atoms))
        require(all(assessment['atomic_status_counts'][route][status] == actual_counts.get(status, 0)
                    for status in ('open', 'partial', 'complete', 'blocked')), 'Atomic status count differs')

    frozen_manifest = read(PACKET / 'integration/implementation_input_tree_entries.json')
    require(frozen_manifest['input_commit'] == INPUT and frozen_manifest['tree_truncated'] is False,
            'Historical inventory source differs')
    require(len(frozen_manifest['entries']) == 104, 'Historical snapshot is incomplete')
    expected_snapshot = set()
    for item in frozen_manifest['entries']:
        relative = PurePosixPath(item['path']).relative_to('n1/milestones').as_posix()
        expected_snapshot.add(relative)
        path = frozen / relative
        require(path.is_file() and path.stat().st_size == item['size'] and blob(path) == item['sha'],
                'Historical file bytes differ: ' + relative)
        require(base[item['path']]['sha'] == item['sha'], 'Original snapshot entry not in publication base')
    actual_snapshot = {path.relative_to(frozen).as_posix() for path in frozen.rglob('*') if path.is_file()}
    generated_bytecode = sorted(actual_snapshot - expected_snapshot)
    require(expected_snapshot <= actual_snapshot and all(
        '__pycache__' in PurePosixPath(name).parts and name.endswith('.pyc') for name in generated_bytecode),
        'Historical snapshot contains missing/extra source files')
    implementation = read(PACKET / 'integration/implementation_design_review_snapshot.json')
    require(implementation['input_commit'] == INPUT, 'Implementation review input differs')
    for item in implementation['implementation_files']:
        local = ROOT / item['path']
        require(local.stat().st_size == item['bytes'] and blob(local) == item['git_blob'] and
                hashlib.sha256(local.read_bytes()).hexdigest() == item['sha256'], 'Frozen implementation changed')
        staged = item['path'] if item['path'].startswith(RELATIVE + '/') else (
            RELATIVE + '/integration/candidate_sources/' + item['path'])
        require(source_blobs[staged]['sha'] == item['git_blob'], 'Real revision lacks reviewed implementation bytes')
    for filename, appendix in [('workflow.md', 'workflow_appendix_draft.md'), ('revisions.md', 'revisions_entry_draft.md')]:
        require((ROOT / 'n1/milestones' / filename).read_bytes() == (frozen / filename).read_bytes() + b'\n\n' +
                (PACKET / 'refinement' / appendix).read_bytes(), 'Original document not preserved before appendix')
    require((ROOT / 'n1/milestones/obstructions.md').read_bytes() == (frozen / 'obstructions.md').read_bytes(),
            'Original unscored obstruction register changed')

    output_report = None
    if args.output_tree_json:
        output_data, output = manifest(args.output_tree_json, args.output_commit)
        require(output['n1/milestones/history/map_1_3_0']['sha'] == INPUT_MILESTONE_TREE,
                'Published historical tree differs from entire original tree object')
        output_blobs = {name: item for name, item in output.items() if item['type'] == 'blob'}
        require(set(base_blobs) <= set(output_blobs), 'Publication deleted an existing blob')
        changes = sorted(name for name, item in base_blobs.items()
                         if (item['sha'], item['mode']) != (output_blobs[name]['sha'], output_blobs[name]['mode']))
        require(set(changes) <= PERMITTED_OUTPUT_CHANGES, 'Unexpected changed publication-base path: ' +
                repr(sorted(set(changes) - PERMITTED_OUTPUT_CHANGES)))
        additions = sorted(set(output_blobs) - set(base_blobs))
        require(all(name.startswith(RELATIVE + '/') or name.startswith('n1/milestones/history/map_1_3_0/') or
                    name in PERMITTED_OUTPUT_ADDITIONS for name in additions), 'Unexpected publication addition')
        for name in changes + additions:
            require((ROOT / name).is_file() and blob(ROOT / name) == output_blobs[name]['sha'],
                    'Applied local bytes differ from published output: ' + name)
        for name in science_additions:
            require(output_blobs[name]['sha'] == source_blobs[name]['sha'], 'Frozen science packet changed after review')
        if 'AGENT-DISCUSSION.md' in changes:
            require(args.publication_base_discussion is not None, 'Provide exact publication-base discussion for append check')
            require(blob(args.publication_base_discussion) == base_blobs['AGENT-DISCUSSION.md']['sha'],
                    'Discussion backup is not the concurrent publication-base version')
            require((ROOT / 'AGENT-DISCUSSION.md').read_bytes().startswith(args.publication_base_discussion.read_bytes()),
                    'Concurrent discussion bytes were not retained before append')
        output_report = {'commit': args.output_commit, 'tree': output_data['sha'], 'changed_existing_paths': changes,
                         'added_blob_count': len(additions), 'preserved_existing_blobs': len(base_blobs) - len(changes),
                         'historical_subtree_object_equal': True, 'concurrent_base_preserved': True}
    if args.require_coordination_snapshot:
        require((ROOT / 'coordination/assessment.json').read_bytes() ==
                (ROOT / 'n1/milestones/assessment.json').read_bytes(), 'Coordination assessment is not an exact copy')
        project = read(ROOT / 'coordination/project.json')
        require(project['milestone_source']['assessment_blob'] == blob(ROOT / 'n1/milestones/assessment.json'),
                'Coordination assessment blob differs')

    report = {
        'review_kind': 'independent internal AI mechanical preservation review; not scientific proof certification',
        'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/acceptance_audit',
        'criterion_acceptance_excluded': 'Reviewer authored proposal; distinct criterion review is by /root/tuning_analysis.',
        'criterion_and_prior_evidence_input': INPUT,
        'publication_base_commit': args.publication_base_commit,
        'publication_base_tree': base_data['sha'],
        'revision_commit': args.revision_commit, 'revision_tree': science_data['sha'],
        'decision': 'accepted_applied_local_candidate' if output_report is None else 'accepted_observed_output_preservation',
        'retained_original_evidence': 806, 'retained_original_updates': 38,
        'retained_original_milestones': 75, 'retained_original_milestone_routes': 225,
        'retained_prior_parts': 9, 'retained_prior_part_routes': 27,
        'added_evidence': 9, 'added_update': 1, 'new_children': list(CHILDREN),
        'completed_new_route_atoms': recognized, 'original_atomic_gates': 81, 'applied_atomic_gates': 85,
        'prior_scores_rational': rationals(previous), 'applied_scores_rational': rationals(totals),
        'accounting_only_increment_rational': increments, 'new_mathematical_increment_rational': zeros,
        'native_route_scores_and_prior_records_unchanged': True,
        'all_104_historical_blobs_and_sizes_match': True,
        'local_generated_bytecode_excluded_from_git_snapshot': generated_bytecode,
        'first_two_only_closure': True, 'original_B08_3_remains_partial': True,
        'science_commit_preserves_every_publication_base_blob': True,
        'remote_output': output_report,
        'coordination_exact_snapshot_checked': args.require_coordination_snapshot,
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'candidate_ledger_git_blob': blob(ROOT / 'n1/milestones/ledger.json'),
        'candidate_assessment_git_blob': blob(ROOT / 'n1/milestones/assessment.json'),
    }
    if args.write_report:
        args.write_report.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
