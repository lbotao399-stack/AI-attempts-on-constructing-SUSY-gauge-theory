#!/usr/bin/env python3
"""Read-only bookkeeping audit of the pinned input and candidate publication.

This is not a scientific verifier and awards no credit.  A partial local
mirror cannot certify every unmaterialized input blob.  Supply the complete
remote candidate tree to close that separate preservation check.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from fractions import Fraction
from pathlib import Path

INPUT_COMMIT = '015c166ec2a7d4a21ef26e006ceed4727db381cb'
INPUT_TREE = '565cc585c266bc62f23b5adbe92d8d154b983987'
INPUT_PARENT = '73783367a9ef768e42a7aa40dd4be27610306fcb'
PACKET = 'n1/research/cliff40_20261126/15/b08_relative_transport_20261128'
DISCUSSION = 'AGENT-DISCUSSION.md'
CRITICAL = (
    'n1/milestones/ledger.json',
    'n1/milestones/assessment.json',
    'coordination/assessment.json',
    'n1/milestones/B08_refinement_1_4.md',
    'n1/milestones/manage.py',
)


def blob(data: bytes) -> str:
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_tree(path: Path):
    value = json.loads(path.read_text())
    assert value.get('truncated') is False, 'A complete recursive tree is required'
    entries = value['tree']
    assert isinstance(entries, list)
    indexed = {}
    children = collections.defaultdict(list)
    declared = {'': value['sha']}
    for entry in entries:
        name = entry['path']
        assert name not in indexed, ('duplicate tree path', name)
        assert not name.startswith('/') and '..' not in name.split('/'), name
        indexed[name] = entry
        parent, _, basename = name.rpartition('/')
        children[parent].append((basename, entry))
        if entry['type'] == 'tree':
            declared[name] = entry['sha']
    assert set(children).issubset(declared), 'Every listed path must belong to a declared tree'
    for name, expected in declared.items():
        ordered = sorted(children[name], key=lambda item:
                         item[0].encode()+
                         (b'/' if item[1]['type']=='tree' else b''))
        body = b''.join(entry['mode'].lstrip('0').encode()+b' '
                        +basename.encode()+b'\0'+bytes.fromhex(entry['sha'])
                        for basename, entry in ordered)
        actual = hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
        assert actual == expected, ('Git tree reconstruction', name, expected, actual)
    return value, indexed, {
        'root_tree': value['sha'],
        'git_trees_reconstructed': len(declared),
        'blob_count': sum(e['type']=='blob' for e in entries),
        'binding_sha256': digest(path),
        'complete_recursive_tree': True,
    }


def discussion_prefix(path: Path, expected: dict):
    data = path.read_bytes()
    prefix = data[:expected['size']]
    assert len(data) >= expected['size'] and blob(prefix) == expected['sha'], \
        'Existing discussion bytes must be an exact prefix'
    return {'input_blob': expected['sha'], 'current_blob': blob(data),
            'input_bytes': expected['size'], 'current_bytes': len(data),
            'appended_bytes': len(data)-expected['size'], 'prefix_unchanged': True}


def local_audit(repo: Path, expected: dict):
    present, absent, changes = [], [], []
    for name, entry in expected.items():
        if entry['type'] != 'blob':
            continue
        path = repo/name
        if not path.exists():
            absent.append(name)
            continue
        actual = blob(path.read_bytes())
        present.append(name)
        if actual != entry['sha'] and name != DISCUSSION:
            changes.append({'path': name, 'input_blob': entry['sha'], 'current_blob': actual})
    assert not changes, ('Unexpected existing local blob changes', changes)
    critical = []
    for name in CRITICAL:
        assert name in present, ('Missing mandatory canonical local file', name)
        data = (repo/name).read_bytes()
        assert blob(data) == expected[name]['sha'], ('canonical preservation', name)
        critical.append({'path': name, 'git_blob': blob(data), 'sha256': hashlib.sha256(data).hexdigest()})
    first = (repo/'n1/milestones/assessment.json').read_bytes()
    second = (repo/'coordination/assessment.json').read_bytes()
    assert first == second, 'The two assessments must remain byte-identical'
    assessment = json.loads(first)
    assert assessment['map_version'] == '1.4.0'
    scores = assessment['route_scores_rational']
    expected_scores = {'wilson_majorana': Fraction(2021, 50),
                       'native_original': Fraction(25), 'native_corners': Fraction(26)}
    for route, value in expected_scores.items():
        assert Fraction(scores[route]['numerator'], scores[route]['denominator']) == value
    return {'materialized_input_blobs_checked': len(present),
            'unmaterialized_input_blobs': len(absent),
            'unexpected_changed_input_blobs': changes,
            'unmaterialized_preservation_requires_remote_tree': bool(absent),
            'discussion': discussion_prefix(repo/DISCUSSION, expected[DISCUSSION]),
            'canonical_files': critical, 'map_version': assessment['map_version'],
            'route_scores_rational': scores,
            'assessment_copies_byte_identical': True}


def packet_manifest(repo: Path, expected: dict):
    packet = repo/PACKET
    path = packet/'verification_manifest.json'
    value = json.loads(path.read_text())
    assert value['input_commit'] == INPUT_COMMIT and value['input_tree'] == INPUT_TREE
    assert value['new_completion_credit'] == '0'
    assert Fraction(value['score_before_and_after']) == Fraction(2021, 50)
    assert value['author_scientific_groups'] == [8, 5]
    assert value['independently_written_scientific_groups'] == 4
    assert value['total_distinct_scientific_groups'] == 17
    assert value['author_internal_assertions'] == [613, 147]
    assert value['canonical_consistency_tests'] == [18, 7]
    assert value['physical_N36_integral_executed'] is False
    assert len(value['files']) == 21
    for record in value['files']:
        relative = Path(record['path'])
        assert not relative.is_absolute() and '..' not in relative.parts
        data = (packet/relative).read_bytes()
        assert len(data) == record['bytes'], ('manifest byte length', str(relative))
        assert blob(data) == record['git_blob_sha'], ('manifest Git blob', str(relative))
        assert hashlib.sha256(data).hexdigest() == record['sha256'], \
            ('manifest SHA-256', str(relative))
    for name, expected_blob in value['canonical_preservation'].items():
        assert expected_blob == expected[name]['sha'] == blob((repo/name).read_bytes())
    discussion = discussion_prefix(repo/DISCUSSION, expected[DISCUSSION])
    declared = value['discussion_append']
    assert declared['input_bytes'] == discussion['input_bytes']
    assert declared['input_blob'] == discussion['input_blob']
    assert declared['output_bytes'] == discussion['current_bytes']
    assert declared['output_blob'] == discussion['current_blob']
    assert declared['exact_input_prefix_preserved'] is True
    source_copies = []
    for subdirectory in ['plaquette_control', 'relative_current']:
        registry = json.loads((packet/subdirectory/'source_registry.json').read_text())
        assert registry['commit'] == INPUT_COMMIT and registry['tree'] == INPUT_TREE
        for source in registry['sources']:
            data = (packet/subdirectory/'sources'/source['local_name']).read_bytes()
            assert len(data) == source['size']
            assert blob(data) == source['git_blob_sha'] == expected[source['path']]['sha']
            source_copies.append({'packet_file':subdirectory+'/sources/'+source['local_name'],
                                  'input_path':source['path'],'git_blob':blob(data)})
    validation = json.loads((packet/'validation_receipt.json').read_text())
    assert validation['input_commit'] == INPUT_COMMIT and validation['input_tree'] == INPUT_TREE
    assert validation['consistency_test_count'] == 25
    assert validation['scientific_proof_certification'] is False
    assert len(validation['commands']) == 4
    for command in validation['commands']:
        assert command['status'] == 'fulfilled' and command['value']['exit_code'] == 0
    statuses = {}
    ledger = json.loads((repo/'n1/milestones/ledger.json').read_text())
    def collect(node):
        if isinstance(node, dict):
            identifier = node.get('id', '')
            if isinstance(identifier, str) and identifier.startswith('B08.3'):
                statuses[identifier] = node['routes']['wilson_majorana']['status']
            for child in node.values():
                collect(child)
        elif isinstance(node, list):
            for child in node:
                collect(child)
    collect(next(x for x in ledger['milestones'] if x['id']=='B08'))
    assert statuses['B08.3.1'] == statuses['B08.3.2'] == 'complete'
    assert all(statuses['B08.3.'+str(j)] == 'open' for j in [3, 4, 5])
    return {'manifest_sha256':digest(path),'core_file_hashes_checked':len(value['files']),
            'source_copies_checked':len(source_copies),
            'unique_source_blobs':len({s['git_blob'] for s in source_copies}),
            'source_copies':source_copies, 'canonical_validation_receipt_checked':True,
            'bookkeeping_tests_recorded_not_new_scientific_groups':25,
            'B08_3_statuses':statuses,'no_new_completion':True,
            'hosted_validation_claimed':False}


def remote_preservation(candidate_path: Path, repo: Path, expected: dict):
    value, candidate, validation = read_tree(candidate_path)
    preserved, changed, missing = [], [], []
    for name, entry in expected.items():
        if entry['type'] != 'blob':
            continue
        new = candidate.get(name)
        if new is None:
            missing.append(name)
        elif any(new[key] != entry[key] for key in ('mode', 'type', 'sha')):
            changed.append(name)
        else:
            preserved.append(name)
    assert not missing, ('Deleted input blobs', missing)
    assert set(changed).issubset({DISCUSSION}), ('Changed input blobs', changed)
    added = [name for name, entry in candidate.items()
             if entry['type']=='blob' and name not in expected]
    assert all(name.startswith(PACKET+'/') for name in added), ('Out-of-packet additions', added)
    discussion = discussion_prefix(repo/DISCUSSION, expected[DISCUSSION])
    assert discussion['current_blob'] == candidate[DISCUSSION]['sha'], \
        'Local discussion bytes must match the candidate remote blob'
    for name in CRITICAL:
        assert candidate[name]['sha'] == expected[name]['sha']
    new_local_mismatches = []
    for name in added:
        path = repo/name
        if not path.is_file() or blob(path.read_bytes()) != candidate[name]['sha']:
            new_local_mismatches.append(name)
    assert not new_local_mismatches, ('Remote additions differ from reviewed local bytes', new_local_mismatches)
    if 'commit_object' in value:
        assert [p['sha'] for p in value['commit_object']['parents']] == [INPUT_COMMIT], \
            'Candidate must retain the declared single scientific parent'
        assert value['commit_object']['tree']['sha'] == value['sha']
    return {**validation, 'unchanged_input_blobs': len(preserved),
            'allowed_changed_input_blobs': changed, 'deleted_input_blobs': missing,
            'added_packet_blobs': len(added), 'all_new_remote_blobs_match_local': True,
            'discussion': discussion, 'all_2645_input_blob_paths_retained': True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--input-binding', type=Path, required=True)
    parser.add_argument('--repo-root', type=Path, required=True)
    parser.add_argument('--candidate-tree', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    input_value, input_entries, input_result = read_tree(args.input_binding)
    assert input_value['commit'] == INPUT_COMMIT
    assert input_value['sha'] == INPUT_TREE
    assert input_value['commit_object']['tree']['sha'] == INPUT_TREE
    assert [x['sha'] for x in input_value['commit_object']['parents']] == [INPUT_PARENT]
    assert input_result['blob_count'] == 2645
    result = {'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/relative_tuning_45',
              'scope': 'bookkeeping and byte preservation; no scientific credit',
              'input_commit': INPUT_COMMIT, 'input': input_result,
              'local': local_audit(args.repo_root, input_entries),
              'packet_manifest': packet_manifest(args.repo_root, input_entries),
              'remote_preservation': None, 'score_award': '0'}
    if args.candidate_tree:
        result['remote_preservation'] = remote_preservation(
            args.candidate_tree, args.repo_root, input_entries)
        result['status'] = 'passed_complete_remote_preservation'
    else:
        result['status'] = 'passed_materialized_inputs_remote_tree_pending'
    text = json.dumps(result, indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(text)
    print(json.dumps({'status': result['status'],
                      'input_blobs': input_result['blob_count'],
                      'input_git_trees_reconstructed': input_result['git_trees_reconstructed'],
                      'materialized_blobs_checked': result['local']['materialized_input_blobs_checked'],
                      'unmaterialized_input_blobs': result['local']['unmaterialized_input_blobs'],
                      'remote_preservation': result['remote_preservation'] is not None}, indent=2))


if __name__ == '__main__':
    main()
