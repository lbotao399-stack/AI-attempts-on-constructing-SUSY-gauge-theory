#!/usr/bin/env python3
"""Copy the verified canonical assessment and preserve prior coordination history."""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[6]
PACKET = Path(__file__).resolve().parents[1]
INPUT_PROJECT_BLOB = '2e24aafcf4c248ba6a818bdfdd466c46db2dafbb'


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input-project', required=True, type=Path)
    parser.add_argument('--accounting-tree-json', required=True, type=Path)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    original_bytes = args.input_project.read_bytes()
    assert blob(original_bytes) == INPUT_PROJECT_BLOB
    original = json.loads(original_bytes)
    project = copy.deepcopy(original)
    observation = json.loads((PACKET / 'integration/publication_observation.json').read_text())
    tree = json.loads(args.accounting_tree_json.read_text())
    assert tree['commit'] == observation['accounting_commit']
    assert tree['commit_object']['sha'] == tree['commit']
    assert tree['commit_object']['tree']['sha'] == tree['sha'] == observation['accounting_tree']
    assert tree['truncated'] is False
    entries = {entry['path']: entry for entry in tree['tree']}
    assessment = (ROOT / 'n1/milestones/assessment.json').read_bytes()
    assert blob(assessment) == observation['assessment_blob'] == entries['n1/milestones/assessment.json']['sha']
    data = json.loads(assessment)
    assert data['headline_score_rational'] == {'numerator': 2021, 'denominator': 50}
    assert data['scoring_revision']['accepted_revision_commit'] == observation['science_commit']
    old_record = next(item for item in project['pull_requests'] if item['number'] == 166)
    previous_record = copy.deepcopy(old_record)
    role = (
        'Map 1.4.0 recognizes two previously proved original-model obligations for 1/100 each: '
        'complete common-zero/pole geometry and complete real electric/magnetic response strictness. '
        'The full original B08.3 criterion and one-fifth budget are retained. Accounting increment '
        '1/50; new mathematical score increment 0. Reviewed Wilson 2021/50=40.42, native 25/26. '
        'The new complete kinetic, Casimir-moment and physical coupling-response bounds have '
        '20 primary exact scientific groups with distinct internal AI reviews and no extra credit. '
        'Actual common-family signs, admissibility and tuning remain open; 40.60 is unproved. '
        'Original B08.3 stays partial, B08.4-B08.5 remain incomplete, and general theta is unassessed. '
        'This row pins the actual accounting commit before coordination publication. '
        'The full previous row and refresh history are retained below.')
    old_record.update(title='B08: hundredth-unit refinement and complete coupling bounds; Wilson 40.42',
                      head_sha=observation['accounting_commit'], role=role)
    project['snapshot_date'] = observation['date']
    project['observed_main'] = observation['observed_main']
    project['milestone_source'].update(commit=observation['accounting_commit'],
                                       assessment_blob=observation['assessment_blob'],
                                       proof_commit=observation['science_commit'])
    project['assessment_refresh'] = {
        'client_date': observation['date'], 'timezone': observation['timezone'],
        'input_commit': '1f014a7797c1b7c8b9208652b4343c710bf8ae8f',
        'publication_base_commit': observation['publication_base_commit'],
        'old_coordination_snapshot_date': original['snapshot_date'],
        'previous_observed_main': original['observed_main'],
        'observed_main_at_publication': observation['observed_main'],
        'pr_reported_base_sha': observation['pr_reported_base_sha'],
        'main_observation_sources': [observation['observed_main_source']],
        'historical_pr_index_preserved': True, 'tasks_unchanged': True,
        'previous_refresh': copy.deepcopy(original['assessment_refresh']),
        'previous_current_pr_record': previous_record,
        'previous_milestone_source': copy.deepcopy(original['milestone_source']),
        'previous_assessment_blob': original['milestone_source']['assessment_blob'],
        'current_assessment_blob': observation['assessment_blob'],
        'accounting_increment_rational': {'numerator': 1, 'denominator': 50},
        'new_mathematical_increment_rational': {'numerator': 0, 'denominator': 1},
        'historical_assessment_scope': 'Original theta-zero routes. The complete map 1.3 tree retains the earlier 40.40 assessment.',
        'expanded_theta_family_assessment': 'Unassessed; no transferred or additional credit.',
        'scope': role}
    assert project['routes'] == original['routes']
    assert project['completion_target'] == original['completion_target']
    assert [item for item in project['pull_requests'] if item['number'] != 166] == [
        item for item in original['pull_requests'] if item['number'] != 166]
    new_bytes = (json.dumps(project, ensure_ascii=False, indent=2) + '\n').encode()
    assert blob((ROOT / 'coordination/project.json').read_bytes()) in (INPUT_PROJECT_BLOB, blob(new_bytes))
    receipt = {'accounting_commit': observation['accounting_commit'],
               'science_commit': observation['science_commit'],
               'assessment_blob': observation['assessment_blob'],
               'project_blob': blob(new_bytes),
               'old_project_blob': INPUT_PROJECT_BLOB,
               'prior_index_and_refresh_preserved': True,
               'assessment_is_exact_canonical_copy': True,
               'applied': args.apply}
    if args.apply:
        (ROOT / 'coordination/project.json').write_bytes(new_bytes)
        (ROOT / 'coordination/assessment.json').write_bytes(assessment)
        (PACKET / 'integration/coordination_application_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
