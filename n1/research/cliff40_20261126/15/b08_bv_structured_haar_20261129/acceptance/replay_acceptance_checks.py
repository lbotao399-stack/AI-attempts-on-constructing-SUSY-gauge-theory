#!/usr/bin/env python3
"""Acceptance replay of the four frozen method modules; no physical claim.

Default mode compares the stored audit record and does not mutate it.
This is a replay of seventeen declared groups, not seventeen new groups.
"""
from concurrent.futures import ThreadPoolExecutor
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
SPECIFICATIONS = [
    ('tensor/verify_structured_haar.py', 'groups', 5, 'assertions', 19438),
    ('character/verify_structured_character.py', 'group_count', 4, 'internal_assertions', 670),
    ('orientation/verify_pointwise_reality_and_history_pairing.py', 'primary_scientific_groups', 4, 'assertions', 218),
    ('staple/verify_exact_staple.py', 'group_count', 4, 'internal_assertions', 8893),
]


def replay(specification):
    script, group_key, groups, assertion_key, assertions = specification
    process = subprocess.run([sys.executable, '-I', '-B', str(PACKET / script)],
                             cwd=PACKET, text=True, capture_output=True)
    assert process.returncode == 0, (script, process.stdout[-2000:], process.stderr[-2000:])
    result = json.loads(process.stdout)
    assert result[group_key] == groups, script
    assert result[assertion_key] == assertions, script
    return {'script': script, 'script_sha256': sha256((PACKET/script).read_bytes()).hexdigest(),
            'returncode': process.returncode, 'groups_replayed': groups,
            'internal_assertions_replayed': assertions,
            'stdout_sha256': sha256(process.stdout.encode()).hexdigest()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    with ThreadPoolExecutor(max_workers=2) as pool:
        rows = list(pool.map(replay, SPECIFICATIONS))
    result = {'reviewer': 'ChatGPT, GPT-6 Astra Pro, /root/acceptance_39',
              'input_commit': '0325a3c896573496f97788d120467392999c42d0',
              'input_tree': '7316761eaf74b0723634029ecf7c207e1050cf95',
              'primary_groups_replayed': sum(row['groups_replayed'] for row in rows),
              'internal_assertions_replayed': sum(row['internal_assertions_replayed'] for row in rows),
              'results': rows, 'original_physical_centers_evaluated': 0,
              'actual_tuned_family_obtained': False,
              'new_completion_credit': '0', 'reviewed_score': '1011/25',
              'audit_verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest()}
    path = HERE/'acceptance_replay_receipt.json'
    if args.write:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    else:
        assert json.loads(path.read_text()) == result
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
