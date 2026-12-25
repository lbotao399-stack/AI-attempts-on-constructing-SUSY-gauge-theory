"""Verify a Git commit, its path of trees and an exact file, even in a shallow checkout.

Verification consumes only archived Git object payloads and the named local bytes.
The command-line exporter reads those payloads directly from the local repository.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
REVIEW_PATH = 'n1/milestones/physical_implementation_review_1_8.md'
REVIEW_PIN = 'n1/milestones/physical_implementation_pin_1_8.json'
EDGE_REVIEW_PATH = 'n1/milestones/overlap_edge_implementation_review_1_8.md'
EDGE_REVIEW_PIN = 'n1/milestones/overlap_edge_implementation_pin_1_8.json'
PRODUCT_REVIEW_PATH = 'n1/milestones/local_products_implementation_review_1_9.md'
PRODUCT_REVIEW_PIN = 'n1/milestones/local_products_implementation_pin_1_9.json'
WARD_REVIEW_PATH = 'n1/milestones/ordered_ward_implementation_review_1_10.md'
WARD_REVIEW_PIN = 'n1/milestones/ordered_ward_implementation_pin_1_10.json'


SPECTRAL_REVIEW_PATH = 'n1/milestones/spectral_sources_implementation_review_1_11.md'
SPECTRAL_REVIEW_PIN = 'n1/milestones/spectral_sources_implementation_pin_1_11.json'


def object_id(kind, raw):
    return hashlib.sha1(kind + b' ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def tree_entry(raw, name):
    """Git tree records have a mode, space, basename, NUL and 20 raw object bytes."""
    found = []
    offset = 0
    wanted = name.encode()
    while offset < len(raw):
        end = raw.find(b'\0', offset)
        if end < 0 or end + 21 > len(raw):
            raise ValueError('invalid Git tree')
        mode, space, entry = raw[offset:end].partition(b' ')
        if not (space and entry):
            raise ValueError('invalid Git tree')
        if entry == wanted:
            found.append((mode, raw[end + 1:end + 21].hex()))
        offset = end + 21
    if len(found) != 1:
        raise ValueError('missing or duplicate Git path entry: ' + name)
    return found[0]


def verify(pin, commit, path, blob, content):
    """Require an unbroken commit -> root -> directories -> regular-file blob chain."""
    raw = base64.b64decode(pin['commit'], validate=True)
    header = raw.split(b'\n\n', 1)[0].splitlines()
    if (not re.fullmatch(r'[0-9a-f]{40}', commit) or object_id(b'commit', raw) != commit
            or not header or not re.fullmatch(rb'tree [0-9a-f]{40}', header[0])):
        raise ValueError('published commit does not match the archived Git object')
    current = header[0][5:].decode('ascii')
    names = path.split('/')
    if len(pin['trees']) != len(names) or any(name in ('', '.', '..') for name in names):
        raise ValueError('incorrect published path')
    for number, (encoded, name) in enumerate(zip(pin['trees'], names)):
        tree = base64.b64decode(encoded, validate=True)
        if object_id(b'tree', tree) != current:
            raise ValueError('published tree mismatch at ' + name)
        mode, current = tree_entry(tree, name)
        if mode != (b'100644' if number + 1 == len(names) else b'40000'):
            raise ValueError('wrong type in published path')
    if current != blob or current != object_id(b'blob', content):
        raise ValueError('published file mismatch at ' + path)
    return header


MEANS_REVIEW_PATH = 'n1/milestones/overlap_means_implementation_review_1_11.md'
MEANS_REVIEW_PIN = 'n1/milestones/overlap_means_implementation_pin_1_11.json'


STEP_REVIEW_PATH = 'n1/milestones/overlap_step_implementation_review_1_11.md'
STEP_REVIEW_PIN = 'n1/milestones/overlap_step_implementation_pin_1_11.json'


TRAJECTORY_REVIEW_PATH = 'n1/milestones/overlap_trajectory_implementation_review_1_11.md'
TRAJECTORY_REVIEW_PIN = 'n1/milestones/overlap_trajectory_implementation_pin_1_11.json'


INDUCTION_REVIEW_PATH = 'n1/milestones/overlap_induction_implementation_review_1_11.md'
INDUCTION_REVIEW_PIN = 'n1/milestones/overlap_induction_implementation_pin_1_11.json'


WITNESS_REVIEW_PATH = 'n1/milestones/overlap_witness_implementation_review_1_11.md'
WITNESS_REVIEW_PIN = 'n1/milestones/overlap_witness_implementation_pin_1_11.json'


MASS_REVIEW_PATH = 'n1/milestones/overlap_mass_implementation_review_1_11.md'
MASS_REVIEW_PIN = 'n1/milestones/overlap_mass_implementation_pin_1_11.json'


MIXED_REVIEW_PATH = 'n1/milestones/overlap_mixed_implementation_review_1_11.md'
MIXED_REVIEW_PIN = 'n1/milestones/overlap_mixed_implementation_pin_1_11.json'


def verify_means_inputs(plan):
    verify_supplement(plan, 'initial', 'spectral_sources', 'overlap_means')


def verify_step_inputs(plan):
    verify_supplement(plan, 'means', 'overlap_means', 'overlap_step')


def verify_trajectory_inputs(plan):
    verify_supplement(plan, 'step', 'overlap_step', 'overlap_trajectory')


def verify_induction_inputs(plan):
    verify_supplement(plan, 'trajectory', 'overlap_trajectory', 'overlap_induction')


def verify_witness_inputs(plan):
    verify_supplement(plan, 'induction', 'overlap_induction', 'overlap_witness')


def verify_mass_inputs(plan):
    verify_supplement(plan, 'witness', 'overlap_witness', 'overlap_mass')


def verify_mixed_inputs(plan):
    verify_supplement(plan, 'mass', 'overlap_mass', 'overlap_mixed')


def verify_supplement(plan, archive, previous, name):
    """Verify the prior publication and each sibling file of the new proof in one archived tree."""
    folder = ROOT / 'n1/milestones'
    initial = folder / ('history/map_1_11_0_' + archive)
    project = (initial / 'project.json').read_bytes()
    if object_id(b'blob', project) != plan['previous_project_blob']:
        raise ValueError('incorrect prior project for ' + name)
    source = json.loads(project)['milestone_source']
    if source['assessment_blob'] != plan['previous_assessment_blob']:
        raise ValueError('incorrect prior assessment pin for ' + name)
    verify(json.loads((ROOT / f'coordination/{previous}_assessment_pin_1_11.json').read_bytes()),
           source['commit'], source['assessment_path'], source['assessment_blob'],
           (initial / 'assessment.json').read_bytes())
    pin = json.loads((folder / f'{name}_sources_pin_1_11.json').read_bytes())
    packet = plan['packets'][name]
    if packet['commit'] != plan['main']:
        raise ValueError('incorrect proof commit for ' + name)
    for item in packet['sources'].values():
        header = verify(pin, plan['main'], item['path'], item['blob_sha'], (ROOT / item['path']).read_bytes())
        if header[0] != b'tree ' + plan['tree'].encode():
            raise ValueError('unexpected proof tree for ' + name)


def verify_review(record, *, edge=False, products=False, ward=False, spectral=False, means=False, step=False,
                  trajectory=False, induction=False, witness=False, mass=False, mixed=False):
    if sum((edge, products, ward, spectral, means, step, trajectory, induction, witness, mass, mixed)) > 1:
        raise ValueError('select one implementation receipt')
    path, pin = (EDGE_REVIEW_PATH, EDGE_REVIEW_PIN) if edge else (REVIEW_PATH, REVIEW_PIN)
    if products:
        path, pin = PRODUCT_REVIEW_PATH, PRODUCT_REVIEW_PIN
    if ward:
        path, pin = WARD_REVIEW_PATH, WARD_REVIEW_PIN
    if spectral:
        path, pin = SPECTRAL_REVIEW_PATH, SPECTRAL_REVIEW_PIN
        if record['reviewer'] != '/root/map111_implementation':
            raise ValueError('unexpected spectral review identity')
    if means:
        path, pin = MEANS_REVIEW_PATH, MEANS_REVIEW_PIN
        if record['reviewer'] != '/root/folded_review':
            raise ValueError('unexpected overlap means implementation reviewer')
    if step:
        path, pin = STEP_REVIEW_PATH, STEP_REVIEW_PIN
        if record['reviewer'] != '/root/heat_audit':
            raise ValueError('unexpected overlap step implementation reviewer')
    if trajectory:
        path, pin = TRAJECTORY_REVIEW_PATH, TRAJECTORY_REVIEW_PIN
        if record['reviewer'] != '/root/heat_audit':
            raise ValueError('unexpected overlap trajectory implementation reviewer')
    if induction:
        path, pin = INDUCTION_REVIEW_PATH, INDUCTION_REVIEW_PIN
        if record['reviewer'] != '/root/heat_audit':
            raise ValueError('unexpected overlap induction implementation reviewer')
    if witness:
        path, pin = WITNESS_REVIEW_PATH, WITNESS_REVIEW_PIN
        if record['reviewer'] != '/root/heat_audit':
            raise ValueError('unexpected overlap witness implementation reviewer')
    if mass:
        path, pin = MASS_REVIEW_PATH, MASS_REVIEW_PIN
        if record['reviewer'] != '/root/heat_audit':
            raise ValueError('unexpected overlap mass implementation reviewer')
    if mixed:
        path, pin = MIXED_REVIEW_PATH, MIXED_REVIEW_PIN
        if record['reviewer'] != '/root/heat_audit':
            raise ValueError('unexpected overlap joint coefficient implementation reviewer')
    if (record['path'] != path or not re.fullmatch(r'/root/[a-z0-9_]+', record['reviewer'])
            or not re.fullmatch(r'[0-9a-f]{40}', record['candidate'])):
        raise ValueError('invalid implementation receipt')
    raw = (ROOT / path).read_bytes()
    header = verify(json.loads((ROOT / pin).read_bytes()), record['commit'], path,
                    record['blob_sha'], raw)
    if ([line for line in header if line.startswith(b'parent ')] != [b'parent ' + record['candidate'].encode()]
            or record['candidate'].encode() not in raw or record['reviewer'].encode() not in raw):
        raise ValueError('reviewer or candidate disagrees with the published receipt')


def export(commit, path):
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise ValueError('full commit required')

    def payload(kind, ref):
        raw = subprocess.check_output(['git', '-C', str(ROOT), 'cat-file', kind, ref])
        return base64.b64encode(raw).decode('ascii')

    parts = path.split('/')
    trees = [payload('tree', commit + ':' + '/'.join(parts[:i])) for i in range(len(parts))]
    pin = {'commit': payload('commit', commit), 'trees': trees}
    data = (ROOT / path).read_bytes()
    verify(pin, commit, path, object_id(b'blob', data), data)
    return pin


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('commit')
    parser.add_argument('path')
    args = parser.parse_args()
    print(json.dumps(export(args.commit, args.path), indent=2))
