"""Verify a Git commit, its path of trees and an exact file, even in a shallow checkout.

Verification consumes only archived Git object payloads and the named local bytes.
The command-line exporter reads those payloads directly from the local repository.
"""
from __future__ import annotations

import argparse
import ast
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


def tree_entries(raw):
    """All records of one Git tree, as a dictionary from the name to the mode and the object."""
    found, offset = {}, 0
    while offset < len(raw):
        end = raw.find(b'\0', offset)
        if end < 0 or end + 21 > len(raw):
            raise ValueError('invalid Git tree')
        mode, space, entry = raw[offset:end].partition(b' ')
        name = entry.decode('utf-8')
        if not (space and entry) or name in found:
            raise ValueError('invalid Git tree')
        found[name] = mode, raw[end + 1:end + 21].hex()
        offset = end + 21
    return found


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


SPIN_REVIEW_PATH = 'n1/milestones/overlap_spin_implementation_review_1_12.md'
SPIN_REVIEW_PIN = 'n1/milestones/overlap_spin_implementation_pin_1_12.json'
SPIN_SOURCES_PIN = 'n1/milestones/overlap_spin_sources_pin_1_12.json'
# The identity of the reviewer of the implementation. It is set together with the receipt.
SPIN_REVIEWER = 'OpenAI Codex GPT-6 /root/folded_review'
# Files that the receipt must name with their blobs. The programs must stay as reviewed.
SPIN_PROGRAMS = ('n1/milestones/manage.py', 'n1/milestones/published_pin.py', 'n1/milestones/test_overlap_spin.py',
                 'coordination/manage.py')
SPIN_REVIEWED = ('n1/milestones/overlap_spin_1_12.json', SPIN_SOURCES_PIN, 'n1/milestones/ledger.json',
                 'n1/milestones/assessment.json', *SPIN_PROGRAMS)
SPIN_FOLDERS = ('', 'n1', 'n1/milestones', 'coordination')


# Map 1.13.0 changes the grades of six partial records. Its sources and its receipt are
# verified by the functions written for map 1.12.0, with the files of this stage.
GRADES_REVIEW_PATH = 'n1/milestones/overlap_grades_implementation_review_1_13.md'
GRADES_REVIEW_PIN = 'n1/milestones/overlap_grades_implementation_pin_1_13.json'
GRADES_SOURCES_PIN = 'n1/milestones/overlap_grades_sources_pin_1_13.json'
# The identity of the reviewer of the implementation. It is set together with the receipt.
GRADES_REVIEWER = None
GRADES_PROGRAMS = ('n1/milestones/manage.py', 'n1/milestones/published_pin.py', 'n1/milestones/test_overlap_grades.py',
                   'coordination/manage.py')
GRADES_REVIEWED = ('n1/milestones/overlap_grades_1_13.json', GRADES_SOURCES_PIN, 'n1/milestones/ledger.json',
                   'n1/milestones/assessment.json', *GRADES_PROGRAMS)


def stage_files(stage):
    """The files, the reviewer and the name of the receipt constants of one published stage."""
    if stage == 'spin':
        return {'plan': 'n1/milestones/overlap_spin_1_12.json', 'before': 'map_1_11_0_mixed', 'prefix': 'SPIN',
                'sources': SPIN_SOURCES_PIN, 'review': SPIN_REVIEW_PATH, 'pin': SPIN_REVIEW_PIN,
                'reviewer': SPIN_REVIEWER, 'programs': SPIN_PROGRAMS, 'reviewed': SPIN_REVIEWED}
    if stage == 'grades':
        return {'plan': 'n1/milestones/overlap_grades_1_13.json', 'before': 'map_1_12_0', 'prefix': 'GRADES',
                'sources': GRADES_SOURCES_PIN, 'review': GRADES_REVIEW_PATH, 'pin': GRADES_REVIEW_PIN,
                'reviewer': GRADES_REVIEWER, 'programs': GRADES_PROGRAMS, 'reviewed': GRADES_REVIEWED}
    raise ValueError('unknown stage ' + stage)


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


def spin_paths(plan, stage='spin'):
    paths = {item['path']: item['blob_sha'] for packet in plan['packets'].values()
             for item in packet['sources'].values()}
    raw = (ROOT / 'n1/milestones/history' / stage_files(stage)['before'] / 'ledger.json').read_bytes()
    if object_id(b'blob', raw) != plan['previous_ledger_blob']:
        raise ValueError(f'wrong predecessor of the retained {stage} sources')
    old = {s['id']: s for s in json.loads(raw)['evidence']}
    for identity in plan['retained_references'].values():
        item = old[identity]
        if paths.setdefault(item['path'], item['blob_sha']) != item['blob_sha']:
            raise ValueError(f'inconsistent versions of one {stage} source')
    return paths


def verify_spin_sources(plan, main, pin=None, stage='spin'):
    """Check that one main commit holds every source of the stage and descends from every packet.

    The archive has the payload of the main commit, the trees of the directories used, and
    the commits on the way from it to each packet commit. No access to the network or to
    the history of the repository is needed.
    """
    if pin is None:
        pin = json.loads((ROOT / stage_files(stage)['sources']).read_bytes())
    if not re.fullmatch(r'[0-9a-f]{40}', main['commit']) or not re.fullmatch(r'[0-9a-f]{40}', main['tree']):
        raise ValueError('full main commit and tree required')
    for path, blob in spin_paths(plan, stage).items():
        names = path.split('/')
        chain = {'commit': pin['commit'],
                 'trees': [pin['trees']['/'.join(names[:i])] for i in range(len(names))]}
        header = verify(chain, main['commit'], path, blob, (ROOT / path).read_bytes())
        if header[0] != b'tree ' + main['tree'].encode():
            raise ValueError('unexpected tree of the main commit')
    commits = {}
    for encoded in [pin['commit'], *pin['ancestry']]:
        raw = base64.b64decode(encoded, validate=True)
        commits[object_id(b'commit', raw)] = [
            line[7:].decode('ascii') for line in raw.split(b'\n\n', 1)[0].splitlines() if line.startswith(b'parent ')]
    reached, todo = set(), [main['commit']]
    while todo:
        commit = todo.pop()
        if commit not in reached:
            reached.add(commit)
            todo += commits.get(commit, [])
    missing = {packet['commit'] for packet in plan['packets'].values()} - reached
    if missing:
        raise ValueError('not an ancestor of the main commit: ' + ', '.join(sorted(missing)))


def export_spin_sources(plan, commit, stage='spin'):
    """Archive the Git objects that verify_spin_sources needs. The commit must be on origin/main."""
    check = subprocess.run(['git', '-C', str(ROOT), 'merge-base', '--is-ancestor', commit, 'refs/remotes/origin/main'],
                           capture_output=True)
    if check.returncode:
        raise ValueError('the commit is not on origin/main')
    return archive_spin_sources(plan, commit, stage)


def archive_spin_sources(plan, commit, stage='spin'):
    """Collect the commit, its trees and the commits down to each packet, and verify the result."""
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise ValueError('full commit required')

    def git(*args):
        return subprocess.run(['git', '-C', str(ROOT), *args], capture_output=True)

    def payload(kind, ref):
        return base64.b64encode(subprocess.check_output(['git', '-C', str(ROOT), 'cat-file', kind, ref])).decode('ascii')

    folders = {'/'.join(path.split('/')[:i]) for path in spin_paths(plan, stage) for i in range(len(path.split('/')))}
    ancestry = []
    for packet in sorted({p['commit'] for p in plan['packets'].values()}):
        if git('merge-base', '--is-ancestor', packet, commit).returncode:
            raise ValueError('not an ancestor of the main commit: ' + packet)
        listing = git('rev-list', '--ancestry-path', packet + '..' + commit)
        ancestry += [c for c in listing.stdout.decode().split() if c not in ancestry]
    pin = {'commit': payload('commit', commit),
           'trees': {folder: payload('tree', commit + ':' + folder) for folder in sorted(folders)},
           'ancestry': [payload('commit', c) for c in ancestry if c != commit]}
    tree = subprocess.check_output(['git', '-C', str(ROOT), 'rev-parse', commit + '^{tree}'], text=True).strip()
    verify_spin_sources(plan, {'commit': commit, 'tree': tree}, pin, stage)
    return pin


def verify_review(record, *, edge=False, products=False, ward=False, spectral=False, means=False, step=False,
                  trajectory=False, induction=False, witness=False, mass=False, mixed=False, spin=False,
                  grades=False):
    if sum((edge, products, ward, spectral, means, step, trajectory, induction, witness, mass, mixed, spin, grades)) > 1:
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
    identity = r'/root/[a-z0-9_]+'
    stage = 'spin' if spin else 'grades' if grades else None
    if stage:
        files = stage_files(stage)
        path, pin = files['review'], files['pin']
        # The reviewer is independent of every implementation contributor.
        if files['reviewer'] is None or record['reviewer'] != files['reviewer']:
            raise ValueError(f'unexpected overlap {stage} implementation reviewer')
        identity = re.escape(files['reviewer'])
    if (record['path'] != path or not re.fullmatch(identity, record['reviewer'])
            or not re.fullmatch(r'[0-9a-f]{40}', record['candidate'])):
        raise ValueError('invalid implementation receipt')
    raw = (ROOT / path).read_bytes()
    header = verify(json.loads((ROOT / pin).read_bytes()), record['commit'], path,
                    record['blob_sha'], raw)
    if ([line for line in header if line.startswith(b'parent ')] != [b'parent ' + record['candidate'].encode()]
            or record['candidate'].encode() not in raw or record['reviewer'].encode() not in raw):
        raise ValueError('reviewer or candidate disagrees with the published receipt')
    if stage:
        return verify_spin_receipt(record, raw, json.loads((ROOT / pin).read_bytes()), stage)


def spin_trees(archive, commit):
    """Read the archived trees of one commit and follow the object names from the commit down."""
    raw = base64.b64decode(archive['commit'], validate=True)
    if object_id(b'commit', raw) != commit:
        raise ValueError('the archive holds another commit')
    trees = {name: base64.b64decode(archive['trees'][name], validate=True) for name in SPIN_FOLDERS}
    wanted = {'': raw.split(b'\n', 1)[0].removeprefix(b'tree ').decode('ascii')}
    entries = {}
    for name in SPIN_FOLDERS:
        if object_id(b'tree', trees[name]) != wanted[name]:
            raise ValueError('the archive holds another tree: ' + (name or 'root'))
        entries[name] = tree_entries(trees[name])
        for child in SPIN_FOLDERS:
            if child and child.rpartition('/')[0] == name:
                wanted[child] = entries[name][child.rpartition('/')[2]][1]
    return entries


def verify_spin_receipt(record, raw, pin, stage='spin'):
    """Require an explicit acceptance of exact bytes, in a commit that adds the review and nothing else.

    The result maps each reviewed path to its blob in the candidate.
    """
    files = stage_files(stage)
    before, after = (spin_trees(pin['reading'][side], record[key]) for side, key in (
        ('candidate', 'candidate'), ('review', 'commit')))
    folder, _, name = files['review'].rpartition('/')
    if name in before[folder] or name not in after[folder]:
        raise ValueError('the review must be a new file')
    allowed = {'': {'n1'}, 'n1': {'milestones'}, folder: {name}}
    for place in SPIN_FOLDERS:
        old, new = before[place], after[place]
        if {k for k in old.keys() | new.keys() if old.get(k) != new.get(k)} - allowed.get(place, set()):
            raise ValueError('the review commit changes more than the review')
    plan = json.loads((ROOT / files['plan']).read_bytes())
    if not record['reviewer'].strip() or record['reviewer'] in plan['implementation_author']:
        raise ValueError('the author cannot review the implementation')
    lines = raw.decode('utf-8').splitlines()
    fields = {}
    for line in lines:
        key, colon, value = line.partition(':')
        if colon and key in ('Decision', 'Reviewer', 'Candidate', 'Candidate tree'):
            fields.setdefault(key, []).append(value.strip())
    commit = base64.b64decode(pin['reading']['candidate']['commit'], validate=True)
    expected = {'Decision': ['ACCEPT'], 'Reviewer': [record['reviewer']], 'Candidate': [record['candidate']],
                'Candidate tree': [commit.split(b'\n', 1)[0].removeprefix(b'tree ').decode('ascii')]}
    if fields != expected:
        raise ValueError('the receipt must state one decision ACCEPT, its reviewer, the candidate and its tree')
    blobs = {}
    for path in files['reviewed']:
        place, _, file = path.rpartition('/')
        blobs[path] = before[place][file][1]
        if [line for line in lines if line.startswith(f'- `{path}`')] != [f'- `{path}` {blobs[path]}']:
            raise ValueError('the receipt must state the reviewed blob of ' + path)
    return blobs


def spin_receipt_assignment(match, prefix='SPIN'):
    """Only an ordinary literal dictionary of five strings can replace the reviewed placeholder."""
    try:
        record = ast.literal_eval(match.group(1))
    except (SyntaxError, ValueError) as exc:
        raise ValueError('expected a literal receipt') from exc
    if (not isinstance(record, dict) or set(record) != {'path', 'commit', 'blob_sha', 'candidate', 'reviewer'}
            or any(not isinstance(s, str) for s in record.values()) or repr(record) != match.group(1)):
        raise ValueError('invalid receipt assignment')
    return prefix + '_CODE_REVIEW = None'


def verify_spin_programs(blobs, stage='spin'):
    """Compare the present programs with the reviewed ones. Only the two receipt constants may differ."""
    files = stage_files(stage)
    prefix = files['prefix']
    for path in files['programs']:
        text = (ROOT / path).read_bytes().decode('utf-8')
        if path.endswith('/published_pin.py'):
            text = re.sub(rf"^{prefix}_REVIEWER = '[^'\n]+'$", prefix + '_REVIEWER = None', text, count=1, flags=re.M)
        elif path == 'n1/milestones/manage.py':
            text = re.sub(rf'^{prefix}_CODE_REVIEW = (\{{[^{{}}\n]*\}})$', lambda m: spin_receipt_assignment(m, prefix),
                          text, count=1, flags=re.M)
        if object_id(b'blob', text.encode('utf-8')) != blobs[path]:
            raise ValueError('the program is not the reviewed one: ' + path)


def export_spin_review(commit, stage='spin'):
    """Archive the review commit, its parent and the trees that show the whole difference."""
    pin = export(commit, stage_files(stage)['review'])

    def read(kind, ref):
        raw = subprocess.check_output(['git', '-C', str(ROOT), 'cat-file', kind, ref])
        return base64.b64encode(raw).decode('ascii')

    parent = subprocess.check_output(['git', '-C', str(ROOT), 'rev-parse', commit + '^'], text=True).strip()
    pin['reading'] = {side: {'commit': read('commit', ref),
                             'trees': {name: read('tree', ref + ':' + name) for name in SPIN_FOLDERS}}
                      for side, ref in (('candidate', parent), ('review', commit))}
    return pin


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
    parser.add_argument('path', help='one file, or overlap_spin_1_12.json or overlap_grades_1_13.json for all '
                                     'sources of map 1.12.0 or 1.13.0')
    args = parser.parse_args()
    plans = {Path(stage_files(name)['plan']).name: name for name in ('spin', 'grades')}
    reviews = {stage_files(name)['review']: name for name in ('spin', 'grades')}
    if args.path in plans:
        stage_plan = json.loads((ROOT / 'n1/milestones' / args.path).read_bytes())
        print(json.dumps(export_spin_sources(stage_plan, args.commit, plans[args.path]), indent=2))
    elif args.path in reviews:
        print(json.dumps(export_spin_review(args.commit, reviews[args.path]), indent=2))
    else:
        print(json.dumps(export(args.commit, args.path), indent=2))
