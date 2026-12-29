"""Map 1.13: independent immutable source and receipt-only commit verification.

The 1.12 verifier is retained unchanged. This module checks new source bytes and their
ancestry, frozen predecessor files, reviewed candidate blobs and the exact one-file
receipt commit, without network access or relying on mutable PR state.
"""
from __future__ import annotations

import ast
import base64
import json
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
GRADE_PLAN = 'n1/milestones/overlap_partial_grade_1_13.json'
GRADE_SOURCES_PIN = 'n1/milestones/partial_grade_sources_pin_1_13.json'
GRADE_REVIEW_PATH = 'n1/milestones/partial_grade_implementation_review_1_13.md'
GRADE_REVIEW_PIN = 'n1/milestones/partial_grade_implementation_pin_1_13.json'
GRADE_REVIEWER = 'OpenAI Dot GPT-6 /root/five_grade_receipts'
GRADE_CODE_REVIEW = {'path': 'n1/milestones/partial_grade_implementation_review_1_13.md', 'commit': '313b67efcc9dbfc21c314aad268988c91db85270', 'blob_sha': 'f5ec8934545ca96c195e282b7c52ba24d27b4640', 'candidate': '37c14b193307287d51d7472ce319c255640d1f71', 'reviewer': 'OpenAI Dot GPT-6 /root/five_grade_receipts'}

SOURCE_MAIN = '22f2540e8a02c5f8868e7d11b88dc50c0c5981b6'
SOURCE_TREE = '4b0a883eba32831ff115c425c633c2c1834b0562'
ARCHIVE = 'n1/milestones/history/map_1_12_0'
FROZEN = {
    'README.md': 'b88815b494700e4a176033ded821dc47d446852a',
    'assessment.json': 'e7e0b1e3f188b5c5e3974c470a75c2c2e62566a5',
    'catalog.md': 'ab5ea6f6c2ba71d0b051288cb1b9d9f09b4eaf76',
    'ledger.json': 'd0211bca7fc5ae5ad32ab665b30d654d1ef4fca1',
    'obstructions.md': '4e008553e54a4c08b4bd954c8d611ed60b26c4ab',
    'revisions.md': '21787f70124db5b1acd94a5e85bb19163abbac7e',
    'scope_audit.md': '60abec1e5d9c2cded2b44fb6f3363892da8b632f',
    'workflow.md': '2a5297782c2dd7e4f6e10f8c86378d41e49f15dc',
    'project.json': 'e83a75a60854c588eeda91c6d50073b834923ee1',
    'programs/n1/milestones/manage.py': '774a1280ce14ae405a22aaa0e8b43c4e37902038',
    'programs/n1/milestones/published_pin.py': 'cf0ad2edb03450f5b0f0a7ff5c170e5cdf2cd065',
    'programs/n1/milestones/test_overlap_spin.py': '89f144f8d960844e7fdd6b92cbda98908fc24cac',
    'programs/coordination/manage.py': 'bca93d831287504b07772d726c8fee1229037381',
}
GRADE_PROGRAMS = (
    'n1/milestones/manage.py',
    'n1/milestones/published_pin.py',
    'n1/milestones/partial_grade_published_pin.py',
    'n1/milestones/overlap_partial_grade_1_13.py',
    'coordination/manage.py',
    'n1/milestones/test_overlap_spin.py',
    'n1/milestones/test_graded_scoring.py',
    'n1/milestones/test_overlap_partial_grade.py',
    '.github/workflows/coordination.yml',
)
GRADE_REVIEWED = (
    GRADE_PLAN, GRADE_SOURCES_PIN,
    'n1/milestones/ledger.json', 'n1/milestones/assessment.json',
    'coordination/project.json',
    *GRADE_PROGRAMS, *(ARCHIVE + '/' + name for name in FROZEN),
)
GRADE_FOLDERS = tuple(sorted(
    {'/'.join(path.split('/')[:i]) for path in (*GRADE_REVIEWED, GRADE_REVIEW_PATH)
     for i in range(len(path.split('/')))}, key=lambda p: (p.count('/'), p != '', p)
))
IMPLEMENTATION_AUTHORS = frozenset(('/root', '/root/fractional_replay_design',
                                    '/root/coordinate_replay_audit', '/root/f01_receipt_check',
                                    '/root/replay_regression_audit'))
RECORD_KEYS = {'path', 'commit', 'blob_sha', 'candidate', 'reviewer'}
HEX = re.compile(r'[0-9a-f]{40}\Z')


def _root(root):
    return ROOT if root is None else Path(root)


def _old(root):
    return runpy.run_path(str(root / 'n1/milestones/published_pin.py'))


def _decode(value):
    return base64.b64decode(value, validate=True)


def _header(raw):
    header = raw.split(b'\n\n', 1)[0].splitlines()
    if not header or not re.fullmatch(rb'tree [0-9a-f]{40}', header[0]):
        raise ValueError('invalid Git commit tree')
    if any(not re.fullmatch(rb'parent [0-9a-f]{40}', h) for h in header if h.startswith(b'parent ')):
        raise ValueError('invalid Git commit parent')
    return header


def _hex(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def _receipt(record):
    if (not isinstance(record, dict) or set(record) != RECORD_KEYS
            or any(not isinstance(s, str) for s in record.values())
            or not all(_hex(record[s]) for s in ('commit', 'blob_sha', 'candidate'))
            or record['path'] != GRADE_REVIEW_PATH
            or not record['reviewer'].strip()):
        raise ValueError('invalid partial-grade implementation receipt')


def verify_frozen_predecessor(*, root=None):
    """Verify all nine old publications and four archived programs byte-for-byte.

    Also apply the unchanged old reviewed-program guard to the archived copy.
    The old source plan/receipt pins stay live and are themselves checked by the
    old manager's historical replay.
    """
    root = _root(root)
    old = _old(root)
    oid = old['object_id']
    for path, blob in FROZEN.items():
        if oid(b'blob', (root / ARCHIVE / path).read_bytes()) != blob:
            raise ValueError('changed frozen map 1.12.0 file: ' + path)
    text = (root / ARCHIVE / 'programs/n1/milestones/manage.py').read_text()
    assignment = re.findall(r'^SPIN_CODE_REVIEW = (.+)$', text, flags=re.M)
    if len(assignment) != 1:
        raise ValueError('missing frozen spin receipt')
    receipt = ast.literal_eval(assignment[0])
    reviewed = old['verify_review'](receipt, spin=True)
    # runpy's functions keep their own globals. Redirect only the archived
    # comparison, not the live historical receipt and pin verification.
    archived_check = old['verify_spin_programs']
    original = archived_check.__globals__['ROOT']
    try:
        archived_check.__globals__['ROOT'] = root / ARCHIVE / 'programs'
        archived_check(reviewed)
    finally:
        archived_check.__globals__['ROOT'] = original


def verify_grade_sources(plan, main=None, pin=None, *, root=None):
    """Verify reviewed sources are regular files on the pinned actual main.

    The raw archive contains the commit and relevant directory trees plus the
    ancestor paths to every immutable source commit. The predecessor file
    hash and old receipt guard cannot be changed by a replacement source plan.
    """
    root = _root(root)
    old = _old(root)
    oid, verify = old['object_id'], old['verify']
    expected_main = {'commit': SOURCE_MAIN, 'tree': SOURCE_TREE}
    if main is not None and main != expected_main:
        raise ValueError('unexpected partial-grade source main')
    if plan.get('source_main') != SOURCE_MAIN:
        raise ValueError('source plan must bind reviewed main')
    if plan.get('frozen') != {
            'map': '1.12.0', 'ledger_blob': FROZEN['ledger.json'],
            'assessment_blob': FROZEN['assessment.json']}:
        raise ValueError('incorrect frozen predecessor in source plan')
    if pin is None:
        pin = json.loads((root / GRADE_SOURCES_PIN).read_bytes())
    if set(pin) != {'commit', 'trees', 'ancestry'}:
        raise ValueError('unexpected source archive structure')
    raw = _decode(pin['commit'])
    if oid(b'commit', raw) != SOURCE_MAIN or _header(raw)[0] != b'tree ' + SOURCE_TREE.encode():
        raise ValueError('source pin does not bind reviewed main')
    paths = {}
    source_commits = set()
    if not isinstance(plan.get('sources'), dict) or not plan['sources']:
        raise ValueError('missing grade sources')
    for item in plan['sources'].values():
        path, blob, commit = item['path'], item['blob_sha'], item['commit']
        if (not _hex(blob) or not _hex(commit) or item['id'] != commit + ':' + path
                or item.get('availability') != 'assessed_main'
                or not path.startswith('n1/research/overlap_adjoint_20261205/')
                or any(name in ('', '.', '..') for name in path.split('/'))):
            raise ValueError('invalid grade evidence source')
        if paths.setdefault(path, blob) != blob:
            raise ValueError('inconsistent versions of source path: ' + path)
        source_commits.add(commit)
    folders = {'/'.join(path.split('/')[:i]) for path in paths for i in range(len(path.split('/')))}
    if set(pin['trees']) != folders:
        raise ValueError('source archive folders differ from plan')
    for path, blob in paths.items():
        parts = path.split('/')
        chain = {'commit': pin['commit'],
                 'trees': [pin['trees']['/'.join(parts[:i])] for i in range(len(parts))]}
        verify(chain, SOURCE_MAIN, path, blob, (root / path).read_bytes())
    ancestry = {}
    for encoded in (pin['commit'], *pin['ancestry']):
        data = _decode(encoded)
        commit = oid(b'commit', data)
        if commit in ancestry:
            raise ValueError('duplicate source ancestry object')
        ancestry[commit] = [line[7:].decode('ascii') for line in _header(data)
                            if line.startswith(b'parent ')]
    reached, todo = set(), [SOURCE_MAIN]
    while todo:
        commit = todo.pop()
        if commit not in reached:
            reached.add(commit)
            todo.extend(ancestry.get(commit, []))
    if set(ancestry) - reached:
        raise ValueError('unreachable source ancestry object')
    missing = source_commits - reached
    if missing:
        raise ValueError('not a source main ancestor: ' + ', '.join(sorted(missing)))
    verify_frozen_predecessor(root=root)


def _receipt_trees(archive, commit, old):
    """Return full reviewed directory entry maps authenticated from one commit."""
    if set(archive) != {'commit', 'trees'} or set(archive['trees']) != set(GRADE_FOLDERS):
        raise ValueError('wrong review-tree archive structure')
    raw = _decode(archive['commit'])
    if old['object_id'](b'commit', raw) != commit:
        raise ValueError('review-tree archive holds another commit')
    header = _header(raw)
    wanted = {'': header[0][5:].decode('ascii')}
    entries = {}
    for name in GRADE_FOLDERS:
        tree = _decode(archive['trees'][name])
        if old['object_id'](b'tree', tree) != wanted[name]:
            raise ValueError('review tree hash mismatch at ' + name)
        entries[name] = old['tree_entries'](tree)
        for child in GRADE_FOLDERS:
            if child and child.rpartition('/')[0] == name:
                mode, sha = entries[name][child.rpartition('/')[2]]
                if mode != b'40000':
                    raise ValueError('review path not a directory: ' + child)
                wanted[child] = sha
    return header, entries


def verify_review(record, *, root=None, pin=None, plan=None):
    """Require one signed independent ACCEPT and a receipt-only child commit.

    The candidate and receipt trees must prove the entire commit delta; all
    candidate reviewed paths and blob names are explicitly listed in the note.
    No candidate placeholder or simulated receipt can pass.
    """
    root = _root(root)
    old = _old(root)
    _receipt(record)
    if GRADE_REVIEWER is None or GRADE_CODE_REVIEW is None:
        raise ValueError('no published partial-grade implementation receipt')
    if record != GRADE_CODE_REVIEW or record['reviewer'] != GRADE_REVIEWER:
        raise ValueError('unexpected implementation reviewer or receipt')
    if plan is None:
        plan = json.loads((root / GRADE_PLAN).read_bytes())
    # The production plan is the already-frozen scientific source plan; it has
    # no implementation-author field. Bind the distinct implementation lanes here.
    identity = record['reviewer'].split()[-1]
    if not re.fullmatch(r'/root/[a-z0-9_]+', identity) or identity in IMPLEMENTATION_AUTHORS:
        raise ValueError('implementation reviewer must be independent of named authors')
    if pin is None:
        pin = json.loads((root / GRADE_REVIEW_PIN).read_bytes())
    if set(pin) != {'commit', 'trees', 'reading'} or set(pin['reading']) != {'candidate', 'review'}:
        raise ValueError('incorrect receipt archive')
    data = (root / GRADE_REVIEW_PATH).read_bytes()
    reviewed_header = old['verify'](pin, record['commit'], GRADE_REVIEW_PATH, record['blob_sha'], data)
    expected_parent = [b'parent ' + record['candidate'].encode()]
    if [h for h in reviewed_header if h.startswith(b'parent ')] != expected_parent:
        raise ValueError('receipt is not the sole child of reviewed candidate')
    before_header, before = _receipt_trees(pin['reading']['candidate'], record['candidate'], old)
    after_header, after = _receipt_trees(pin['reading']['review'], record['commit'], old)
    if [h for h in after_header if h.startswith(b'parent ')] != expected_parent:
        raise ValueError('receipt-tree candidate parent mismatch')
    folder, _, name = GRADE_REVIEW_PATH.rpartition('/')
    if name in before[folder] or after[folder].get(name) != (b'100644', record['blob_sha']):
        raise ValueError('review must be a new regular file')
    allowed = {'': {'n1'}, 'n1': {'milestones'}, folder: {name}}
    for place in GRADE_FOLDERS:
        a, b = before[place], after[place]
        changes = {k for k in a.keys() | b.keys() if a.get(k) != b.get(k)}
        if changes != allowed.get(place, set()):
            raise ValueError('receipt commit changes more than the review: ' + place)
    lines = data.decode('utf-8').splitlines()
    fields = {}
    for line in lines:
        key, colon, value = line.partition(':')
        if colon and key in ('Decision', 'Reviewer', 'Candidate', 'Candidate tree'):
            fields.setdefault(key, []).append(value.strip())
    if fields != {'Decision': ['ACCEPT'], 'Reviewer': [record['reviewer']],
                  'Candidate': [record['candidate']],
                  'Candidate tree': [before_header[0][5:].decode('ascii')]}:
        raise ValueError('receipt must state one exact ACCEPT, reviewer, candidate and tree')
    blobs = {}
    for path in GRADE_REVIEWED:
        place, _, file = path.rpartition('/')
        mode, blob = before[place][file]
        if mode != b'100644' or not _hex(blob):
            raise ValueError('reviewed path is not a regular file: ' + path)
        if [line for line in lines if line.startswith(f'- `{path}`')] != [f'- `{path}` {blob}']:
            raise ValueError('receipt must state one exact blob of ' + path)
        blobs[path] = blob
    return blobs


def _receipt_assignment(match):
    expression = match.group(1)
    record = ast.literal_eval(expression)
    _receipt(record)
    if repr(record) != expression or record != GRADE_CODE_REVIEW:
        raise ValueError('not the exact literal published receipt assignment')
    return 'GRADE_CODE_REVIEW = None'


def _reviewer_assignment(match):
    expression = match.group(1)
    reviewer = ast.literal_eval(expression)
    if not isinstance(reviewer, str) or repr(reviewer) != expression or reviewer != GRADE_REVIEWER:
        raise ValueError('not the exact literal published reviewer assignment')
    return 'GRADE_REVIEWER = None'


def verify_grade_programs(blobs, *, root=None):
    """Only the two exact literal receipt constants may change after review."""
    root = _root(root)
    old = _old(root)
    if not isinstance(blobs, dict) or set(blobs) != set(GRADE_REVIEWED):
        raise ValueError('incorrect reviewed path set')
    for path in GRADE_PROGRAMS:
        raw = (root / path).read_bytes()
        if path == 'n1/milestones/partial_grade_published_pin.py':
            string = raw.decode('utf-8')
            string, n = re.subn(r'^GRADE_REVIEWER = (.+)$', _reviewer_assignment, string, flags=re.M)
            string, m = re.subn(r'^GRADE_CODE_REVIEW = (.+)$', _receipt_assignment, string, flags=re.M)
            if n != 1 or m != 1:
                raise ValueError('missing or duplicate receipt constants')
            raw = string.encode('utf-8')
        if old['object_id'](b'blob', raw) != blobs[path]:
            raise ValueError('program is not the reviewed one: ' + path)


def export_grade_review(commit, *, root=None):
    """Export actual local Git objects of a real receipt-only commit for later verification."""
    root = _root(root)
    old = _old(root)
    if not _hex(commit):
        raise ValueError('full reviewed commit required')
    def payload(kind, ref):
        return base64.b64encode(subprocess.check_output(
            ['git', '-C', str(root), 'cat-file', kind, ref])).decode('ascii')
    parent = subprocess.check_output(
        ['git', '-C', str(root), 'rev-parse', commit + '^'], text=True).strip()
    names = GRADE_REVIEW_PATH.split('/')
    pin = {'commit': payload('commit', commit),
           'trees': [payload('tree', commit + ':' + '/'.join(names[:i])) for i in range(len(names))]}
    data = (root / GRADE_REVIEW_PATH).read_bytes()
    old['verify'](pin, commit, GRADE_REVIEW_PATH, old['object_id'](b'blob', data), data)
    pin['reading'] = {
        side: {'commit': payload('commit', ref),
               'trees': {name: payload('tree', ref + ':' + name) for name in GRADE_FOLDERS}}
        for side, ref in (('candidate', parent), ('review', commit))}
    return pin
