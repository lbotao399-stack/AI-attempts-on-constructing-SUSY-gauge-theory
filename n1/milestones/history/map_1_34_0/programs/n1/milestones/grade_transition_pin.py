"""Authenticated Git-object pins for append-only reviewed grade transitions.

No network access, Git checkout, or mutable pull-request metadata is needed.
The source pin verifies current proof bytes and the predecessor archive against
one actual main tree; the receipt verifies the exact reviewed pending candidate
and a sole-child ACCEPT note. Publication must still obtain the real independent
review: Git hashes authenticate objects and bytes, not the reviewer’s identity.
"""
from __future__ import annotations

import base64
import json
import hashlib
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[2]
PREFIX = 'n1/milestones/grade_transitions/'
CANONICAL = frozenset(('n1/milestones/ledger.json',
                       'n1/milestones/assessment.json',
                       'coordination/project.json'))
CANONICAL_ARCHIVE = {
    **{'n1/milestones/' + name: name for name in (
        'README.md', 'assessment.json', 'catalog.md', 'ledger.json',
        'obstructions.md', 'revisions.md', 'scope_audit.md', 'workflow.md')},
    'coordination/project.json': 'project.json',
    'coordination/assessment.json': 'coordination_assessment.json',
    'COORDINATION.md': 'COORDINATION.md',
}
PROGRAMS = frozenset((
    'n1/milestones/manage.py',
    'n1/milestones/published_pin.py',
    'n1/milestones/partial_grade_published_pin.py',
    'n1/milestones/overlap_partial_grade_1_13.py',
    'n1/milestones/grade_transition.py',
    'n1/milestones/grade_transition_pin.py',
    'n1/milestones/replay_grade_history.py',
    'n1/milestones/test_grade_transition.py',
    'n1/milestones/test_graded_scoring.py',
    'n1/milestones/test_overlap_partial_grade.py',
    'n1/milestones/test_overlap_spin.py',
    'coordination/manage.py',
    'coordination/grade_transition.py',
    '.github/workflows/coordination.yml',
))
PREDECESSOR_PROGRAMS = frozenset((
    'n1/milestones/manage.py',
    'n1/milestones/published_pin.py',
    'n1/milestones/partial_grade_published_pin.py',
    'n1/milestones/overlap_partial_grade_1_13.py',
    'coordination/manage.py',
    'n1/milestones/test_overlap_spin.py',
    'n1/milestones/test_graded_scoring.py',
    'n1/milestones/test_overlap_partial_grade.py',
    '.github/workflows/coordination.yml',
))
RECORD_KEYS = {'path', 'commit', 'blob_sha', 'candidate', 'reviewer'}
HEX = re.compile(r'[0-9a-f]{40}\Z')
VERSION = re.compile(r'1\.(0|[1-9][0-9]*)\.0\Z')
LANE = re.compile(r'/root(?:/[a-z0-9_]+)?\Z')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _root(root):
    return ROOT if root is None else Path(root)


def _old(root):
    # The helper is frozen before it is executed.  Without this independent
    # standard-library hash, a replaced helper could vitiate its own check.
    path = 'n1/milestones/published_pin.py'
    raw = _read(root, path)
    require(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
            == 'cf0ad2edb03450f5b0f0a7ff5c170e5cdf2cd065',
            'immutable predecessor Git verification helper changed')
    return runpy.run_path(str(root / path))


def _hex(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def _path(value):
    return (isinstance(value, str) and not any(c in value for c in '\\\x00\r\n')
            and all(x not in ('', '.', '..') for x in value.split('/')))


def _stem(version):
    match = VERSION.fullmatch(version) if isinstance(version, str) else None
    require(match is not None, 'invalid grade transition version')
    return 'map_' + version.replace('.', '_')


def _files(plan):
    stem = PREFIX + _stem(plan['version'])
    return {key: stem + suffix for key, suffix in (
        ('plan', '.json'), ('sources', '_sources.json'),
        ('review', '_review.md'), ('record', '_receipt.json'),
        ('pin', '_implementation_pin.json'))}


def archive_path(plan, original):
    require(_path(original), 'invalid archive original path')
    folder = 'n1/milestones/history/' + _stem(plan['predecessor'])
    target = CANONICAL_ARCHIVE.get(original, 'programs/' + original)
    return folder + '/' + target


def _read(root, path):
    require(_path(path), 'invalid local path')
    file = root / path
    require(file.is_file() and not file.is_symlink(), 'not a regular local file: ' + path)
    return file.read_bytes()


def _json(root, path):
    # JSON object field ambiguity is rejected rather than using the last value.
    def object_pairs(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    return json.loads(_read(root, path), object_pairs_hook=object_pairs)


def _lane(value):
    if not isinstance(value, str) or not value.strip():
        return None
    identity = value.strip().split()[-1]
    return identity if LANE.fullmatch(identity) else None


def _plan_checks(plan, root):
    require(isinstance(plan, dict), 'grade transition plan must be an object')
    files = _files(plan)
    version = int(VERSION.fullmatch(plan['version']).group(1))
    prior = VERSION.fullmatch(plan['predecessor']) if isinstance(plan.get('predecessor'), str) else None
    require(version >= 14 and prior is not None and int(prior.group(1)) + 1 == version,
            'grade transition must be the next version after its predecessor')
    require(_json(root, files['plan']) == plan,
            'supplied grade plan differs from the exact plan file')
    require(isinstance(plan.get('implementation_authors'), list)
            and plan['implementation_authors']
            and all(_lane(x) is not None for x in plan['implementation_authors'])
            and len(set(map(_lane, plan['implementation_authors']))) == len(plan['implementation_authors']),
            'invalid implementation authors')
    require(_lane(plan.get('implementation_author')) in set(map(_lane, plan['implementation_authors'])),
            'implementation author missing from authors')
    main = plan.get('source_main')
    require(isinstance(main, dict) and set(main) == {'commit', 'tree'}
            and _hex(main['commit']) and _hex(main['tree']),
            'invalid exact source main')
    archive = plan.get('archive')
    require(isinstance(archive, dict) and
            set(CANONICAL_ARCHIVE) <= set(archive) and PREDECESSOR_PROGRAMS <= set(archive)
            and all(_path(path) and _hex(blob) for path, blob in archive.items()),
            'missing or invalid frozen predecessor archive paths')
    archived_paths = {archive_path(plan, path) for path in archive}
    require(len(archived_paths) == len(archive), 'duplicate frozen archive path')
    sources = plan.get('sources')
    require(isinstance(sources, dict) and bool(sources), 'missing proof and scope sources')
    source_paths, source_ids = set(), set()
    source_bytes = set()
    for name, item in sources.items():
        require(isinstance(item, dict) and set(item) ==
                {'id', 'path', 'commit', 'blob_sha', 'kind', 'pull_request', 'availability', 'url'},
                'invalid evidence record')
        path, blob, commit = item['path'], item['blob_sha'], item['commit']
        require(_path(path) and path.startswith('n1/research/')
                and name == path.rpartition('/')[2]
                and _hex(blob) and _hex(commit)
                and item['id'] == commit + ':' + path
                and item['kind'] in ('proof_note', 'scope_review')
                and item['availability'] == 'assessed_main'
                and isinstance(item['url'], str) and item['url'].strip(),
                'invalid source metadata: ' + str(name))
        require(path not in source_paths and item['id'] not in source_ids
                and (path, blob) not in source_bytes,
                'duplicate source identity or path: ' + path)
        source_paths.add(path)
        source_ids.add(item['id'])
        source_bytes.add((path, blob))
    require(not (source_paths & set(archive)), 'proof paths overlap archive originals')
    reviewed = plan.get('reviewed_paths')
    require(isinstance(reviewed, list) and all(_path(path) for path in reviewed)
            and len(set(reviewed)) == len(reviewed), 'invalid reviewed path set')
    required = archived_paths | source_paths | PROGRAMS | CANONICAL | {files['plan'], files['sources']}
    require(required <= set(reviewed), 'review path set omits a required file')
    require(not ({files['review'], files['record'], files['pin']} & set(reviewed)),
            'review path set contains a later receipt artifact')
    return files


def _decode(text):
    require(isinstance(text, str), 'Git object payload is not base64 text')
    return base64.b64decode(text, validate=True)


def _header(raw):
    require(b'\n\n' in raw, 'invalid Git commit (no header separator)')
    header = raw.split(b'\n\n', 1)[0].splitlines()
    require(bool(header) and re.fullmatch(rb'tree [0-9a-f]{40}', header[0]),
            'invalid Git commit tree')
    parents = [line for line in header if line.startswith(b'parent ')]
    require(all(re.fullmatch(rb'parent [0-9a-f]{40}', line) for line in parents)
            and len(set(parents)) == len(parents), 'invalid or duplicate Git parent')
    require(sum(line.startswith(b'tree ') for line in header) == 1, 'duplicate Git commit tree')
    return header


def _parents(header):
    return [line[7:].decode('ascii') for line in header if line.startswith(b'parent ')]


def _folders(paths):
    return { '/'.join(path.split('/')[:i]) for path in paths for i in range(len(path.split('/'))) }


def _tree_archive(raw_commit, encoded_trees, folders, commit, old, tree=None):
    """Authenticate every directory map, strictly from one commit object."""
    raw = _decode(raw_commit)
    require(_hex(commit) and old['object_id'](b'commit', raw) == commit,
            'incorrect Git commit object')
    header = _header(raw)
    tree_id = header[0][5:].decode('ascii')
    require(tree is None or tree == tree_id, 'incorrect commit tree')
    require(isinstance(encoded_trees, dict) and set(encoded_trees) == folders,
            'wrong exact directory set in Git archive')
    expected = {'': tree_id}
    maps = {}
    for folder in sorted(folders, key=lambda p: (p.count('/'), p != '', p)):
        content = _decode(encoded_trees[folder])
        require(folder in expected and old['object_id'](b'tree', content) == expected[folder],
                'Git tree hash mismatch: ' + folder)
        entries = old['tree_entries'](content)
        maps[folder] = entries
        for child in folders:
            if child and child.rpartition('/')[0] == folder:
                name = child.rpartition('/')[2]
                mode, sha = entries[name]
                require(mode == b'40000' and _hex(sha), 'expected Git directory: ' + child)
                expected[child] = sha
    return header, maps


def _leaf(entries, path):
    folder, _, file = path.rpartition('/')
    mode, blob = entries[folder][file]
    require(mode == b'100644' and _hex(blob), 'expected regular Git file: ' + path)
    return blob


def verify_sources(plan, root=None):
    """Verify current main and exact proof bytes at each claimed origin commit."""
    root = _root(root)
    files = _plan_checks(plan, root)
    old = _old(root)
    oid = old['object_id']
    pin = _json(root, files['sources'])
    require(isinstance(pin, dict) and set(pin) == {'commit', 'trees', 'ancestry', 'origins'},
            'invalid source archive fields')
    main = plan['source_main']
    paths = dict(plan['archive'])
    for item in plan['sources'].values():
        paths[item['path']] = item['blob_sha']
    header, entries = _tree_archive(pin['commit'], pin['trees'], _folders(paths),
                                    main['commit'], old, main['tree'])
    for path, blob in paths.items():
        local = archive_path(plan, path) if path in plan['archive'] else path
        require(_leaf(entries, path) == blob and oid(b'blob', _read(root, local)) == blob,
                'source or archived predecessor mismatch: ' + path)
    require(isinstance(pin['ancestry'], list), 'invalid source ancestry archive')
    ancestry = {main['commit']: _parents(header)}
    for encoded in pin['ancestry']:
        raw = _decode(encoded)
        comm = oid(b'commit', raw)
        require(comm not in ancestry, 'duplicate source ancestry object')
        ancestry[comm] = _parents(_header(raw))
    reached, pending = set(), [main['commit']]
    while pending:
        commit = pending.pop()
        if commit not in reached:
            reached.add(commit)
            pending.extend(ancestry.get(commit, ()))
    require(not (set(ancestry) - reached), 'unreachable object in source ancestry archive')
    origins = pin['origins']
    source_paths = {}
    for item in plan['sources'].values():
        commit = item['commit']
        require(commit in reached and commit in ancestry,
                'source commit lacks exact archived ancestry object: ' + commit)
        source_paths.setdefault(commit, {})[item['path']] = item['blob_sha']
    require(isinstance(origins, dict) and set(origins) == set(source_paths),
            'origin archive must name exactly the claimed source commits')
    for commit, expected in source_paths.items():
        origin = origins[commit]
        require(isinstance(origin, dict) and set(origin) == {'commit', 'trees'},
                'invalid origin-commit tree archive: ' + commit)
        # Reaching an ancestor alone does not authenticate the evidence ID.
        # The same source path and blob must be present in that ancestor.
        _, origin_entries = _tree_archive(
            origin['commit'], origin['trees'], _folders(expected), commit, old)
        for path, blob in expected.items():
            require(_leaf(origin_entries, path) == blob,
                    'evidence path or blob differs at claimed origin: ' + commit + ':' + path)
    return True


def _record(record, plan, files):
    require(isinstance(record, dict) and set(record) == RECORD_KEYS
            and record['path'] == files['review']
            and all(_hex(record[key]) for key in ('commit', 'blob_sha', 'candidate')),
            'invalid exact implementation receipt record')
    reviewer = _lane(record.get('reviewer'))
    authors = set(map(_lane, plan['implementation_authors']))
    require(reviewer is not None and reviewer != '/root' and reviewer not in authors
            and record['reviewer'] not in plan['implementation_authors'],
            'implementation reviewer must be independent of every named author')


def verify_review(plan, root=None):
    """Require a single independent ACCEPT receipt as the only child change.

    The receipt note names exact pending candidate bytes.  The returned blob
    map is checked against live programs; primary and coordination replay check
    final canonical ledger/assessment/project separately.
    """
    root = _root(root)
    files = _plan_checks(plan, root)
    record = _json(root, files['record'])
    _record(record, plan, files)
    old = _old(root)
    pin = _json(root, files['pin'])
    require(isinstance(pin, dict) and set(pin) == {'commit', 'trees', 'reading'}
            and isinstance(pin['reading'], dict) and set(pin['reading']) == {'candidate', 'review'},
            'invalid implementation receipt pin')
    data = _read(root, files['review'])
    receipt_header = old['verify'](pin, record['commit'], record['path'], record['blob_sha'], data)
    require(_parents(receipt_header) == [record['candidate']], 'receipt must be sole child of candidate')
    full_paths = set(plan['reviewed_paths']) | {files['review']}
    folders = _folders(full_paths)
    archives = pin['reading']
    for side in ('candidate', 'review'):
        require(isinstance(archives[side], dict) and set(archives[side]) == {'commit', 'trees'},
                'invalid review reading tree archive')
    before_header, before = _tree_archive(archives['candidate']['commit'], archives['candidate']['trees'],
                                          folders, record['candidate'], old)
    after_header, after = _tree_archive(archives['review']['commit'], archives['review']['trees'],
                                        folders, record['commit'], old)
    require(_parents(before_header) == [plan['source_main']['commit']],
            'reviewed candidate must be sole child of exact reviewed source main')
    require(_parents(after_header) == [record['candidate']],
            'review commit does not name the exact candidate as sole parent')
    folder, _, name = files['review'].rpartition('/')
    require(name not in before[folder] and after[folder].get(name) == (b'100644', record['blob_sha']),
            'independent review must be a newly added regular file')
    parts = files['review'].split('/')
    allowed = {'/'.join(parts[:i]): {part} for i, part in enumerate(parts)}
    for location in folders:
        a, b = before[location], after[location]
        changes = {k for k in a.keys() | b.keys() if a.get(k) != b.get(k)}
        require(changes == allowed.get(location, set()),
                'receipt changes more than the review file: ' + location)
    lines = data.decode('utf-8').splitlines()
    fields = {}
    for line in lines:
        key, colon, value = line.partition(':')
        if colon and key in ('Decision', 'Reviewer', 'Candidate', 'Candidate tree'):
            fields.setdefault(key, []).append(value.strip())
    require(fields == {'Decision': ['ACCEPT'], 'Reviewer': [record['reviewer']],
                       'Candidate': [record['candidate']],
                       'Candidate tree': [before_header[0][5:].decode('ascii')]},
            'receipt must give one exact ACCEPT, reviewer, candidate and tree')
    blobs = {}
    # Reject an omitted, duplicate or additional exact-file receipt line.
    listed = []
    for line in lines:
        if line.startswith('- `'):
            match = re.fullmatch(r'- `([^`]+)` ([0-9a-f]{40})', line)
            require(match is not None, 'malformed reviewed-file receipt line')
            listed.append((match.group(1), match.group(2)))
    require(len(listed) == len(plan['reviewed_paths'])
            and len({path for path, _ in listed}) == len(listed)
            and {path for path, _ in listed} == set(plan['reviewed_paths']),
            'review must list exactly the required candidate files once')
    statements = dict(listed)
    for path in plan['reviewed_paths']:
        blob = _leaf(before, path)
        require(statements[path] == blob, 'review binds wrong candidate file: ' + path)
        blobs[path] = blob
    require(old['object_id'](b'blob', _read(root, files['plan'])) == blobs[files['plan']],
            'live descriptor is not the reviewed descriptor')
    return {'record': record, 'blobs': blobs}


def verify_programs(plan, review, root=None):
    """Require immutable reviewed bytes, except independently replayed canonicals."""
    root = _root(root)
    verified = verify_review(plan, root=root)
    require(review == verified, 'supplied receipt differs from the authenticated receipt')
    oid = _old(root)['object_id']
    for path, blob in verified['blobs'].items():
        if path not in CANONICAL:
            require(oid(b'blob', _read(root, path)) == blob,
                    'reviewed bytes changed after independent review: ' + path)
    return True
