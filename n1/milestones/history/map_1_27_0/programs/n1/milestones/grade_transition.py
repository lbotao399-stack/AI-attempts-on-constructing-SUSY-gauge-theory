"""Append-only reviewed grading transitions, initially Map 1.14.0.

The immutable Map 1.13.0 implementation remains separate.  Later stages use
this engine with one independently reviewed descriptor/receipt per version.
An unreviewed replay is always a proposed candidate, never a publication.
"""
from __future__ import annotations

import copy
import json
from datetime import date
from fractions import Fraction as F
from pathlib import Path, PurePosixPath
import re
import runpy

FIRST_VERSION = '1.14.0'
ACTIVE = ('wilson_majorana', 'adjoint_overlap')
REASON = ('Cross-family reviewed non-default partial grades on existing route(s); '
          'no criterion, status, weight, or completed-weight change.')
COMPLETION_STAGES = {
    '1.20.0': (('adjoint_overlap', 'F02', F(2)),),
    '1.21.0': (('adjoint_overlap', 'F04', F(1)), ('adjoint_overlap', 'F08', F(2))),
    '1.22.0': (('adjoint_overlap', 'F03', F(1)), ('adjoint_overlap', 'F07', F(1))),
    '1.24.0': (('adjoint_overlap', 'F10', F(2)),),
}
COMPLETION_REASONS = {
    '1.20.0': ('Cross-family reviewed completion of existing adjoint overlap F02; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.21.0': ('Cross-family reviewed completion of existing adjoint overlap F04 and F08; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.22.0': ('Cross-family reviewed completion of existing adjoint overlap F03 and F07; '
               'no criterion, weight, route, or scoring-rule change.'),
    '1.24.0': ('Cross-family reviewed completion of existing adjoint overlap F10; '
               'no criterion, weight, route, or scoring-rule change.'),
}
COMPLETION_KEYS = {'hypothesis_checks', 'excluded_claims', 'next_action'}
# These immutable proof records are globally assessed already, but are not
# in the frozen F10 closure references. Map 1.24 credits only the newly
# reviewed closure of F10, not a newly discovered mathematical theorem.
F10_REQUIRED_PROOFS = frozenset({
    'e6c74f97cff343d1b7793235e10b51cb221604a7:n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md',
    '048558646bdc30e3eb482544af1bbd858d85ad4b:n1/research/overlap_adjoint_20261205/overlap_stress_generators_dec26.md',
})
HEX = re.compile(r'[0-9a-f]{40}\Z')
VERSION = re.compile(r'1\.([1-9][0-9]*)\.0\Z')
DOCS = ('README.md', 'assessment.json', 'catalog.md', 'ledger.json', 'obstructions.md',
        'revisions.md', 'scope_audit.md', 'workflow.md')
PLAN_KEYS = {'version', 'predecessor', 'date', 'timezone', 'human_operator',
             'implementation_author', 'implementation_authors', 'source_main', 'archive',
             'sources', 'decisions', 'refused', 'reviewed_paths'}
DECISION_KEYS = {'atom', 'route', 'weight', 'prior_grade', 'grade', 'status', 'grade_basis',
                 'review', 'reviewer', 'reviewer_family', 'author_family', 'review_sections',
                 'review_receipt', 'proofs', 'proof_sections'}
SOURCE_KEYS = {'id', 'path', 'commit', 'blob_sha', 'kind', 'pull_request', 'availability', 'url'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _version(value):
    require(isinstance(value, str) and VERSION.fullmatch(value), 'invalid grade transition version')
    return int(value.split('.')[1])


def _sha(value):
    return isinstance(value, str) and HEX.fullmatch(value) is not None


def _text(value):
    return isinstance(value, str) and bool(value.strip())


def _path(value):
    return (isinstance(value, str) and value and not value.startswith('/')
            and '\\' not in value and all(x not in ('', '.', '..') for x in value.split('/')))


def family(value):
    """Do not count a new model/version label within one provider family twice."""
    require(_text(value), 'missing review model family')
    word = value.casefold()
    names = [name for name, pattern in (
        ('openai', r'\bopenai\b|\bgpt(?:\b|[-0-9])|\bcodex\b|\bastra\b'),
        ('anthropic', r'\banthropic\b|\bclaude\b|\bopus\b|\bsonnet\b'),
        ('google', r'\bgoogle\b|\bgemini\b|\bantigravity\b'),
    ) if re.search(pattern, word)]
    require(len(names) == 1, 'unknown or ambiguous review model family: ' + value)
    return names[0]


def _unique(values, message):
    require(isinstance(values, list) and all(isinstance(x, str) for x in values)
            and len(values) == len(set(values)), message)


def _object(pairs):
    result = {}
    for key, item in pairs:
        require(key not in result, 'duplicate JSON key: ' + key)
        result[key] = item
    return result


def plan_path(api, version):
    require(_version(version) >= _version(FIRST_VERSION), 'not an incremental grade version')
    return Path(api['HERE']) / 'grade_transitions' / ('map_' + version.replace('.', '_') + '.json')


def plan(api, version=FIRST_VERSION):
    """Read the exact stage descriptor; source/review pin checks occur on replay."""
    raw = plan_path(api, version).read_bytes()
    obj = json.loads(raw, parse_float=F, object_pairs_hook=_object)
    require(isinstance(obj, dict) and set(obj) == PLAN_KEYS, 'invalid grade transition descriptor fields')
    require(obj['version'] == version and _version(obj['predecessor']) == _version(version)-1,
            'nonsequential grade transition')
    require(date.fromisoformat(obj['date']).isoformat() == obj['date'], 'invalid assessment date')
    require(obj['timezone'] == 'UTC' and _text(obj['human_operator']) and _text(obj['implementation_author']),
            'missing human operator, author, or UTC date')
    _unique(obj['implementation_authors'], 'duplicate implementation authors')
    require(obj['implementation_authors'] and all(_text(x) for x in obj['implementation_authors']),
            'missing implementation author lanes')
    main = obj['source_main']
    require(isinstance(main, dict) and set(main) == {'commit', 'tree'}
            and all(_sha(value) for value in main.values()), 'invalid actual source main')
    archive = obj['archive']
    required = {'n1/milestones/' + name for name in DOCS} | {
        'coordination/project.json', 'coordination/assessment.json', 'COORDINATION.md'}
    require(isinstance(archive, dict) and required <= set(archive)
            and all(_path(p) and _sha(v) for p, v in archive.items()), 'incomplete or invalid history archive')
    _unique(obj['reviewed_paths'], 'duplicate reviewed path')
    require(obj['reviewed_paths'] and all(_path(p) for p in obj['reviewed_paths'])
            and {'n1/milestones/ledger.json', 'n1/milestones/assessment.json', 'coordination/project.json'}
            <= set(obj['reviewed_paths']), 'missing reviewed candidate documents')
    _unique(obj['refused'], 'duplicate refused decision')
    require(isinstance(obj['sources'], dict) and bool(obj['sources']), 'missing source records')
    require(isinstance(obj['decisions'], list) and bool(obj['decisions']), 'missing approved decisions')
    return obj


def history_dir(api, predecessor):
    _version(predecessor)
    return Path(api['HERE']) / 'history' / ('map_' + predecessor.replace('.', '_'))


def archive_relative(path):
    """Original repository path → relative path inside frozen history."""
    require(_path(path), 'invalid archive source path')
    if path in {'n1/milestones/' + name for name in DOCS}:
        return PurePosixPath(path).name
    special = {'coordination/project.json': 'project.json',
               'coordination/assessment.json': 'coordination_assessment.json',
               'COORDINATION.md': 'COORDINATION.md'}
    return special.get(path, 'programs/' + path)


def _original(name):
    if name in DOCS:
        return 'n1/milestones/' + name
    special = {'project.json': 'coordination/project.json',
               'coordination_assessment.json': 'coordination/assessment.json',
               'COORDINATION.md': 'COORDINATION.md'}
    return special.get(name, name)


def baseline(api, name, version=FIRST_VERSION):
    """Read a byte-pinned frozen predecessor JSON (ledger, assessment, project)."""
    descriptor = plan(api, version)
    original = _original(name)
    return api['pinned_document'](history_dir(api, descriptor['predecessor']) / archive_relative(original),
                                  descriptor['archive'][original])


def _pins(api):
    return runpy.run_path(str(Path(api['HERE']) / 'grade_transition_pin.py'))


def _read_prior(api, descriptor):
    archive_dir = history_dir(api, descriptor['predecessor'])
    for original, digest in descriptor['archive'].items():
        archived = archive_dir / archive_relative(original)
        require(api['git_blob'](archived.read_bytes()) == digest, 'changed frozen predecessor file: ' + original)
    old = baseline(api, 'ledger.json', descriptor['version'])
    assessment = baseline(api, 'assessment.json', descriptor['version'])
    require(old['map_version'] == assessment['map_version'] == descriptor['predecessor']
            and assessment['assessment_state'] == 'reviewed'
            and old['scoring_revision']['review_status'] == old['scoring_revision']['distinct_code_review'] == 'accepted',
            'predecessor must be an accepted canonical map')
    # The immutable prior review/program guard runs separately on the archived
    # 1.13 snapshot, not against newly changed live program bytes. Also demand
    # exact regenerated prior accounting from the current unchanged old branch.
    require((api['exact_json'](api['assess_graded'](old)) + '\n').encode()
            == (archive_dir / 'assessment.json').read_bytes(),
            'frozen predecessor assessment does not replay byte for byte')
    return old, assessment


def _source_ids(api, descriptor, ledger):
    held = {item['id']: item for item in ledger['evidence']}
    require(len(held) == len(ledger['evidence']), 'duplicate frozen evidence ID')
    old_ids = set(held)
    refs = {}
    for name, src in descriptor['sources'].items():
        require(isinstance(src, dict) and set(src) == SOURCE_KEYS, 'invalid source record fields')
        require(_path(src['path']) and src['path'].startswith('n1/research/')
                and name == PurePosixPath(src['path']).name and _sha(src['commit']) and _sha(src['blob_sha'])
                and src['id'] == src['commit'] + ':' + src['path']
                and src['availability'] == 'assessed_main' and src['kind'] in ('proof_note', 'scope_review')
                and type(src['pull_request']) is int and src['pull_request'] > 0
                and src['url'] == 'https://github.com/' + ledger['repository'] + '/blob/' + src['id'].replace(':', '/', 1),
                'invalid source identity or scope: ' + name)
        sid = src['id']
        require(api['git_blob']((Path(api['HERE']).parents[1] / src['path']).read_bytes()) == src['blob_sha'],
                'changed grade source bytes: ' + name)
        if sid in held:
            require(held[sid] == src, 'changed frozen source record: ' + sid)
        else:
            require(not any(s['path'] == src['path'] and s['blob_sha'] == src['blob_sha']
                            and s['availability'] == 'assessed_main' for s in held.values()),
                    'duplicate previously registered proof bytes: ' + name)
            held[sid] = src
            ledger['evidence'].append(copy.deepcopy(src))
            if src['commit'] not in ledger['main_evidence_commits']:
                ledger['main_evidence_commits'].append(src['commit'])
        refs[name] = sid
    return held, old_ids, refs


def _pending(api, version):
    descriptor = plan(api, version)
    pin_api = _pins(api)
    root = Path(api['HERE']).parents[1]
    pin_api['verify_sources'](descriptor, root=root)
    old, old_assessment = _read_prior(api, descriptor)
    ledger = copy.deepcopy(old)
    held, old_ids, ids = _source_ids(api, descriptor, ledger)
    prior = old['scoring_revision']
    ledger['scoring_revision_history'].append(copy.deepcopy(prior))
    main = descriptor['source_main']
    ledger.update(map_version=version, assessment_date=descriptor['date'], assessment_timezone=descriptor['timezone'],
                  assessed_main=main['commit'], assessed_main_tree=main['tree'])
    ledger['scoring_revision'] = revision = dict(
        from_map_version=descriptor['predecessor'], to_map_version=version, kind='graded_scope_reassessment',
        date=descriptor['date'], timezone=descriptor['timezone'], human_operator=descriptor['human_operator'],
        implementation_author=descriptor['implementation_author'], review_status='pending', distinct_code_review='pending',
        parent_commit=main['commit'], previous_assessed_main=old['assessed_main'], source_main=main['commit'],
        previous_ledger_blob=descriptor['archive']['n1/milestones/ledger.json'],
        previous_assessment_path='history/map_' + descriptor['predecessor'].replace('.', '_') + '/assessment.json',
        previous_assessment_blob=descriptor['archive']['n1/milestones/assessment.json'],
        criteria_and_decisions_blob=api['git_blob'](plan_path(api, version).read_bytes()),
        previous_route_scores_rational=old_assessment['route_scores_rational'],
        previous_main_only_route_scores_rational=old_assessment['main_only_route_scores_rational'],
        accounting_change_reason=COMPLETION_REASONS.get(version, REASON), prior_graded_revision=copy.deepcopy(prior),
        arithmetic_receipt=ids[descriptor['decisions'][0]['review']], proof_decisions=[],
    )
    leaves = {part['id']: (part, weight) for m in ledger['milestones'] for part, weight in api['atomic_entries'](m)}
    require(len(leaves) == 103 and sum((weight for _, weight in leaves.values()), F(0)) == 100,
            'wrong original atomic frontier or weight budget')
    require(set(descriptor['refused']) <= set(leaves), 'unknown refused atom')
    authorized = COMPLETION_STAGES.get(version, ())
    completion = bool(authorized)
    if completion:
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions']) == authorized,
                'unexpected authorized completion frontier for ' + version)
    if version == '1.23.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E13.2', F(8, 5)),),
                'Map 1.23 authorizes only E13.2 partial grade reassessment')
    if version == '1.25.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E10.2', F(4, 5)),),
                'Map 1.25 authorizes only E10.2 partial grade reassessment')
    if version == '1.26.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E08.2', F(8, 5)),),
                'Map 1.26 authorizes only E08.2 partial grade reassessment')
    if version == '1.27.0':
        require(tuple((row['route'], row['atom'], F(row['weight'])) for row in descriptor['decisions'])
                == (('adjoint_overlap', 'E15.2', F(4, 5)),),
                'Map 1.27 authorizes only E15.2 partial grade reassessment')
    accepted, used = set(), set()
    completion_reviews, completion_receipts = set(), set()
    for row in descriptor['decisions']:
        require(isinstance(row, dict) and set(row) == DECISION_KEYS | (COMPLETION_KEYS if completion else set()), 'invalid decision fields')
        atom, route = row['atom'], row['route']
        target = route, atom
        require(target not in accepted and route in ACTIVE and atom in leaves and atom not in descriptor['refused'],
                'duplicate, refused or ineligible decision: ' + repr(target))
        accepted.add(target)
        part, weight = leaves[atom]
        state = part['routes'][route]
        if completion:
            require((route, atom, weight) in authorized and weight == F(row['weight'])
                    and row['status'] == 'complete' and state['status'] == 'partial'
                    and F(row['prior_grade']) == api['grade_of'](state) == F(3, 4)
                    and F(row['grade']) == 1 and api['on_main'](state, held)
                    and all(k in state for k in api['GRADE_FIELDS'])
                    and state['grade_review']['evidence'], 'completion requires reviewed authorized partial 3/4: ' + atom)
            for key in ('hypothesis_checks', 'excluded_claims'):
                require(isinstance(row[key], list) and row[key] and all(_text(item) for item in row[key]),
                        'missing completion ' + key)
            require(_text(row['next_action']), 'missing completion next action')
        else:
            require(weight == F(row['weight']) and row['status'] == state['status'] == 'partial'
                    and F(row['prior_grade']) == api['grade_of'](state) == F(1, 2)
                    and F(row['grade']) == F(3, 4) and api['on_main'](state, held)
                    and not any(k in state for k in api['GRADE_FIELDS']),
                    'decision must raise one nonempty reviewed default partial, unchanged weight: ' + atom)
        require(_text(row['grade_basis']) and _text(row['reviewer']) and _text(row['review_sections'])
                and family(row['reviewer']) == family(row['reviewer_family'])
                and family(row['reviewer_family']) != family(row['author_family']),
                'missing grade basis or cross-family scientific review: ' + atom)
        rname = row['review']
        rsrc = held[ids[rname]]
        receipt = row['review_receipt']
        require(rsrc['kind'] == 'scope_review' and ids[rname] not in old_ids
                and isinstance(receipt, dict) and set(receipt) == {'id', 'commit', 'url'}
                and type(receipt['id']) is int and receipt['id'] > 0
                and receipt['commit'] == rsrc['commit']
                and receipt['url'] == ('https://github.com/' + ledger['repository'] + '/pull/'
                                       + str(rsrc['pull_request']) + '#pullrequestreview-' + str(receipt['id'])),
                'missing new exact cross-family scope receipt: ' + atom)
        _unique(row['proofs'], 'duplicate proof references: ' + atom)
        require(row['proofs'] and isinstance(row['proof_sections'], dict)
                and set(row['proof_sections']) == set(row['proofs'])
                and all(_text(x) for x in row['proof_sections'].values())
                and all(held[ids[name]]['kind'] == 'proof_note' for name in row['proofs']),
                'missing direct proof or proof sections: ' + atom)
        if completion:
            require(ids[rname] not in completion_reviews and receipt['id'] not in completion_receipts,
                    'completion requires a distinct scope receipt per atom')
            completion_reviews.add(ids[rname])
            completion_receipts.add(receipt['id'])
            if version == '1.24.0':
                supplied = {ids[name] for name in row['proofs']}
                prior_refs = {item['source'] for item in state['closure_evidence']}
                require(F10_REQUIRED_PROOFS <= supplied and F10_REQUIRED_PROOFS <= old_ids
                        and F10_REQUIRED_PROOFS.isdisjoint(prior_refs),
                        'Map 1.24 requires both exact new-to-F10 direct proof references')
            else:
                require(any(ids[name] not in old_ids for name in row['proofs']),
                        'completion requires a new direct proof')
        if version == '1.23.0':
            require(any(ids[name] not in old_ids for name in row['proofs']),
                    'Map 1.23 requires a new direct E13.2 proof')
        if version == '1.25.0':
            required_proof = '82e8d03d9615ad760c4da7bd52249b7753255c2b:n1/research/overlap_adjoint_20261205/overlap_field_equations_dec26.md'
            require(required_proof in {ids[name] for name in row['proofs']} and required_proof not in old_ids
                    and held[required_proof]['blob_sha'] == '03137729b0077af437f84542206828fbeeda1e5b',
                    'Map 1.25 requires the exact globally new direct E10.2 proof')
        if version == '1.26.0':
            # Provisional template: bind only after the corrected proof and
            # independent scope receipt are accepted on actual main.
            required_proof = 'be2ff5dd8e85d969dfbc1c4515bb3caec5cc2a75:n1/research/overlap_adjoint_20261205/overlap_complete_breaking_dec26.md'
            require(required_proof in {ids[name] for name in row['proofs']} and required_proof not in old_ids
                    and held[required_proof]['blob_sha'] == '5a929d45142dc5b2042a37236fb186f63c0bc7cb',
                    'Map 1.26 requires the exact globally new direct E08.2 proof')
        if version == '1.27.0':
            required_proof = '2e716081d464ba090563eb3f58d2389602e54cbc:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_dec26.md'
            require(required_proof in {ids[name] for name in row['proofs']} and required_proof not in old_ids
                    and held[required_proof]['blob_sha'] == '104952de812bf6e26c15c6c6e9cc9f2222f0ff49',
                    'Map 1.27 requires the exact globally new direct E15.2 proof')
            required_scope = '9d9fb2024cbf2871a7e2713158746772f06142cb:n1/research/overlap_adjoint_20261205/overlap_ward_numbers_exact_audit_dec26.md'
            require(ids[rname] == required_scope and rsrc['blob_sha'] == '658bfd36cfc0953c232cd3e34042e20db7547cdf'
                    and rsrc['pull_request'] == 941 and receipt['id'] == 6515458380,
                    'Map 1.27 requires the exact E15.2 rational-certificate scope receipt')
        used.update((rname, *row['proofs']))

        def ref(name, sections, scope):
            return {'source': ids[name], 'sections': sections, 'scope': scope}

        scope = ref(rname, row['review_sections'], 'Independent cross-family grade scope review for ' + atom)
        closure = [ref(name, row['proof_sections'][name],
                       'Proof support within the independently reviewed ' + atom + ' scope only')
                   for name in row['proofs']] + [scope]
        for item in closure:
            if not any(existing['source'] == item['source'] for existing in state['closure_evidence']):
                state['closure_evidence'].append(item)
        if completion:
            for key in (*api['GRADE_FIELDS'], 'partial_status_review'):
                state.pop(key, None)
            state.update(status='complete', closure_note=row['grade_basis'],
                         completion_status_review=ids[rname], remaining_condition='',
                         **{key: copy.deepcopy(row[key]) for key in COMPLETION_KEYS})
        else:
            state.update(grade=F(3, 4), grade_basis=row['grade_basis'],
                         grade_review={'reviewer': row['reviewer'], 'reviewer_family': row['reviewer_family'],
                                       'author_family': row['author_family'], 'evidence': [scope]})
        revision['proof_decisions'].append(dict(route=route, atom=atom, weight=weight,
                                               prior_grade=F(row['prior_grade']), grade=F(row['grade']), scope_review=ids[rname],
                                               review_receipt=copy.deepcopy(receipt), status=row['status'], prior_status='partial'))
    require(used == set(ids), 'unapproved or unused source registration')
    changes = api['spin_grade_changes'](old, ledger)
    require(len(changes) == len(accepted) and {(x['route'], x['atom']) for x in changes} == accepted
            and all(x['status'] == ('complete' if completion else 'partial')
                    and x['previous_status'] == 'partial' and x['grade'] == (F(1) if completion else F(3, 4))
                    and x['previous_grade'] == (F(3, 4) if completion else F(1, 2)) for x in changes),
            'unexpected grade or status change')
    return descriptor, pin_api, root, old, old_assessment, ledger, changes


def _finish(api, prepared, candidate):
    descriptor, pins, root, old, before, ledger, changes = prepared
    if not candidate:
        accepted = pins['verify_review'](descriptor, root=root)
        pins['verify_programs'](descriptor, accepted, root=root)
        blobs = accepted['blobs']
        for name, document in (('ledger.json', ledger), ('assessment.json', api['assess'](ledger))):
            require(blobs['n1/milestones/' + name] == api['git_blob']((api['exact_json'](document) + '\n').encode()),
                    'implementation receipt reviewed another pending ' + name)
        ledger['scoring_revision'].update(review_status='accepted', distinct_code_review='accepted',
                                          implementation_review=copy.deepcopy(accepted['record']))
    return ledger


def replay(api, version=FIRST_VERSION, candidate=False, receipt=True):
    """Build pending stage, or bind the exact independently reviewed candidate.

    Candidate mode intentionally does not consume a published implementation
    receipt. Normal mode cannot bypass the real receipt even with receipt=False.
    """
    require(candidate or receipt, 'bare replay requires explicit local candidate mode')
    return _finish(api, _pending(api, version), candidate)


def _coverage(api, ledger, *, main_only):
    """Compute maximum atomic credit independently of the aggregate renderer."""
    held = {s['id']: s for s in ledger['evidence']}
    total = F(0)
    for m in ledger['milestones']:
        for part, weight in api['atomic_entries'](m):
            best = F(0)
            for route, state in part['routes'].items():
                allowed = api['on_main'] if route in ACTIVE else api['historical_on_main']
                if not main_only or allowed(state, held):
                    best = max(best, api['grade_of'](state))
            total += weight * best
    return total


def validate(api, ledger, candidate=False):
    """Strict deterministic equality and arithmetic/grade conservation."""
    try:
        version = ledger['map_version']
        prepared = _pending(api, version)
        descriptor, _, _, old, before, _, changes = prepared
        expected = _finish(api, prepared, candidate)
        require(api['exact_json'](ledger) == api['exact_json'](expected),
                'unexpected change to pinned grade-transition replay')
        after = api['assess_graded'](ledger)
        completion = version in COMPLETION_STAGES
        deltas = {r: F(0) for r in before['route_scores']}
        for x in changes:
            deltas[x['route']] += x['weight'] * (x['grade'] - x['previous_grade'])
        for route, gain in deltas.items():
            require(after['route_scores'][route] == before['route_scores'][route] + gain
                    and after['main_only_route_scores'][route] == before['main_only_route_scores'][route] + gain,
                    'unexpected route score or main-only movement: ' + route)
            completed_gain = sum((x['weight'] for x in changes
                                  if x['route'] == route and x['status'] == 'complete'), F(0))
            require(after['route_credit_breakdown'][route]['completed_weight']
                    == before['route_credit_breakdown'][route]['completed_weight'] + completed_gain,
                    'unexpected completed weight movement: ' + route)
            n = sum(x['route'] == route for x in changes)
            shifts = (('3/4', -n), ('1', n)) if completion else (('1/2', -n), ('3/4', n))
            for key, expected_shift in shifts:
                require(after['grade_counts'][route][key] == before['grade_counts'][route][key] + expected_shift,
                        'unexpected route grade counts: ' + route)
        for main_only, key in ((False, 'cross_route_coverage'), (True, 'main_only_cross_route_coverage')):
            direct_old = _coverage(api, old, main_only=main_only)
            direct_new = _coverage(api, ledger, main_only=main_only)
            require(before[key] == direct_old and after[key] == direct_new
                    and F(0) <= direct_new - direct_old <= sum(deltas.values(), F(0)),
                    'wrong exact coverage increment: ' + key)
        expected_counts = {key: copy.deepcopy(before[key]) for key in ('status_counts', 'atomic_status_counts')}
        if completion:
            for counts in expected_counts.values():
                counts['adjoint_overlap']['partial'] -= len(COMPLETION_STAGES[version])
                counts['adjoint_overlap']['complete'] += len(COMPLETION_STAGES[version])
        require(after['status_counts'] == expected_counts['status_counts']
                and after['atomic_status_counts'] == expected_counts['atomic_status_counts']
                and after['atomic_gate_count'] == before['atomic_gate_count'] == 103
                and after['milestone_count'] == before['milestone_count'] == 75
                and after['total_points'] == before['total_points'] == 100
                and after['explicit_grade_count'] == before['explicit_grade_count'] + (-len(changes) if completion else len(changes)),
                'status, budget, or fractional grade count changed')
        require(after['assessment_state'] == ('proposed' if candidate else 'reviewed'),
                'candidate/publication state mismatch')
        return []
    except (KeyError, OSError, AttributeError, ValueError, TypeError, IndexError, StopIteration,
            ZeroDivisionError) as exc:
        return ['grade transition: ' + str(exc)]
