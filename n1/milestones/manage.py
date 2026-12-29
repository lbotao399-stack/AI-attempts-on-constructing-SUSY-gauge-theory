#!/usr/bin/env python3
"""Validate and render the N=1 SU(2) proof-obligation ledger.

This checks accounting, references, and document consistency, not mathematical
truth. It has no third-party dependencies and makes no network requests.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
import runpy
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATUS = {'complete', 'partial', 'open', 'blocked'}
GRADED_RULE = 'graded_v1'
GRADES = (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1))
DEFAULT_GRADE = {'complete': Fraction(1), 'partial': Fraction(1, 2), 'open': Fraction(0), 'blocked': Fraction(0)}
ALLOWED_GRADES = {'complete': {Fraction(1)}, 'partial': {Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)},
                  'open': {Fraction(0), Fraction(1, 4)}, 'blocked': {Fraction(0), Fraction(1, 4)}}
GRADE_FIELDS = ('grade', 'grade_basis', 'grade_review')
FROZEN_MAP_1_6_0_LEDGER_BLOB = '218e7780453dd525c106a1fb6db2398674290517'
# The only criterion-text exception of map 1.7.0: in these three conjunctions one
# whole-weight-only accounting sentence is replaced by graded wording. The legacy
# view restores the frozen sentence, so every other character is still checked.
GRADED_TEXT_REPLACEMENTS = {
    ('B08', 'credit_refinement_conjunction'): (
        'The complete atomic leaves earn their whole declared weights; no B08.2 or B08 parent credit is added.',
        'Each atomic leaf earns its declared weight times its grade; no B08.2 or B08 parent credit is added.'),
    ('B08.2', 'credit_conjunction'): (
        'The parent receives only its complete leaf weights and no separate credit;',
        'The parent receives only the graded credit of its leaves and no separate credit;'),
    ('B08.3', 'credit_conjunction'): (
        'Only complete leaf weights are summed, without extra parent credit.',
        'Leaf weights times grades are summed, without extra parent credit.'),
}


def exact_decimal(value):
    """Format an integer or terminating rational without binary floats."""
    if type(value) is int:
        return str(value)
    if not isinstance(value, Fraction):
        raise TypeError('Scores must be integers or exact fractions.')
    denominator = value.denominator
    twos = fives = 0
    while denominator % 2 == 0:
        twos += 1
        denominator //= 2
    while denominator % 5 == 0:
        fives += 1
        denominator //= 5
    if denominator != 1:
        raise ValueError('Credit divisors must admit an exact finite decimal.')
    places = max(twos, fives)
    scale = 10 ** places
    scaled = abs(value.numerator) * (scale // value.denominator)
    sign = '-' if value < 0 else ''
    if not places:
        return sign + str(scaled)
    whole, tail = divmod(scaled, scale)
    return sign + str(whole) + '.' + str(tail).zfill(places).rstrip('0')


def exact_json(value, indent=2):
    """Serialize rational score tokens exactly; no float conversion occurs."""
    def encode(item, level):
        if isinstance(item, Fraction):
            return exact_decimal(item)
        if type(item) is float:
            raise TypeError('Binary floating-point values are not score inputs.')
        if isinstance(item, dict):
            pairs = [(json.dumps(str(key), ensure_ascii=False), child)
                     for key, child in item.items()]
            if not pairs:
                return '{}'
            if indent is None:
                return '{' + ', '.join(key + ': ' + encode(child, level + 1)
                                      for key, child in pairs) + '}'
            pad = ' ' * indent * (level + 1)
            return '{\n' + ',\n'.join(pad + key + ': ' + encode(child, level + 1)
                                      for key, child in pairs) + '\n' + ' ' * indent * level + '}'
        if isinstance(item, (list, tuple)):
            if not item:
                return '[]'
            if indent is None:
                return '[' + ', '.join(encode(child, level + 1) for child in item) + ']'
            pad = ' ' * indent * (level + 1)
            return '[\n' + ',\n'.join(pad + encode(child, level + 1)
                                       for child in item) + '\n' + ' ' * indent * level + ']'
        return json.dumps(item, ensure_ascii=False, allow_nan=False)
    return encode(value, 0)


def part_entries(parent):
    """Visit every declared part; each local divisor expresses point weights."""
    entries = []
    for part in parent.get('credit_parts', []):
        entries.append((part, Fraction(part['credit_units'], parent['credit_divisor'])))
        entries.extend(part_entries(part))
    return entries


def atomic_entries(milestone):
    if 'credit_parts' in milestone:
        return [(part, weight) for part, weight in part_entries(milestone)
                if 'credit_parts' not in part]
    return [(milestone, Fraction(milestone['weight']))]


def is_graded(ledger):
    scoring = ledger.get('scoring')
    return isinstance(scoring, dict) and scoring.get('rule') == GRADED_RULE


def grade_of(state):
    """Explicit grade, or the default grade of the record's status."""
    if 'grade' in state:
        return Fraction(state['grade'])
    return DEFAULT_GRADE[state['status']]


def grade_label(value):
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else f'{value.numerator}/{value.denominator}'


def historical_on_main(state, sources):
    # Maps through 1.10 counted a credited record with no references.
    return all(sources[ref['source']]['availability'] == 'assessed_main'
               for ref in state['closure_evidence'])


def on_main(state, sources):
    return bool(state['closure_evidence']) and historical_on_main(state, sources)


def route_credit(milestone, route, sources, main_only=False, graded=False, *, frozen_availability=False):
    """Whole weight of complete atoms, or weight times grade under graded_v1."""
    total = Fraction(0)
    for part, weight in atomic_entries(milestone):
        state = part['routes'][route]
        factor = grade_of(state) if graded else Fraction(int(state['status'] == 'complete'))
        available = historical_on_main if frozen_availability else on_main
        if factor and (not main_only or available(state, sources)):
            total += weight * factor
    return total


def legacy_view(ledger):
    """Map 1.6.0 view of a graded ledger: legacy scoring, completion audit, no grades."""
    view = copy.deepcopy(ledger)
    view['map_version'] = '1.6.0'
    view['scoring'] = view['scoring']['legacy_map_1_6_0']
    revision = view['scoring_revision']
    while 'prior_graded_revision' in revision:
        revision = revision['prior_graded_revision']
    view['scoring_revision'] = revision['completion_audit']
    def strip(record):
        for state in record.get('routes', {}).values():
            for field in GRADE_FIELDS:
                state.pop(field, None)
        for field in ('credit_conjunction', 'credit_refinement_conjunction'):
            legacy, graded = GRADED_TEXT_REPLACEMENTS.get((record.get('id'), field), (None, None))
            if graded and isinstance(record.get(field), str) and record[field].count(graded) == 1:
                record[field] = record[field].replace(graded, legacy)
        for part in record.get('credit_parts', []):
            strip(part)
    for milestone in view['milestones']:
        strip(milestone)
    return view


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def rational_record(value):
    value = Fraction(value)
    return {'numerator': value.numerator, 'denominator': value.denominator}


def post_revision_updates(ledger):
    """Copy only later proof updates; the accepted refinement is already counted."""
    if is_graded(ledger):
        ledger = legacy_view(ledger)
    revision = ledger.get('scoring_revision', {})
    anchor_fields = [name for name in ('accepted_proof_commit', 'accepted_revision_commit')
                     if name in revision]
    if not anchor_fields:
        if ledger.get('map_version') in {'1.4.0', '1.5.0', '1.6.0'} and revision.get('review_status') == 'accepted':
            raise ValueError('Post-revision assessment updates: accepted map ' + ledger['map_version']
                             + ' requires its revision anchor.')
        return None  # Historical assessments retain their original schema.
    if len(anchor_fields) != 1:
        raise ValueError('Post-revision assessment updates: exactly one accepted anchor is required.')

    def require(condition, message):
        if not condition:
            raise ValueError('Post-revision assessment updates: ' + message)

    def commit(value, where):
        require(isinstance(value, str) and re.fullmatch(r'[0-9a-f]{40}', value),
                where + ' must be a full lowercase commit SHA.')

    routes = {route['id'] for route in ledger['routes']}
    def deltas(value, where):
        require(isinstance(value, dict) and set(value) == routes, where + ': routes disagree.')
        result = {}
        for route, record in value.items():
            require(isinstance(record, dict) and set(record) == {'numerator', 'denominator'},
                    where + ': expected exact rational records.')
            require(type(record['numerator']) is int and record['numerator'] >= 0
                    and type(record['denominator']) is int and record['denominator'] > 0,
                    where + ': invalid rational numerator or denominator.')
            result[route] = Fraction(record['numerator'], record['denominator'])
            exact_decimal(result[route])
        return result

    anchor = revision[anchor_fields[0]]
    commit(anchor, anchor_fields[0])
    history = ledger.get('assessment_updates')
    require(isinstance(history, list), 'missing ledger update history.')
    matches = [index for index, update in enumerate(history)
               if isinstance(update, dict) and update.get('commit') == anchor]
    require(len(matches) == 1, 'accepted proof must occur exactly once in the history.')
    anchor_index = matches[0]
    require(deltas(history[anchor_index].get('route_point_deltas_rational'), 'anchor deltas')
            == deltas(revision.get('new_mathematical_score_increment_rational'), 'historical increment'),
            'accepted proof delta disagrees with the historical refinement increment.')
    if anchor_fields[0] == 'accepted_revision_commit':
        require(all(value == 0 for value in deltas(
                    revision.get('new_mathematical_score_increment_rational'), 'revision proof increment').values()),
                'an accounting revision anchor must not claim a new proof increment.')
        require(deltas(history[anchor_index].get('accounting_only_point_deltas_rational'), 'anchor accounting')
                == deltas(revision.get('accounting_only_score_increment_rational'), 'revision accounting'),
                'accounting revision delta disagrees with its recorded baseline change.')
    atoms = {route + ':' + part['id']: (part['routes'][route]['status'], weight)
             for milestone in ledger['milestones'] for part, weight in atomic_entries(milestone)
             for route in routes}
    evidence_commits = {source['commit'] for source in ledger['evidence']}
    seen_commits = {update.get('commit') for update in history[:anchor_index + 1]}
    def historical_atom(identifier):
        # Map 1.2 used atom/route; later records use route:atom. Neither spelling
        # may make an already credited gate eligible for a second award.
        require(isinstance(identifier, str), 'invalid historical atomic identifier.')
        modern = re.fullmatch(r'([a-z][a-z0-9_]*):([A-F][0-9]{2}(?:\.[1-9][0-9]*)*)', identifier)
        legacy = re.fullmatch(r'([A-F][0-9]{2}(?:\.[1-9][0-9]*)*)/([a-z][a-z0-9_]*)', identifier)
        require(bool(modern) != bool(legacy), 'invalid or ambiguous historical atomic identifier: ' + identifier)
        route, atom = modern.groups() if modern else tuple(reversed(legacy.groups()))
        require(route in routes, 'unknown historical atomic route: ' + route)
        return route + ':' + atom
    seen_atoms = set()
    for update in history[:anchor_index + 1]:
        historical_atoms = update.get('completed_route_atoms', [])
        require(isinstance(historical_atoms, list), 'historical completed_route_atoms must be a list.')
        seen_atoms.update(historical_atom(atom) for atom in historical_atoms)
    if anchor_fields[0] == 'accepted_revision_commit' or ledger['map_version'] == '1.5.0':
        baseline_atoms = revision.get('baseline_completed_route_atoms')
        require(isinstance(baseline_atoms, list), 'accounting revision needs the credited baseline atoms.')
        canonical_atoms = [historical_atom(atom) for atom in baseline_atoms]
        require(len(canonical_atoms) == len(set(canonical_atoms)), 'duplicate credited baseline atom.')
        require(all(atom in atoms and atoms[atom][0] == 'complete' for atom in canonical_atoms),
                'unknown or incomplete credited baseline atom.')
        seen_atoms.update(canonical_atoms)
    if ledger['map_version'] == '1.6.0':
        require(anchor_fields == ['accepted_revision_commit'],
                'map 1.6.0 requires its route-registration anchor.')
        require(anchor in evidence_commits, 'route-registration anchor has no pinned scope review.')
        baseline_credit = {route: Fraction(0) for route in routes}
        for atom in canonical_atoms:
            baseline_credit[atom.split(':', 1)[0]] += atoms[atom][1]
        require(baseline_credit == deltas(revision.get('no_new_proof_route_scores_rational'), 'route baseline'),
                'credited baseline atoms disagree with the independently assessed route baseline.')
    if ledger['map_version'] == '1.5.0':
        require(anchor_fields == ['accepted_proof_commit'], 'map 1.5.0 requires its new-proof anchor.')
        require(anchor in evidence_commits, 'accepted proof commit has no pinned ledger evidence.')
        anchor_accounting = deltas(history[anchor_index].get('accounting_only_point_deltas_rational'),
                                   'accepted proof accounting')
        require(anchor_accounting == deltas(revision.get('accounting_only_score_increment_rational'),
                                            'revision accounting')
                and all(value == 0 for value in anchor_accounting.values()),
                'map 1.5.0 accepted proof anchor must have zero accounting-only increment.')
        accepted_atoms = revision.get('accepted_proof_route_atoms')
        require(isinstance(accepted_atoms, list), 'map 1.5.0 needs accepted proof atoms.')
        accepted_atoms = [historical_atom(atom) for atom in accepted_atoms]
        require(len(accepted_atoms) == len(set(accepted_atoms)), 'duplicate accepted proof atom.')
        require(accepted_atoms == [historical_atom(atom) for atom in
                                  history[anchor_index].get('completed_route_atoms', [])],
                'accepted proof atoms disagree with the anchored update.')
        require(not set(accepted_atoms).intersection(canonical_atoms),
                'accepted proof repeats a credited baseline atom.')
        baseline_credit = {route: Fraction(0) for route in routes}
        proof_credit = dict(baseline_credit)
        for atom in canonical_atoms:
            baseline_credit[atom.split(':', 1)[0]] += atoms[atom][1]
        for atom in accepted_atoms:
            require(atom in atoms and atoms[atom][0] == 'complete',
                    'unknown or incomplete accepted proof atom.')
            proof_credit[atom.split(':', 1)[0]] += atoms[atom][1]
        require(baseline_credit == deltas(revision.get('no_new_proof_route_scores_rational'), 'baseline credit'),
                'credited baseline atoms disagree with the exact old-evidence baseline.')
        require(proof_credit == deltas(revision.get('new_mathematical_score_increment_rational'), 'new proof credit'),
                'accepted proof atoms disagree with the exact new-proof increment.')
    compact = []
    required = ('commit', 'previous_assessment', 'change_type', 'route_point_deltas_rational',
                'accounting_only_point_deltas_rational', 'completed_route_atoms')
    for update in history[anchor_index + 1:]:
        require(isinstance(update, dict) and all(name in update for name in required),
                'later update is missing provenance or exact accounting metadata.')
        commit(update['commit'], 'update.commit')
        commit(update['previous_assessment'], 'update.previous_assessment')
        require(update['commit'] not in seen_commits, 'duplicate or previously counted proof commit.')
        require(update['commit'] in evidence_commits, 'proof commit has no pinned ledger evidence.')
        require(update['commit'] != update['previous_assessment'], 'proof and previous assessment must differ.')
        seen_commits.add(update['commit'])
        require(isinstance(update['change_type'], str) and update['change_type'].strip(),
                'change_type must be nonempty text.')
        point_deltas = deltas(update['route_point_deltas_rational'], 'proof deltas')
        accounting = deltas(update['accounting_only_point_deltas_rational'], 'accounting deltas')
        require(all(value == 0 for value in accounting.values()),
                'unchanged-map accounting increments must be zero.')
        completed = update['completed_route_atoms']
        require(isinstance(completed, list) and all(isinstance(atom, str) for atom in completed),
                'completed_route_atoms must be a list of route:atom identifiers.')
        earned = {route: Fraction(0) for route in routes}
        for atom in completed:
            require(atom in atoms and atoms[atom][0] == 'complete', 'unknown or incomplete atomic gate: ' + atom)
            require(atom not in seen_atoms, 'duplicate or previously counted atomic gate: ' + atom)
            seen_atoms.add(atom)
            earned[atom.split(':', 1)[0]] += atoms[atom][1]
        require(earned == point_deltas, 'proof deltas disagree with the unchanged atomic weights.')
        record = {name: update[name] for name in required}
        if 'previous_current_pr_evidence' in update:
            prior = update['previous_current_pr_evidence']
            require(isinstance(prior, dict) and type(prior.get('pull_request')) is int
                    and prior['pull_request'] > 0, 'invalid previous pull-request provenance.')
            commit(prior.get('commit'), 'previous_current_pr_evidence.commit')
            require(prior['commit'] != update['commit'], 'previous pull-request proof cannot be the new proof.')
            if 'state_at_assessment' in prior:
                require(prior['state_at_assessment'] in {'open', 'closed', 'merged'},
                        'invalid previous pull-request state.')
            record['previous_current_pr_evidence'] = dict(prior)
        compact.append(record)
    # Return independent records; assessment rendering must not mutate history.
    return json.loads(exact_json(compact))


def validate_overlap_route_revision(ledger):
    """Check map 1.6's preserved obligations and independently assessed baseline.

    This checks provenance/accounting, not the truth of the referenced proofs.
    Later new proofs still pass the unchanged post_revision_updates gate.
    """
    errors = []
    prefix = 'Map 1.6.0 route addition: '
    def require(condition, message):
        if not condition:
            errors.append(prefix + message)
    try:
        raw = (HERE / 'history/map_1_5_0/ledger.json').read_bytes()
        blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
        require(blob == '054ebaff99a26dfeb422657887209afeaa043915',
                'frozen previous ledger bytes differ from the reviewed input.')
        previous = json.loads(raw, parse_float=Fraction)
        previous_ids = [route['id'] for route in previous['routes']]
        current_ids = [route['id'] for route in ledger['routes']]
        revision = ledger['scoring_revision']
        require(current_ids == previous_ids + ['adjoint_overlap'],
                'the only route addition must be adjoint_overlap.')
        require(ledger['routes'][:len(previous_ids)] == previous['routes'],
                'previous route definitions changed.')
        require(ledger['categories'] == previous['categories'], 'category budgets or definitions changed.')
        require(revision.get('added_routes') == ['adjoint_overlap']
                and revision.get('previously_unassessed_routes') == ['adjoint_overlap'],
                'declare the newly assessed route without inventing a previous zero score.')
        require(set(revision['previous_route_scores_rational']) == set(previous_ids)
                and set(revision['original_route_scores']) == set(previous_ids),
                'historical score records must retain exactly their original route domain.')
        require(ledger['assessment_updates'][:len(previous['assessment_updates'])]
                == previous['assessment_updates'], 'previous proof-update history changed.')
        require(ledger['evidence'][:len(previous['evidence'])] == previous['evidence'],
                'previous immutable evidence records changed.')
        require(ledger['scoring_revision_history'] == previous['scoring_revision_history']
                + [previous['scoring_revision']], 'previous accepted revision history changed.')
        old_scores = assess(previous)['route_scores']
        require(revision['previous_route_scores_rational'] == {
                    route: rational_record(old_scores[route]) for route in previous_ids},
                'previous exact scores differ from the frozen assessment.')
        require(revision['no_new_proof_route_scores_rational'] == {
                    **{route: rational_record(old_scores[route]) for route in previous_ids},
                    'adjoint_overlap': rational_record(10)},
                'the frozen independent old-evidence baseline is exactly ten.')
        require(all(Fraction(value['numerator'], value['denominator']) == 0
                    for value in revision['new_mathematical_score_increment_rational'].values()),
                'route registration itself cannot claim new mathematical credit.')
        old_milestones = {m['id']: m for m in previous['milestones']}
        require([m['id'] for m in ledger['milestones']] == list(old_milestones),
                'stable milestone identifiers changed.')
        fields = ('id', 'category', 'title', 'weight', 'acceptance', 'dependencies',
                  'credit_units', 'credit_divisor', 'credit_conjunction', 'credit_refinement_conjunction',
                  'common_witness_rule', 'scope_boundary', 'depends_on_parts')
        def compare(old, current):
            for field in fields:
                require(current.get(field) == old.get(field), old['id'] + ': changed ' + field + '.')
            if 'route_acceptance' in old:
                require({route: current['route_acceptance'].get(route) for route in previous_ids}
                        == old['route_acceptance'], old['id'] + ': old route acceptance changed.')
                require(current['route_acceptance'].get('adjoint_overlap') == old['acceptance'],
                        old['id'] + ': overlap must retain every unchanged common clause.')
            old_parts, new_parts = old.get('credit_parts', []), current.get('credit_parts', [])
            require([p['id'] for p in old_parts] == [p['id'] for p in new_parts],
                    old['id'] + ': the atomic refinement tree changed.')
            for left, right in zip(old_parts, new_parts):
                compare(left, right)
        for milestone in ledger['milestones']:
            compare(old_milestones[milestone['id']], milestone)
        kinds = {source['id']: source['kind'] for source in ledger['evidence']}
        for milestone in ledger['milestones']:
            for atom, _ in atomic_entries(milestone):
                state = atom['routes']['adjoint_overlap']
                if state['status'] == 'complete':
                    supplied = {kinds.get(ref['source']) for ref in state['closure_evidence']}
                    require({'proof_note', 'scope_review'} <= supplied and state.get('hypothesis_checks'),
                            atom['id'] + ': overlap credit needs proof, distinct review and actual hypotheses.')
    except (OSError, KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        errors.append(prefix + 'invalid frozen-baseline metadata: ' + str(exc))
    return errors


def validate(ledger, *, candidate=False):
    version = ledger.get('map_version')
    if is_incremental_grade_map(version):
        return validate_incremental_grade(ledger, candidate=candidate)
    # An unregistered successor must never fall through to historical validation.
    if is_successor_version(version):
        return ['Unregistered grade-transition map: ' + version]
    if ledger.get('map_version') == '1.13.0':
        return validate_overlap_grade(ledger, candidate=candidate)
    if ledger.get('map_version') == '1.12.0':
        return validate_overlap_spin(ledger, candidate=candidate)
    if ledger.get('map_version') == '1.11.0':
        return validate_spectral_sources(ledger)
    if ledger.get('map_version') == '1.10.0':
        return validate_ordered_ward(ledger)
    if ledger.get('map_version') == '1.9.0':
        return validate_local_products(ledger)
    if ledger.get('map_version') == '1.8.0':
        return validate_physical(ledger)
    if is_graded(ledger):
        return validate_graded(ledger)
    errors = []
    routes = [r['id'] for r in ledger['routes']]
    groups = {g['id']: g for g in ledger['categories']}
    milestones = ledger['milestones']
    ids = [m['id'] for m in milestones]
    sources = {s['id']: s for s in ledger['evidence']}
    if len(routes) != len(set(routes)):
        errors.append('Duplicate route identifier.')
    if len(ids) != len(set(ids)):
        errors.append('Duplicate milestone identifier.')
    if len(sources) != len(ledger['evidence']):
        errors.append('Duplicate evidence identifier.')
    if len(groups) != len(ledger['categories']):
        errors.append('Duplicate category identifier.')
    if sum(g['weight'] for g in groups.values()) != 100:
        errors.append('Category weights must total exactly 100.')
    if ledger['scoring']['total'] != 100:
        errors.append('The declared target must be 100.')
    totals = Counter()
    schema = ledger.get('schema_version')
    if schema not in (1, 2):
        errors.append('Supported ledger schema versions are 1 and 2.')
    part_ids = set()

    def references(items, owner):
        for ref in items:
            if ref['source'] not in sources:
                errors.append(f'{owner}: unknown source {ref["source"]}.')

    def validate_part(part, parent):
        owner = part.get('id', '')
        if not re.fullmatch(re.escape(parent['id']) + r'\.[1-9][0-9]*', owner):
            errors.append(f'{parent["id"]}: invalid part identifier {owner}.')
        if owner in part_ids:
            errors.append(f'{owner}: duplicate part identifier.')
        part_ids.add(owner)
        if type(part.get('credit_units')) is not int or part['credit_units'] <= 0:
            errors.append(f'{owner}: credit_units must be a positive integer.')
        for field in ('title', 'scope_boundary'):
            if not isinstance(part.get(field), str) or not part[field].strip():
                errors.append(f'{owner}: missing {field}.')
        if not part.get('acceptance') or any(not x.strip() for x in part['acceptance']):
            errors.append(f'{owner}: missing acceptance statement.')
        if set(part.get('route_acceptance', {})) != set(routes):
            errors.append(f'{owner}: route acceptance differs from route registry.')
        elif any(not part['route_acceptance'][r] for r in routes):
            errors.append(f'{owner}: empty route acceptance.')
        if set(part.get('routes', {})) != set(routes):
            errors.append(f'{owner}: route coverage differs from route registry.')
        references(part.get('evidence', []), owner)
        for route, state in part.get('routes', {}).items():
            name = f'{owner}/{route}'
            if state.get('status') not in STATUS:
                errors.append(f'{name}: invalid status.')
            refs = state.get('closure_evidence', [])
            references(refs, name)
            for field in ('closure_note', 'next_action'):
                if not state.get(field, '').strip():
                    errors.append(f'{name}: missing {field}.')
            if state.get('status') == 'complete':
                kinds = {sources.get(ref['source'], {}).get('kind') for ref in refs}
                if 'proof_note' not in kinds or 'scope_review' not in kinds:
                    errors.append(f'{name}: a complete part needs pinned proof and scope-review evidence.')
                if not state.get('hypothesis_checks'):
                    errors.append(f'{name}: a complete part needs scoped hypothesis checks.')
            elif not state.get('remaining_condition', '').strip():
                errors.append(f'{name}: incomplete status needs a remaining condition.')

    def declared_part_ids(parent):
        if not isinstance(parent.get('credit_parts'), list):
            return set()
        found = set()
        for part in parent['credit_parts']:
            if isinstance(part, dict):
                found.add(part.get('id'))
                found.update(declared_part_ids(part))
        return found

    def validate_refinement(parent, parent_weight, known_parts):
        owner = parent['id']
        has_parts = 'credit_parts' in parent
        if has_parts != ('credit_divisor' in parent):
            errors.append(f'{owner}: credit_parts and credit_divisor must occur together.')
        if not has_parts:
            return
        if schema != 2:
            errors.append(f'{owner}: nested credit requires schema 2.')
        if '.' in owner and ledger['map_version'] not in {'1.2.0', '1.3.0', '1.4.0', '1.5.0', '1.6.0'}:
            errors.append(f'{owner}: recursively refined parts require map 1.2.0 through 1.6.0.')
        divisor = parent.get('credit_divisor')
        valid_divisor = type(divisor) is int and divisor > 0
        if not valid_divisor:
            errors.append(f'{owner}: credit_divisor must be a positive integer.')
        else:
            try:
                exact_decimal(Fraction(1, divisor))
            except ValueError as exc:
                errors.append(f'{owner}: {exc}')
        parts = parent['credit_parts']
        if not isinstance(parts, list) or not parts or any(not isinstance(p, dict) for p in parts):
            errors.append(f'{owner}: credit_parts must be a nonempty list of objects.')
            return
        for part in parts:
            validate_part(part, parent)
        units = [part.get('credit_units') for part in parts]
        if valid_divisor and parent_weight is not None and all(type(unit) is int for unit in units):
            if Fraction(sum(units), divisor) != parent_weight:
                errors.append(f'{owner}: part weights do not sum to the unchanged parent weight.')
        for part in parts:
            deps = part.get('depends_on_parts', [])
            if len(deps) != len(set(deps)) or any(dep not in known_parts or dep == part['id'] for dep in deps):
                errors.append(f'{part["id"]}: invalid part dependency.')
            weight = (Fraction(part['credit_units'], divisor)
                      if valid_divisor and type(part.get('credit_units')) is int else None)
            validate_refinement(part, weight, known_parts)
        if not parent.get('credit_conjunction', '').strip():
            errors.append(f'{owner}: the original-criterion conjunction must be stated.')
        for route in routes:
            states = [part.get('routes', {}).get(route, {}).get('status') for part in parts]
            if (all(status == 'complete' for status in states)
                    != (parent['routes'].get(route, {}).get('status') == 'complete')):
                errors.append(f'{owner}/{route}: all parts and full parent closure must agree.')

    for m in milestones:
        mid = m['id']
        if not re.fullmatch(r'[A-F][0-9]{2}', mid):
            errors.append(f'Invalid milestone identifier: {mid}.')
        if m['category'] not in groups or m['category'] != mid[0]:
            errors.append(f'{mid}: invalid category.')
        if type(m['weight']) is not int or m['weight'] <= 0:
            errors.append(f'{mid}: weight must be a positive integer.')
        else:
            totals[m['category']] += m['weight']
        if not m['acceptance'] or any(not x.strip() for x in m['acceptance']):
            errors.append(f'{mid}: missing acceptance statement.')
        for field in ('title', 'current_gap', 'next_action', 'difficulty'):
            if not m.get(field, '').strip():
                errors.append(f'{mid}: missing {field}.')
        if set(m['routes']) != set(routes):
            errors.append(f'{mid}: route coverage differs from route registry.')
        if len(m['dependencies']) != len(set(m['dependencies'])):
            errors.append(f'{mid}: repeated dependency.')
        for dep in m['dependencies']:
            if dep not in ids or dep == mid:
                errors.append(f'{mid}: invalid dependency {dep}.')
        references(m['evidence'], mid)
        parent_weight = Fraction(m['weight']) if type(m['weight']) is int else None
        validate_refinement(m, parent_weight, declared_part_ids(m))
        for route, state in m['routes'].items():
            owner = f'{mid}/{route}'
            if state['status'] not in STATUS:
                errors.append(f'{owner}: invalid status.')
            references(state['closure_evidence'], owner)
            if not state['closure_note'].strip():
                errors.append(f'{owner}: missing scope/closure explanation.')
            if not state.get('next_action', '').strip():
                errors.append(f'{owner}: missing route-specific next action.')
            if state['status'] == 'complete':
                refs = state['closure_evidence']
                if not refs or not any(sources.get(x['source'], {}).get('kind') == 'proof_note' for x in refs):
                    errors.append(f'{owner}: complete requires a scoped proof note, not only a finite certificate.')
            elif not state.get('remaining_condition', '').strip():
                errors.append(f'{owner}: incomplete status needs a remaining condition.')

    if sum(totals.values()) != 100:
        errors.append(f'Milestone weights total {sum(totals.values())}, not 100.')
    for gid, group in groups.items():
        if totals[gid] != group['weight']:
            errors.append(f'{gid}: milestone weights {totals[gid]} differ from budget {group["weight"]}.')
    for src in sources.values():
        for field in ('commit', 'blob_sha'):
            if not re.fullmatch(r'[0-9a-f]{40}', src[field]):
                errors.append(f'{src["path"]}: invalid pinned {field}.')
        expected = f'https://github.com/{ledger["repository"]}/blob/{src["commit"]}/{src["path"]}'
        if src['url'] != expected or src['id'] != src['commit'] + ':' + src['path']:
            errors.append(f'{src["path"]}: inconsistent immutable evidence link.')
        if src['availability'] not in {'assessed_main', 'open_pull_request'}:
            errors.append(f'{src["path"]}: unsupported availability.')
        if src['availability'] == 'assessed_main' and src['commit'] not in ledger['main_evidence_commits']:
            errors.append(f'{src["path"]}: wrong assessed-main pin.')
        if src['availability'] == 'open_pull_request' and not src['pull_request']:
            errors.append(f'{src["path"]}: missing pull-request identification.')

    if schema == 2:
        revision = ledger.get('scoring_revision', {})
        if (revision.get('from_map_version'), ledger['map_version']) not in {
                ('1.0.0', '1.1.0'), ('1.1.0', '1.2.0'), ('1.2.0', '1.3.0'), ('1.3.0', '1.4.0'),
                ('1.4.0', '1.5.0'), ('1.5.0', '1.6.0'), ('1.6.0', '1.7.0')}:
            errors.append('Schema 2 supports the declared map 1.1.0 through 1.6.0 revisions.')
        if ledger['map_version'] == '1.7.0':
            errors.append('Map 1.7.0 requires scoring.rule ' + GRADED_RULE + '.')
        if revision.get('to_map_version') != ledger['map_version']:
            errors.append('The scoring revision must name the current target map.')
        if revision.get('review_status') not in {'pending', 'accepted'}:
            errors.append('The scoring revision needs an explicit review status.')
        review_refs = revision.get('review_evidence', [])
        references(review_refs, 'scoring_revision')
        if revision.get('review_status') == 'accepted' and not any(
                sources.get(ref['source'], {}).get('kind') == 'scope_review' for ref in review_refs):
            errors.append('An accepted scoring revision needs a pinned distinct scope review.')
        if not revision.get('accounting_change_reason', '').strip():
            errors.append('The revision must distinguish revised accounting from new science.')
        if ledger['map_version'] in {'1.4.0', '1.5.0', '1.6.0'}:
            if ledger['map_version'] == '1.4.0' and revision.get('review_status') == 'accepted' and (
                    'accepted_revision_commit' not in revision or 'accepted_proof_commit' in revision):
                errors.append('Accepted map 1.4.0 requires exactly its accounting-revision anchor.')
            if ledger['map_version'] == '1.5.0' and revision.get('review_status') == 'accepted' and (
                    'accepted_proof_commit' not in revision or 'accepted_revision_commit' in revision):
                errors.append('Accepted map 1.5.0 requires exactly its new-proof anchor.')
            if ledger['map_version'] == '1.6.0' and revision.get('review_status') == 'accepted' and (
                    'accepted_revision_commit' not in revision or 'accepted_proof_commit' in revision):
                errors.append('Accepted map 1.6.0 requires exactly its route-registration anchor.')
            try:
                for route in routes:
                    def value(record):
                        return Fraction(record['numerator'], record['denominator'])
                    prior = (Fraction(0) if ledger['map_version'] == '1.6.0'
                             and route in revision.get('previously_unassessed_routes', [])
                             else value(revision['previous_route_scores_rational'][route]))
                    accounting = value(revision['accounting_only_score_increment_rational'][route])
                    baseline = value(revision['no_new_proof_route_scores_rational'][route])
                    declared = value(revision['revised_accounting_baseline_rational'][route])
                    if prior + accounting != baseline or declared != baseline:
                        errors.append('Map ' + ledger['map_version'] + ' accounting-only baseline disagrees with ' + route + '.')
                    if ledger['map_version'] == '1.5.0' and accounting != 0:
                        errors.append('Map 1.5.0 supplier subdivision cannot award accounting-only credit.')
            except (KeyError, TypeError, ValueError, ZeroDivisionError):
                errors.append('Map ' + ledger['map_version'] + ' needs valid exact prior, accounting and baseline records.')
        if ledger['map_version'] == '1.6.0':
            errors.extend(validate_overlap_route_revision(ledger))
        if not errors:
            try:
                updates = post_revision_updates(ledger)
                if updates is not None:
                    for route in routes:
                        def value(record):
                            return Fraction(record['numerator'], record['denominator'])
                        historical = value(revision['no_new_proof_route_scores_rational'][route]) + value(
                            revision['new_mathematical_score_increment_rational'][route])
                        later = sum((value(update['route_point_deltas_rational'][route])
                                     for update in updates), Fraction(0))
                        current = sum((route_credit(m, route, sources) for m in milestones), Fraction(0))
                        if historical + later != current:
                            errors.append('Historical refinement plus post-revision proof updates disagrees with ' + route + '.')
            except (KeyError, TypeError, ValueError) as error:
                errors.append(str(error))

    def stray_grades(record):
        for route, state in record.get('routes', {}).items():
            if isinstance(state, dict) and any(field in state for field in GRADE_FIELDS):
                errors.append(f'{record.get("id")}/{route}: grade fields require scoring.rule {GRADED_RULE}.')
        for part in record.get('credit_parts', []) if isinstance(record.get('credit_parts'), list) else []:
            if isinstance(part, dict):
                stray_grades(part)
    for m in milestones:
        stray_grades(m)

    # Dependencies describe the declared proof architecture, so a cycle must
    # be resolved explicitly rather than hidden by a favorable point total.
    graph = {m['id']: list(m['dependencies']) + [part.get('id', '')
             for part in m.get('credit_parts', []) if isinstance(part, dict)]
             for m in milestones}
    def add_part_dependencies(parent):
        if isinstance(parent.get('credit_parts'), list):
            for part in parent['credit_parts']:
                if isinstance(part, dict):
                    graph[part.get('id', '')] = list(part.get('depends_on_parts', [])) + [
                        child.get('id', '') for child in part.get('credit_parts', [])
                        if isinstance(child, dict)]
                    add_part_dependencies(part)
    for m in milestones:
        add_part_dependencies(m)
    visiting, visited = set(), set()
    def visit(mid, trail):
        if mid in visiting:
            errors.append('Dependency cycle: ' + ' -> '.join(trail + [mid]))
            return
        if mid in visited or mid not in graph:
            return
        visiting.add(mid)
        for dep in graph[mid]:
            visit(dep, trail + [mid])
        visiting.remove(mid)
        visited.add(mid)
    for mid in graph:
        visit(mid, [])
    for task in ledger['priority_queue']:
        if task['milestone'] not in ids or task['route'] not in routes:
            errors.append('Invalid work-queue entry.')
    for guard in ledger['unscored_guardrails']:
        references(guard['evidence'], guard['id'])
        for mid in guard['related_milestones']:
            if mid not in ids:
                errors.append(f'{guard["id"]}: unknown related milestone {mid}.')
    return errors


def publication_atoms(ledger, frozen):
    """Locate republished completions with no change to a scientific status.

    The existing reassessment rows account for all changes of status.
    Each remaining main-only change must preserve the migration proof bytes.
    """
    record = ledger['main_publication']
    commit = record['commit']
    sources = {s['id']: s for s in ledger['evidence']}
    old = {s['id']: s for s in frozen['evidence']}
    before = {part['id']: part for milestone in frozen['milestones']
              for part, _ in atomic_entries(milestone)}
    routes = ('wilson_majorana', 'adjoint_overlap')

    def require(condition, detail):
        if not condition:
            raise ValueError('main publication: ' + detail)

    require(commit == '4eef54d95c2534afee3efbff966a9bdc761a4da1'
            and commit in ledger['main_evidence_commits'], 'unregistered main revision')
    require(record['previous_ledger_blob'] == '247ea74b8bf2b5a803ebe017fe132760790d4cd4',
            'unrecognized reviewed input')
    # Bind the 191 replacements and the three review blobs, without fixing
    # the length of the ledger after this publication.
    receipt = ledger['evidence'][1288:1482]
    require(git_blob((exact_json(receipt) + '\n').encode()) == '52d1b27c6bb61441746cb0d1915626fe672001d5',
            'published source or review metadata changed')
    expected = ('wdep_review', 'ovdep_review', 'bytes_review')
    folder = 'docs/maintenance/reviews/main_evidence_20261213/'
    require(record['reviews'] == [commit + ':' + folder + name + '.md' for name in expected],
            'missing provenance review')
    for key in record['reviews']:
        item = sources[key]
        require(item['kind'] == 'scope_review' and item['availability'] == 'assessed_main'
                and item['commit'] == commit, key)
    replaced = set()
    completed = {route: [] for route in routes}
    for milestone in ledger['milestones']:
        for part, _ in atomic_entries(milestone):
            for route in routes:
                state = part['routes'][route]
                prior = before[part['id']]['routes'][route]
                for ref in state['closure_evidence']:
                    if 'previous_source' not in ref:
                        continue
                    previous, current = sources[ref['previous_source']], sources[ref['source']]
                    require(previous['availability'] == 'open_pull_request'
                            and current['availability'] == 'assessed_main'
                            and current['commit'] == commit
                            and previous['kind'] == current['kind']
                            and previous['blob_sha'] == current['blob_sha'], ref['source'])
                    replaced.add((previous['id'], current['id']))
                if prior['status'] != 'complete' or on_main(prior, old):
                    continue
                require(state['status'] == 'complete' and on_main(state, sources),
                        route + ':' + part['id'] + ' lost a completion or its main evidence')
                # Restore the old references, including ordering and every scope field.
                restored = copy.deepcopy(state['closure_evidence'])
                for ref in restored:
                    if 'previous_source' in ref:
                        ref['source'] = ref.pop('previous_source')
                require(restored == prior['closure_evidence'], route + ':' + part['id'] + ' changed scope')
                completed[route].append(part['id'])
    require(len(replaced) == 193 and len({key for _, key in replaced}) == 191,
            'incomplete or repeated replacement')
    return completed


def validate_graded(ledger):
    """Map 1.7.0: every map 1.6.0 check on the legacy view, plus graded-credit checks.

    The legacy view keeps the completion history audit (status changes, proof
    anchors and accounting) in force. This checks accounting, not proofs.
    """
    prefix = 'Map 1.7.0 graded credit: '
    try:
        view = legacy_view(ledger)
    except (KeyError, TypeError, AttributeError) as exc:
        return [prefix + 'missing legacy_map_1_6_0 scoring or completion_audit: ' + str(exc)]
    errors = validate(view)
    def require(condition, message):
        if not condition:
            errors.append(prefix + message)
    routes = [route['id'] for route in ledger['routes']]
    sources = {source['id']: source for source in ledger['evidence']}
    kinds = {key: source.get('kind') for key, source in sources.items()}
    scoring = ledger['scoring']
    require(ledger.get('map_version') == '1.7.0' and ledger.get('schema_version') == 2,
            'graded_v1 is defined for schema 2 map 1.7.0.')
    require(scoring.get('total') == 100, 'the declared target must be 100.')
    for field in ('atomic_credit', 'grades', 'grade_raise', 'headline', 'coverage', 'main_only', 'interpretation'):
        require(isinstance(scoring.get(field), str) and scoring[field].strip(), 'missing scoring text ' + field + '.')

    def check_state(state, owner, atomic):
        present = [field for field in GRADE_FIELDS if field in state]
        if not atomic:
            require(not present, owner + ': a refined group has no grade; its leaves carry the credit.')
            return
        if 'grade' not in state:
            require(not present, owner + ': grade_basis or grade_review without an explicit grade.')
            return
        value = state['grade']
        if type(value) not in (int, Fraction) or Fraction(value) not in GRADES:
            errors.append(prefix + owner + ': grade must be 0, 1/4, 1/2, 3/4 or 1.')
            return
        value, status = Fraction(value), state.get('status')
        if status not in STATUS:
            return
        require(value in ALLOWED_GRADES[status],
                owner + ': grade ' + grade_label(value) + ' is not allowed for status ' + status + '.')
        if value == DEFAULT_GRADE[status]:
            return
        basis = state.get('grade_basis')
        require(isinstance(basis, str) and basis.strip(),
                owner + ': a non-default grade needs grade_basis (clauses met and what remains).')
        review = state.get('grade_review')
        if not isinstance(review, dict):
            errors.append(prefix + owner + ': a non-default grade needs grade_review.')
            return
        for field in ('reviewer', 'reviewer_family', 'author_family'):
            require(isinstance(review.get(field), str) and review[field].strip(),
                    owner + ': grade_review needs ' + field + '.')
        if all(isinstance(review.get(field), str) for field in ('reviewer_family', 'author_family')):
            require(review['reviewer_family'].strip().casefold() != review['author_family'].strip().casefold(),
                    owner + ': the grade reviewer must be from a different model family than the author.')
        refs = review.get('evidence')
        valid_refs = isinstance(refs, list) and bool(refs) and all(
            isinstance(ref, dict) and ref.get('source') in sources for ref in refs)
        require(valid_refs, owner + ': grade_review evidence must resolve in ledger evidence.')
        require(valid_refs and any(kinds.get(ref['source']) == 'scope_review' for ref in refs),
                owner + ': grade_review needs pinned scope_review evidence.')

    def visit(record, owner):
        atomic = 'credit_parts' not in record
        for route, state in record.get('routes', {}).items():
            if isinstance(state, dict):
                check_state(state, owner + '/' + route, atomic)
        for part in record.get('credit_parts', []) if isinstance(record.get('credit_parts'), list) else []:
            if isinstance(part, dict):
                visit(part, str(part.get('id')))
    for milestone in ledger['milestones']:
        visit(milestone, milestone['id'])

    revision = ledger.get('scoring_revision', {})
    require((revision.get('from_map_version'), revision.get('to_map_version'), ledger.get('map_version'))
            == ('1.6.0', '1.7.0', '1.7.0'), 'the scoring revision must be map 1.6.0 -> 1.7.0.')
    require(revision.get('review_status') in {'pending', 'accepted'}, 'the revision needs an explicit review status.')
    require(revision.get('distinct_code_review') in {'pending', 'accepted'},
            'the revision must record its distinct code review state.')
    review_refs = revision.get('review_evidence', [])
    require(isinstance(review_refs, list) and all(
        isinstance(ref, dict) and ref.get('source') in sources for ref in review_refs),
        'revision review evidence must resolve in ledger evidence.')
    if revision.get('review_status') == 'accepted':
        directive = revision.get('owner_directive')
        by_owner = (revision.get('review_basis') == 'owner_directive' and isinstance(directive, dict)
                    and isinstance(directive.get('date'), str)
                    and re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2}', directive['date']) is not None
                    and isinstance(directive.get('text'), str) and bool(directive['text'].strip()))
        by_review = isinstance(review_refs, list) and any(
            isinstance(ref, dict) and kinds.get(ref.get('source')) == 'scope_review' for ref in review_refs)
        require(by_owner or by_review,
                'an accepted revision needs a dated owner directive basis or a pinned distinct scope review.')
    require(isinstance(revision.get('accounting_change_reason'), str)
            and revision['accounting_change_reason'].strip(),
            'the revision must distinguish revised accounting from new science.')

    def exact(name):
        value = revision.get(name)
        if not isinstance(value, dict) or set(value) != set(routes):
            raise ValueError(name + ': routes disagree.')
        result = {}
        for route, record in value.items():
            if (not isinstance(record, dict) or set(record) != {'numerator', 'denominator'}
                    or type(record['numerator']) is not int or type(record['denominator']) is not int
                    or record['denominator'] <= 0):
                raise ValueError(name + ': expected exact rational records.')
            result[route] = Fraction(record['numerator'], record['denominator'])
            exact_decimal(result[route])
        return result
    try:
        raw = (HERE / 'history/map_1_6_0/ledger.json').read_bytes()
        require(git_blob(raw) == FROZEN_MAP_1_6_0_LEDGER_BLOB,
                'frozen map 1.6.0 ledger bytes differ from the reviewed input.')
        frozen = json.loads(raw, parse_float=Fraction)
        require(scoring.get('legacy_map_1_6_0') == frozen['scoring'],
                'legacy_map_1_6_0 must keep the map 1.6.0 scoring block verbatim.')
        require(revision.get('completion_audit') == frozen['scoring_revision'],
                'completion_audit must keep the map 1.6.0 scoring revision verbatim.')
        def node_map(milestones):
            found = {}
            def walk(record):
                found[record.get('id')] = record
                for part in record.get('credit_parts', []):
                    walk(part)
            for milestone in milestones:
                walk(milestone)
            return found
        live_nodes, frozen_nodes, view_nodes = (node_map(ledger['milestones']), node_map(frozen['milestones']),
                                                node_map(view['milestones']))
        for (node, field), (legacy, graded_text) in GRADED_TEXT_REPLACEMENTS.items():
            text = live_nodes.get(node, {}).get(field)
            require(isinstance(text, str) and text.count(graded_text) == 1 and legacy not in text,
                    node + ' ' + field + ': state the graded sentence in place of the whole-weight sentence.')
            require(view_nodes.get(node, {}).get(field) == frozen_nodes[node][field],
                    node + ' ' + field + ': only the whole-weight sentence may change.')
        # The completion audit counts whole completed weights. A post-migration
        # completion also needs the grade difference from the frozen record.
        history = ledger['assessment_updates']
        prior_updates = frozen['assessment_updates']
        require(history[:len(prior_updates)] == prior_updates,
                'post-migration history must preserve the entire completion baseline.')
        later = {key: update['commit'] for update in history[len(prior_updates):]
                 for key in update['completed_route_atoms']}
        for milestone in ledger['milestones']:
            for atom, _ in atomic_entries(milestone):
                for route, state in atom['routes'].items():
                    completion = state.get('completion_status_review')
                    key = route + ':' + atom['id']
                    initial = frozen_nodes[atom['id']]['routes'][route]['status']
                    if initial != 'complete' and state['status'] == 'complete':
                        evidence = {ref['source'] for ref in state['closure_evidence']}
                        require(key in later and completion in evidence and kinds.get(completion) == 'scope_review'
                                and sources[completion]['commit'] == later[key]
                                and any(kinds.get(ref) == 'proof_note' and
                                        sources[ref]['commit'] == later[key] for ref in evidence)
                                and bool(state.get('hypothesis_checks')),
                                key + ': completion needs a new proof and distinct review in the recorded update.')
                    else:
                        require(completion is None and key not in later, key + ': unexpected completion review or update.')
                    changed = state['status'] != initial and state['status'] != 'complete'
                    review = state.get('partial_status_review')
                    if not changed:
                        require(review is None, atom['id'] + ': unexpected partial status review.')
                        continue
                    refs = {ref['source'] for ref in state['closure_evidence']}
                    require(initial != 'complete' and review in refs and kinds.get(review) == 'scope_review'
                            and any(kinds.get(ref) == 'proof_note' for ref in refs)
                            and bool(state.get('hypothesis_checks')) and bool(state.get('remaining_condition')),
                            atom['id'] + ': changing an incomplete status requires its distinct scope review, '
                            'proof, hypotheses and remaining condition.')
        if 'main_publication' in ledger:
            publication_atoms(ledger, frozen)
        old = assess(frozen)
        for kind, frozen_key in (('', 'route_scores'), ('main_only_', 'main_only_route_scores')):
            previous = exact('previous_' + kind + 'route_scores_rational')
            increment = exact('graded_' + kind + 'increment_rational')
            revised = exact('revised_' + kind + 'route_scores_rational')
            require(previous == {route: old[frozen_key][route] for route in routes},
                    'previous ' + (kind or 'route ') + 'scores differ from the frozen map 1.6.0 assessment.')
            require(all(previous[route] + increment[route] == revised[route] for route in routes),
                    'previous plus graded increment differs from the revised ' + (kind or 'route ') + 'scores.')
            require(all(value >= 0 for value in increment.values()),
                    'the rule change cannot lower a ' + (kind or 'route ') + 'score.')
    except (OSError, KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        errors.append(prefix + 'invalid revision records: ' + str(exc))
    return errors


# Map 1.8 reads its two neutral layers separately: the prior accepted map
# and the fixed criteria. Only the route-specific proof decisions change grades.
PHYSICAL_BASE = HERE / 'history/map_1_7_0'
PHYSICAL_PINS = {
    'ledger.json': 'f0cdf8ab520c34c9612c20eecc07db6262ac2d47',
    'assessment.json': 'a06c2be09df004f1d1d0dbab72773c59c39ba393',
}
PHYSICAL_PLAN = '963b72c64a4449272cc05c9fcee65cdffa507bcb'
# Published only after a separate review of the candidate implementation.
EDGE_PLAN = '890e5dcaa5a185133084779751722431a42ee1d1'
PHYSICAL_CODE_REVIEW = {
    'reviewer': '/root/edge_implementation_dec23',
    'candidate': '4c188226562e8f3760610476ac31f981ca53a93e',
    'commit': 'c8974aa4ab1004a74ef3badd6f752c6a403bb8b2',
    'path': 'n1/milestones/overlap_edge_implementation_review_1_8.md',
    'blob_sha': 'e8084a96b38e8fb91200e8727e6691ac23fbdcb3',
}
INITIAL_CODE_REVIEW = {
    'reviewer': '/root/map18_implementation',
    'candidate': '4d6713a5f2e837a9cff1c742a29b59d269b4e09b',
    'commit': '719c47b8d8d5531edf84302d9c512f2b88462ce3',
    'path': 'n1/milestones/physical_implementation_review_1_8.md',
    'blob_sha': 'f5b1562507b9ec037efb59b5f5e928a357eb0a24',
}


def pinned_document(path, blob):
    raw = path.read_bytes()
    if git_blob(raw) != blob:
        raise ValueError('unexpected Git blob for ' + str(path))
    return json.loads(raw, parse_float=Fraction)


def physical_baseline(name):
    return pinned_document(PHYSICAL_BASE / name, PHYSICAL_PINS[name])


def physical_plan():
    return pinned_document(HERE / 'physical_suppliers_1_8.json', PHYSICAL_PLAN)


def edge_plan():
    return pinned_document(HERE / 'overlap_edge_1_8.json', EDGE_PLAN)


def split_physical(ledger, plan):
    """Pure old-evidence allocation. No proof statuses or availability are upgraded."""
    route_text = {r['id']: r['description'] for r in ledger['routes']}
    # Snapshot the frontier. A nested part carries its absolute budget
    # from the immediate divisor, even when its ancestor has other parts.
    leaves = [(p, w) for m in ledger['milestones'] for p, w in atomic_entries(m)]
    if set(plan['criteria']) - {p['id'] for p, _ in leaves}:
        raise ValueError('refinement requires existing leaves')
    for m, weight in leaves:
        mid = m['id']
        if mid not in plan['criteria']:
            continue
        rule = plan['criteria'][mid]
        units_total = 5 * weight
        if (units_total.denominator != 1 or type(rule['first_units']) is not int
                or not 0 < rule['first_units'] < units_total
                or ('inherited_version' in plan
                    and rule['remaining_clauses'] != m['acceptance'] + [rule['remaining_scope']])):
            raise ValueError('invalid split or changed acceptance at ' + mid)
        m['credit_divisor'] = 5
        m['credit_conjunction'] = (
            'Both stages must agree on the common domain and establish the full original acceptance. '
            'A direct proof of the entire parent also discharges both. Only leaf grades earn points. '
            'The aggregate assessment and its gaps above are historical. See the route decisions below.')
        m['credit_parts'] = []
        for suffix, units, title, clauses in (
            ('.1', rule['first_units'], rule['title'], rule['acceptance']),
            ('.2', int(units_total) - rule['first_units'], rule['remaining_title'], rule['remaining_clauses']),
        ):
            states = copy.deepcopy(m['routes'])
            for state in states.values():
                # Historical transitions belonged to the original identifier.
                state.pop('partial_status_review', None)
                inherited = plan.get('inherited_version', '1.7.0')
                state['closure_note'] = f'Inherited input from map {inherited}. ' + state['closure_note']
                if suffix == '.2':
                    state['remaining_condition'] = rule['remaining_scope']
                    state['next_action'] = 'Extend the required estimates to the full parent scope on this route.'
                else:
                    state['remaining_condition'] = 'Supply every first-stage clause in the specified normalized law.'
            m['credit_parts'].append({
                'id': mid + suffix, 'title': title, 'credit_units': units,
                'acceptance': clauses, 'scope_boundary': rule['remaining_scope'],
                'depends_on_parts': [] if suffix == '.1' else [mid + '.1'],
                'route_acceptance': {r: [text, 'Apply every clause to this regulator and its own sources.']
                                     for r, text in route_text.items()},
                'routes': states,
            })


def physical_evidence(ledger, plan):
    """Resolve the paths and immutable pins that the acceptance record uses."""
    ids = {}
    for packet in plan['packets'].values():
        commit = packet['commit']
        if commit not in ledger['main_evidence_commits']:
            ledger['main_evidence_commits'].append(commit)
        for key, item in packet['sources'].items():
            path = item['path']
            source = commit + ':' + path
            ids[key] = source
            ledger['evidence'].append(dict(item, id=source, commit=commit, availability='assessed_main',
                                           pull_request=packet['pull_request'],
                                           url=f'https://github.com/{ledger["repository"]}/blob/{commit}/{path}'))
    return ids


def initial_physical_ledger(with_proofs=True):
    """Reconstruct map 1.8 without mutating the prior ledger or trusting any supplied score."""
    ledger = physical_baseline('ledger.json')
    old = physical_baseline('assessment.json')
    plan = physical_plan()
    split_physical(ledger, plan)
    ledger['map_version'] = '1.8.0'
    ledger['assessment_date'] = '2026-12-23'
    ledger['assessment_timezone'] = 'UTC'
    prior = ledger['scoring_revision']
    ledger['scoring_revision_history'].append(prior)
    ledger['review_scope'] += (' Map 1.8.0 retains these earlier decisions and separates elementary physical '
                               'sources, actual breaking and bare forces within the original budgets.')
    revision = ledger['scoring_revision'] = {
        'from_map_version': '1.7.0', 'to_map_version': '1.8.0',
        'kind': 'graded_physical_suppliers', 'date': ledger['assessment_date'], 'timezone': 'UTC',
        'human_operator': 'Li Botao', 'implementation_author': 'OpenAI Codex GPT-6 /root',
        'review_status': 'pending', 'distinct_code_review': 'pending',
        'parent_commit': plan['main'], 'previous_assessed_main': ledger['assessed_main'],
        'previous_ledger_blob': PHYSICAL_PINS['ledger.json'],
        'previous_assessment_path': 'history/map_1_7_0/assessment.json',
        'previous_assessment_blob': PHYSICAL_PINS['assessment.json'],
        'criteria_and_decisions_blob': PHYSICAL_PLAN,
        'previous_route_scores_rational': old['route_scores_rational'],
        'previous_main_only_route_scores_rational': old['main_only_route_scores_rational'],
        'accounting_change_reason': ('Within D02, E07 and E10 separate a fixed-degree physical result '
                                     'from each unrestricted conclusion. The old evidence has the same '
                                     'weighted credit on every route. No aggregate bonus or grade override.'),
        'prior_graded_revision': prior, 'proof_decisions': [],
    }
    if not with_proofs:
        return ledger
    ledger.update(assessed_main=plan['main'], assessed_main_tree=plan['tree'])
    ids = physical_evidence(ledger, plan)
    review = ids['physical_suppliers_scope_1_8']
    revision.update(criteria=ids['physical_suppliers_1_8'], scope_review=review,
                    criterion_reviewer='/root/map18_criterion')
    apply_physical_decisions(ledger, plan, ids, review)
    revision.update(review_status='accepted', distinct_code_review='accepted',
                    implementation_review=dict(INITIAL_CODE_REVIEW))
    return ledger


def apply_physical_decisions(ledger, plan, ids, review):
    revision = ledger['scoring_revision']
    sources = {src['id']: src for src in ledger['evidence']}
    nodes = {p['id']: (p, w) for m in ledger['milestones'] for p, w in atomic_entries(m)}
    for entry in plan['decisions']:
        route, atom, packet = entry['route'], entry['atom'], entry['packet']
        part, weight = nodes[atom]
        state = part['routes'][route]
        available = on_main if 'partial_evidence' in plan else historical_on_main
        if state['status'] != 'partial' or grade_of(state) != Fraction(1, 2) or not available(state, sources):
            raise ValueError('expected one previously partial main-available leaf: ' + route + ':' + atom)
        proof = plan['packets'][packet]['commit']
        keys = entry.get('references') or [packet + '_' + section + '_dec23' for section in entry['sections']]
        sections = entry.get('reference_sections', {})
        refs = [{'source': ids[key], 'sections': sections.get(key, 'Full note'),
                 'scope': atom + ' only, within the specified physical family.'} for key in keys]
        refs.append({'source': review, 'sections': entry['scope_section'],
                     'scope': 'Separate assessment of ' + route + ' ' + atom + ' against the complete criterion.'})
        part['routes'][route] = {
            'status': 'complete', 'closure_note': entry['finding'], 'closure_evidence': refs,
            'hypothesis_checks': entry['hypotheses'], 'excluded_claims': [entry['excluded']],
            'remaining_condition': '', 'next_action': entry['next'], 'completion_status_review': review,
        }
        if 'conjunction' in entry:
            # The signed decision closes the final direct child. The parent carries no grade.
            claim = entry['conjunction']
            parent = next(m for m in ledger['milestones'] if m['id'] == claim['parent'])
            if (parent['routes'][route]['status'] != 'partial'
                    or not any(child['id'] == atom for child in parent['credit_parts'])
                    or any(child['routes'][route]['status'] != 'complete'
                           for child, _ in part_entries(parent))):
                raise ValueError('incomplete or unrelated parent conjunction for ' + atom)
            parent['routes'][route] = dict(part['routes'][route], closure_note=claim['finding'],
                                            closure_evidence=[
                                                dict(ref, scope='Joint proof and review of all parts of ' + parent['id'])
                                                for ref in refs])
        if atom.endswith('.1'):
            sibling = nodes[atom.rsplit('.', 1)[0] + '.2'][0]['routes'][route]
            sibling['next_action'] = entry['next']
        revision['proof_decisions'].append({
            'route': route, 'atom': atom, 'weight': weight, 'prior_grade': grade_of(state),
            'grade': grade_of(part['routes'][route]), 'proof_commit': proof,
            'scope_review': review, 'reviewer': entry['reviewer'],
        })
    for route in {item['route'] for item in plan['decisions']}:
        previous = ledger['route_assessment_scopes'][route]
        ledger['route_assessment_scopes'][route] = {
            plan.get('prior_key', 'prior_scope_before_physical_suppliers'): previous,
            'availability_basis': 'Previous pins retained. New scientific closures and scope decisions on main.',
            'assessed_main': plan['main'], 'latest_scope_review_commit': plan['main'],
        }


def physical_ledger(with_proofs=True):
    # First reconstruct the precise pre-update 1.8 ledger and its assessment.
    ledger = initial_physical_ledger(with_proofs)
    if not with_proofs:
        return ledger
    update = edge_plan()
    for key, record in (('previous_ledger_blob', ledger), ('previous_assessment_blob', assess_graded(ledger))):
        if git_blob((exact_json(record) + '\n').encode()) != update[key]:
            raise ValueError('incorrect initial 1.8 replay: ' + key)
    ids = physical_evidence(ledger, update)
    review = ids['overlap_edge_scope_dec23']
    revision = ledger['scoring_revision']
    revision['overlap_edge_update'] = {
        'plan_blob': EDGE_PLAN, 'previous_main': ledger['assessed_main'],
        'previous_ledger_blob': update['previous_ledger_blob'],
        'previous_assessment_blob': update['previous_assessment_blob'],
        'previous_implementation_review': revision.pop('implementation_review'),
        'scope_review': review,
    }
    ledger.update(assessed_main=update['main'], assessed_main_tree=update['tree'], assessment_date=update['date'])
    revision.update(parent_commit=update['main'], date=update['date'],
                    review_status='pending', distinct_code_review='pending')
    apply_physical_decisions(ledger, dict(update, prior_key='prior_scope_before_edge_proof'), ids, review)
    if PHYSICAL_CODE_REVIEW is not None:
        revision.update(review_status='accepted', distinct_code_review='accepted',
                        implementation_review=dict(PHYSICAL_CODE_REVIEW))
    return ledger


def validate_physical(ledger):
    """Check the old audit, a neutral replay, then only the independently accepted changes."""
    try:
        old = physical_baseline('ledger.json')
        before = physical_baseline('assessment.json')
        errors = validate_graded(old)
        if errors:
            return errors
        if (exact_json(assess_graded(old)) + '\n').encode() != (PHYSICAL_BASE / 'assessment.json').read_bytes():
            raise ValueError('the map 1.7 assessment does not replay byte for byte')
        baseline = physical_ledger(False)
        # Exact serialization distinguishes Boolean values from numeric credits.
        if exact_json(ledger) != exact_json(physical_ledger()):
            raise ValueError('ledger differs from the frozen map, allocation, accepted proof decisions or reviews')
        pins = runpy.run_path(str(HERE / 'published_pin.py'))
        pins['verify_review'](INITIAL_CODE_REVIEW)
        if PHYSICAL_CODE_REVIEW is not None:
            pins['verify_review'](PHYSICAL_CODE_REVIEW, edge=True)
        for packet in edge_plan()['packets'].values():
            for item in packet['sources'].values():
                if git_blob((HERE.parents[1] / item['path']).read_bytes()) != item['blob_sha']:
                    raise ValueError('overlap edge evidence differs from the reviewed proof: ' + item['path'])
        for m in ledger['milestones']:
            if sum(w for _, w in atomic_entries(m)) != m['weight']:
                raise ValueError('leaf budgets do not sum to ' + m['id'])
        after = assess_graded(ledger)
        neutral = assess_graded(baseline)
        if (neutral['atomic_gate_count'], after['atomic_gate_count']) != (89, 89):
            raise ValueError('wrong count of graded leaves')
        for key in ('route_scores', 'main_only_route_scores', 'route_credit_breakdown', 'status_counts',
                    'cross_route_coverage', 'main_only_cross_route_coverage', 'headline_score', 'main_only_headline_score'):
            if neutral[key] != before[key]:
                raise ValueError('the subdivision alone changed ' + key)
        sources = {src['id']: src for src in ledger['evidence']}
        if len(sources) != len(ledger['evidence']):
            raise ValueError('duplicate source')
        leaves = {p['id']: p for m in ledger['milestones'] for p, _ in atomic_entries(m)}
        if len(leaves) != 89:
            raise ValueError('duplicate atomic identifier')
        for item in ledger['scoring_revision']['proof_decisions']:
            state = leaves[item['atom']]['routes'][item['route']]
            refs = [sources[ref['source']] for ref in state['closure_evidence']]
            if (state['status'] != 'complete' or not on_main(state, sources)
                    or not any(r['kind'] == 'proof_note' and r['commit'] == item['proof_commit'] for r in refs)
                    or not any(r['kind'] == 'scope_review' and r['id'] == item['scope_review'] for r in refs)):
                raise ValueError('unreviewed or unavailable proof')
        for route in before['route_scores']:
            decisions = [it for it in ledger['scoring_revision']['proof_decisions'] if it['route'] == route]
            delta = sum(it['weight'] * (it['grade'] - it['prior_grade']) for it in decisions)
            for key in ('route_scores', 'main_only_route_scores'):
                if after[key][route] != before[key][route] + delta:
                    raise ValueError('unexplained change in ' + key + ' for ' + route)
            if (after['route_credit_breakdown'][route]['completed_weight']
                    != before['route_credit_breakdown'][route]['completed_weight'] + sum(it['weight'] for it in decisions)):
                raise ValueError('incorrect complete weight for ' + route)
        return []
    except (KeyError, OSError, AttributeError, ValueError, TypeError, IndexError) as exc:
        return ['Map 1.8.0 graded physical suppliers: ' + str(exc)]


# The three local-product refinements leave all map 1.8 records intact.
PRODUCT_BASE = HERE / 'history/map_1_8_0'
PRODUCT_PINS = {
    'ledger.json': 'edf4fd270222e0da120ab733e1a38cecb2776d84',
    'assessment.json': '041d9a5377d119e7603995259094393e45c4dec1',
    'project.json': '74f917fbf9552791e5eb693fd80c05f0b63326ae',
}
PRODUCT_PLAN = '7b9b94e5e071c1d98488bdcff50b33c2c11051e6'
PRODUCT_CODE_REVIEW = {
    'reviewer': '/root/map19_implementation',
    'candidate': 'e90dd7f720ac2d82f95b6296f9d4bc735dbc9aca',
    'commit': '341dc3991d33a20716879682d754a15a5aa4109e',
    'path': 'n1/milestones/local_products_implementation_review_1_9.md',
    'blob_sha': 'fbac4ccf40e7cc8cc2d76e3e0312296dd75c30bd',
}


def product_baseline(name):
    return pinned_document(PRODUCT_BASE / name, PRODUCT_PINS[name])


def product_plan():
    return pinned_document(HERE / 'local_products_1_9.json', PRODUCT_PLAN)


WARD_BASE = HERE / 'history/map_1_9_0'
WARD_PINS = {
    'ledger.json': 'fa09dbcbf3bb8b77067d9447c0fcdf8374d5b1de',
    'assessment.json': '9fb9dd4c256f9434be04ac941f4e019d0c9f8340',
    'project.json': '89ae5734ff198cd00871a9195fda4678766bf99e',
}
WARD_PLAN = '680f262861aad380d5eed4ce65ece0981bd57d8a'
WARD_CODE_REVIEW = {
    'reviewer': '/root/map110_implementation',
    'candidate': '82ab7fab202f0030ca7fbc897f329a1fbf8c7238',
    'commit': '24f96ec8fe6ef3730edddba4e0c4fcc75cf5de86',
    'path': 'n1/milestones/ordered_ward_implementation_review_1_10.md',
    'blob_sha': '05d7e000afc2c553e0e212f1d410cdb95782a415',
}


def ward_baseline(name):
    return pinned_document(WARD_BASE / name, WARD_PINS[name])


def ward_plan():
    return pinned_document(HERE / 'ordered_ward_1_10.json', WARD_PLAN)


SPECTRAL_BASE = HERE / 'history/map_1_10_0'
SPECTRAL_PINS = {
    'ledger.json': '50548c95a75b0d77e6e10754851c40175723cd47',
    'assessment.json': '91c3949c33e68249382b01a0407102ee55e66b70',
    'project.json': 'ed1eb50fe0d2e840269247accdbd6d734242f7b2',
}
SPECTRAL_PLAN = '046f7bfc8a9d935daf93cfcbb5a3f40860236d42'
SPECTRAL_CODE_REVIEW = {
    'reviewer': '/root/map111_implementation',
    'candidate': '4a302568b3fb3437f5a3bf6169144984163e8f41',
    'commit': '9825ca4daeef016dd86a196a6e0d5a28ed94492d',
    'path': 'n1/milestones/spectral_sources_implementation_review_1_11.md',
    'blob_sha': 'fb1ee1d3a9667eaa1a53ae8d3659d0bf1b4925db',
}
MEANS_PLAN = '7b7845ef2c1ed8b5a2253788625b7b180ac472db'
MEANS_CODE_REVIEW = {
    'reviewer': '/root/folded_review',
    'candidate': '79eebb00f0860708c5f53855d6cd0c67ba3d32b8',
    'commit': '0f4738a29926941e3733f99d33ff1cdac5d9ae3d',
    'path': 'n1/milestones/overlap_means_implementation_review_1_11.md',
    'blob_sha': '3b2658f2045486db5bc36b7eb2be7452867f2495',
}
STEP_PLAN = '1cc07d4980987f23bfe565a0ab44bd907d7ba262'
STEP_CODE_REVIEW = {
    'reviewer': '/root/heat_audit',
    'candidate': '5b3aaf80b0adfb63dcc0aab168760ce77946feae',
    'commit': '1e9abfa2091a087ee9bf64dba6ec76bdcbfab51a',
    'path': 'n1/milestones/overlap_step_implementation_review_1_11.md',
    'blob_sha': '30ec97188fa4dbc30ee2e402995e2024813099c6',
}
TRAJECTORY_PLAN = '56e594d01abec508322bdb96830022247dbe246d'
TRAJECTORY_CODE_REVIEW = {
    'reviewer': '/root/heat_audit',
    'candidate': '78df4ea17461202b6558005b1a58cba531fc73fe',
    'commit': '4fff3e9df8774c7aa457f10952085774fa8c3de7',
    'path': 'n1/milestones/overlap_trajectory_implementation_review_1_11.md',
    'blob_sha': '181ecd8ecb7260b568bc882353ed9330a0cddfe6',
}
INDUCTION_PLAN = 'bfeb43bdfe35c20c8b8e2ed0a64338e855418802'
INDUCTION_CODE_REVIEW = {
    'reviewer': '/root/heat_audit',
    'candidate': 'c48c12dcf99400b1f7912984555fd4c12a97b65f',
    'commit': 'db9a634604085a8582a0a5e37a708c917bfa24d8',
    'path': 'n1/milestones/overlap_induction_implementation_review_1_11.md',
    'blob_sha': 'f6fa901066017865bb692d1833f803db6dcb5aba',
}
WITNESS_PLAN = 'd4baa46ce2445224ae14c74a2b49738e538e4371'
WITNESS_CODE_REVIEW = {
    'reviewer': '/root/heat_audit',
    'candidate': 'd55492eac784d3bcf5a2e5e5c2b4e95d70ba3b8a',
    'commit': '27b5e8beb6f91ecc118a339478037c5d57fd69b0',
    'path': 'n1/milestones/overlap_witness_implementation_review_1_11.md',
    'blob_sha': 'b8883d186fff6ac82280f5dbd2a3a9c158758966',
}
MASS_PLAN = '866ab6394305e2ca6badf076476ef6c02d3ffbff'
MASS_CODE_REVIEW = {
    'reviewer': '/root/heat_audit',
    'candidate': '479b9482afe2346ec9e9576ea0390280bc8a5dd7',
    'commit': '03cc9a2d97ae133b96626232502209f1282c2871',
    'path': 'n1/milestones/overlap_mass_implementation_review_1_11.md',
    'blob_sha': '40c01983206ab4d81c7822ee23ef6dec41209848',
}
MIXED_PLAN = '8204cd05c75cabe04be225227e941c1f492ad368'
MIXED_CODE_REVIEW = {
    'reviewer': '/root/heat_audit',
    'candidate': '6bc385bbc57adcec577fc262f6628e04f92e9006',
    'commit': '19b22806ec65be1cc9f8e735b820618e5315c2a7',
    'path': 'n1/milestones/overlap_mixed_implementation_review_1_11.md',
    'blob_sha': '0d70d14611607c81781eacfffbf2f6f48cc53a06',
}
ACTIVE_ROUTES = ('wilson_majorana', 'adjoint_overlap')


def spectral_baseline(name):
    return pinned_document(SPECTRAL_BASE / name, SPECTRAL_PINS[name])


def spectral_plan():
    return pinned_document(HERE / 'spectral_sources_1_11.json', SPECTRAL_PLAN)


def initial_spectral_sources_ledger(with_proofs=True, *, references_only=False):
    return refined_ledger(
        with_proofs, spectral_baseline, SPECTRAL_PINS, spectral_plan(), SPECTRAL_PLAN,
        SPECTRAL_CODE_REVIEW, '1.11.0', 'spectral_sources',
        ' Map 1.11.0 separates nested means, spectral measures, simultaneous series, tensor '
        'covariance, positive-time words and volume orders. Native records remain historical.',
        references_only=references_only)


def means_plan():
    return pinned_document(HERE / 'overlap_means_1_11.json', MEANS_PLAN)


def step_plan():
    return pinned_document(HERE / 'overlap_step_1_11.json', STEP_PLAN)


def trajectory_plan():
    return pinned_document(HERE / 'overlap_trajectory_1_11.json', TRAJECTORY_PLAN)


def induction_plan():
    return pinned_document(HERE / 'overlap_induction_1_11.json', INDUCTION_PLAN)


def witness_plan():
    return pinned_document(HERE / 'overlap_witness_1_11.json', WITNESS_PLAN)


def mass_plan():
    return pinned_document(HERE / 'overlap_mass_1_11.json', MASS_PLAN)


def mixed_plan():
    return pinned_document(HERE / 'overlap_mixed_1_11.json', MIXED_PLAN)


def add_overlap_decision(ledger, update, name, plan_blob, scope, receipt):
    """Check the complete preceding publication before appending a same-map decision."""
    for key, record in (('previous_ledger_blob', ledger), ('previous_assessment_blob', assess_graded(ledger))):
        if git_blob((exact_json(record) + '\n').encode()) != update[key]:
            raise ValueError('incorrect replay before ' + name + ': ' + key)
    ids = physical_evidence(ledger, update)
    review = ids[scope]
    revision = ledger['scoring_revision']
    revision[name + '_update'] = {
        'plan_blob': plan_blob, 'previous_main': ledger['assessed_main'],
        'previous_ledger_blob': update['previous_ledger_blob'],
        'previous_assessment_blob': update['previous_assessment_blob'],
        'previous_implementation_review': revision.pop('implementation_review'),
        'scope_review': review,
    }
    ledger.update(assessed_main=update['main'], assessed_main_tree=update['tree'], assessment_date=update['date'])
    revision.update(parent_commit=update['main'], date=update['date'],
                    review_status='pending', distinct_code_review='pending')
    apply_physical_decisions(ledger, dict(update, prior_key='prior_scope_before_' + name,
                                          partial_evidence=[]), ids, review)
    if receipt is not None:
        revision.update(review_status='accepted', distinct_code_review='accepted',
                        implementation_review=dict(receipt))
    return ledger


def means_ledger():
    return add_overlap_decision(initial_spectral_sources_ledger(), means_plan(), 'overlap_means', MEANS_PLAN,
                                'overlap_folded_scope_dec24', MEANS_CODE_REVIEW)


def step_ledger():
    return add_overlap_decision(means_ledger(), step_plan(), 'overlap_step', STEP_PLAN,
                                'overlap_full_activities_scope_dec24', STEP_CODE_REVIEW)


def trajectory_ledger():
    return add_overlap_decision(step_ledger(), trajectory_plan(), 'overlap_trajectory', TRAJECTORY_PLAN,
                                'overlap_occupied_scope_dec24', TRAJECTORY_CODE_REVIEW)


def induction_ledger():
    return add_overlap_decision(trajectory_ledger(), induction_plan(), 'overlap_induction', INDUCTION_PLAN,
                                'overlap_division_scope_dec25', INDUCTION_CODE_REVIEW)


def witness_ledger():
    return add_overlap_decision(induction_ledger(), witness_plan(), 'overlap_witness', WITNESS_PLAN,
                                'overlap_spectrum_scope_dec25', WITNESS_CODE_REVIEW)


def mass_ledger():
    return add_overlap_decision(witness_ledger(), mass_plan(), 'overlap_mass', MASS_PLAN,
                                'overlap_charged_scope_dec25', MASS_CODE_REVIEW)


def spectral_sources_ledger(with_proofs=True, *, references_only=False):
    if not with_proofs or references_only:
        return initial_spectral_sources_ledger(with_proofs, references_only=references_only)
    return add_overlap_decision(mass_ledger(), mixed_plan(), 'overlap_mixed', MIXED_PLAN,
                                'overlap_mixed_scope_dec25', MIXED_CODE_REVIEW)


# Map 1.12.0 changes the spin of one route. Every changed text is data in the plan.
SPIN_BASE = HERE / 'history/map_1_11_0_mixed'
SPIN_PINS = {
    'ledger.json': '49c1b7b4a53fee34f25610a498d6141cf4ab53c0',
    'assessment.json': '74480f7f61baaab6f738fbcb93623d0b65e07c09',
    'project.json': 'd476effbc463e09513202f44bc9e32533ad823f0',
}
SPIN_PLAN = '30764fb040f5d5f30a38180642aa8b5bdc6d2245'
# The one commit of origin/main that contains every packet of the plan, as
# {'commit': 40 digits, 'tree': 40 digits}. It is the merge of pull request 845, which holds
# the criterion. While it was None only the explicit candidate path worked. Workflow section
# 22 gives the order.
SPIN_MAIN = {'commit': '5090196cc6b49df46bfafeb042fb90cf38fcc644', 'tree': 'ecaaa9bda578a9d67595422a6a8eb423166248b0'}
SPIN_CODE_REVIEW = {'path': 'n1/milestones/overlap_spin_implementation_review_1_12.md', 'commit': 'aaf87f0bb46ba38f0844bd2227557a2e25202b04', 'blob_sha': 'a04b273f0bea1e63cb66d62d5353536591b051f9', 'candidate': '7be400ac8dbc8b1570085d66d6eedfdc72a32072', 'reviewer': 'OpenAI Codex GPT-6 /root/folded_review'}
# Maps whose active routes need a direct reference on main for main-only credit.
# Successors are explicitly admitted; files or arbitrary ledger versions do not
# automatically become executable scoring stages. Each listed stage is bound to
# a reviewed manifest and its receipt by the incremental engine.
INCREMENTAL_GRADE_MAPS = ('1.14.0', '1.15.0', '1.16.0', '1.17.0', '1.18.0', '1.19.0', '1.20.0', '1.21.0', '1.22.0', '1.23.0', '1.24.0', '1.25.0', '1.26.0', '1.27.0', '1.28.0', '1.29.0', '1.30.0', '1.31.0', '1.32.0', '1.33.0', '1.34.0', '1.35.0', '1.36.0', '1.37.0', '1.38.0', '1.39.0', '1.40.0')
LIVE_MAPS = ('1.11.0', '1.12.0', '1.13.0', *INCREMENTAL_GRADE_MAPS)


def is_incremental_grade_map(version):
    return version in INCREMENTAL_GRADE_MAPS


def is_completion_map(version):
    """Explicitly authorized completions of existing atomic gates."""
    return version in {'1.20.0', '1.21.0', '1.22.0', '1.24.0', '1.29.0', '1.30.0', '1.31.0', '1.32.0', '1.33.0', '1.34.0', '1.37.0', '1.38.0', '1.39.0', '1.40.0'}


def is_successor_version(version):
    return (isinstance(version, str) and re.fullmatch(r'[0-9]+\.[0-9]+\.[0-9]+', version) is not None
            and tuple(map(int, version.split('.'))) >= (1, 14, 0))


def incremental_grade_module():
    return runpy.run_path(str(HERE / 'grade_transition.py'))


def transition_baseline(name, version='1.14.0'):
    if not is_incremental_grade_map(version):
        raise ValueError('Unregistered grade-transition map: ' + str(version))
    return incremental_grade_module()['baseline'](globals(), name, version=version)


def transition_plan(version='1.14.0'):
    if not is_incremental_grade_map(version):
        raise ValueError('Unregistered grade-transition map: ' + str(version))
    return incremental_grade_module()['plan'](globals(), version=version)


def transition_replay(version='1.14.0', *, candidate=False, receipt=True):
    if not is_incremental_grade_map(version):
        raise ValueError('Unregistered grade-transition map: ' + str(version))
    return incremental_grade_module()['replay'](globals(), version=version, candidate=candidate, receipt=receipt)


def validate_incremental_grade(ledger, *, candidate=False):
    version = ledger.get('map_version')
    if not is_incremental_grade_map(version):
        return ['Unregistered grade-transition map: ' + str(version)]
    try:
        return incremental_grade_module()['validate'](globals(), ledger, candidate=candidate)
    except (KeyError, OSError, ValueError, TypeError) as exc:
        return ['Grade-transition validation: ' + str(exc)]


SPIN_WORDS = re.compile(r'\bAP\b|thermal|temporal-antiperiodic|periodic (?:space|gauge/spatial)|antiperiodic (?:spin )?time')


# Map 1.13 uses a separate append-only replay. Historical 1.12 code and exact
# publication receipts remain in force for archived predecessor validation.
def grade_module():
    return runpy.run_path(str(HERE / 'overlap_partial_grade_1_13.py'))


def grade_baseline(name):
    return grade_module()['baseline'](globals(), name)


def grade_plan():
    return grade_module()['plan'](globals())


def overlap_grade_ledger(*, candidate=False, receipt=True):
    return grade_module()['replay'](globals(), candidate=candidate, receipt=receipt)


def validate_overlap_grade(ledger, *, candidate=False):
    return grade_module()['validate'](globals(), ledger, candidate=candidate)


def grade_reviewed_programs():
    try:
        module = grade_module()
        pins = module['pins'](globals())
        record = pins['GRADE_CODE_REVIEW']
        if record is None:
            raise ValueError('independent implementation review is pending')
        pins['verify_grade_programs'](pins['verify_review'](record, plan=grade_plan()))
        return []
    except (KeyError, OSError, ValueError, TypeError) as exc:
        return ['grade programs: ' + str(exc)]


def spin_baseline(name):
    return pinned_document(SPIN_BASE / name, SPIN_PINS[name])


def spin_plan():
    return pinned_document(HERE / 'overlap_spin_1_12.json', SPIN_PLAN)


def spin_nodes(ledger):
    """Every record that carries route text, split parents included, in the order of the map."""
    return {n['id']: n for m in ledger['milestones'] for n in [m] + [p for p, _ in part_entries(m)]}


def spin_relabel(ledger, availability):
    """A copy in which the sources that wait for a merge have the given availability."""
    view = copy.deepcopy(ledger)
    for source in view['evidence']:
        if source['availability'] == 'expected_main':
            source['availability'] = availability
    return view


def spin_totals(ledger):
    """Totals of one stage. A source expected on main counts here as if it were merged."""
    sources = {s['id']: s for s in spin_relabel(ledger, 'assessed_main')['evidence']}
    routes = [r['id'] for r in ledger['routes']]
    full, merged, completed = ({r: Fraction(0) for r in routes} for _ in range(3))
    coverage = [Fraction(0), Fraction(0)]
    for milestone in ledger['milestones']:
        for part, weight in atomic_entries(milestone):
            best = [Fraction(0), Fraction(0)]
            for route, state in part['routes'].items():
                grade = grade_of(state)
                available = on_main if route in ACTIVE_ROUTES else historical_on_main
                live = grade if available(state, sources) else Fraction(0)
                full[route] += weight * grade
                merged[route] += weight * live
                completed[route] += weight * (state['status'] == 'complete')
                best = [max(best[0], grade), max(best[1], live)]
            coverage = [total + weight * value for total, value in zip(coverage, best)]
    return {
        'route_scores_rational': {r: rational_record(full[r]) for r in routes},
        'main_only_route_scores_rational': {r: rational_record(merged[r]) for r in routes},
        'completed_weight_rational': {r: rational_record(completed[r]) for r in routes},
        'headline_score_rational': rational_record(max(full.values())),
        'cross_route_coverage_rational': rational_record(coverage[0]),
        'main_only_cross_route_coverage_rational': rational_record(coverage[1]),
    }


def spin_grade_changes(before, after):
    """Every atomic record of any route whose status or grade differs."""
    old = {p['id']: p for m in before['milestones'] for p, _ in atomic_entries(m)}
    return [{'route': route, 'atom': part['id'], 'weight': weight,
             'previous_status': old[part['id']]['routes'][route]['status'], 'status': state['status'],
             'previous_grade': grade_of(old[part['id']]['routes'][route]), 'grade': grade_of(state)}
            for m in after['milestones'] for part, weight in atomic_entries(m)
            for route, state in part['routes'].items()
            if (old[part['id']]['routes'][route]['status'], grade_of(old[part['id']]['routes'][route]))
            != (state['status'], grade_of(state))]


def spin_evidence(ledger, plan, candidate):
    """Register the packets and resolve every source name of the plan to a pinned identifier."""
    root = HERE.parents[1]
    ids = {}
    held = {s['id']: s for s in ledger['evidence']}
    for name, source in plan['retained_references'].items():
        if (held[source]['availability'] != 'assessed_main'
                or git_blob((root / held[source]['path']).read_bytes()) != held[source]['blob_sha']):
            raise ValueError('invalid retained source ' + name)
        ids[name] = source
    for packet in plan['packets'].values():
        waiting = candidate and not packet['on_base_main']
        commit = packet['commit']
        if not waiting and commit not in ledger['main_evidence_commits']:
            ledger['main_evidence_commits'].append(commit)
        for name, item in packet['sources'].items():
            source = commit + ':' + item['path']
            if source in held or name in ids:
                raise ValueError('duplicate source ' + name)
            ids[name] = source
            ledger['evidence'].append(dict(
                item, id=source, commit=commit, availability='expected_main' if waiting else 'assessed_main',
                pull_request=packet['pull_request'],
                url=f'https://github.com/{ledger["repository"]}/blob/{commit}/{item["path"]}'))
    return ids


def spin_references(entries, ids):
    return [{'source': ids[e['source']], 'sections': e['sections'], 'scope': e['scope']} for e in entries]


def apply_spin_transfer(ledger, plan, ids):
    """Rewrite each record of the route. No status, grade, weight, clause or dependency changes."""
    route = plan['route']
    description = plan['route_description']
    entry = next(r for r in ledger['routes'] if r['id'] == route)
    if entry['description'] != description['old']:
        raise ValueError('unexpected route description')
    entry.update(description=description['new'], prescription=description['prescription'], reading=plan['reading']['rule'])
    nodes = spin_nodes(ledger)
    repeated = [name for name, node in nodes.items()
                if description['old'] in node.get('route_acceptance', {}).get(route, [])]
    if repeated != plan['route_acceptance']['atoms'] or len(repeated) != plan['route_acceptance']['count']:
        raise ValueError('unexpected copies of the route description')
    for name in repeated:
        clauses = nodes[name]['route_acceptance'][route]
        clauses[clauses.index(description['old'])] = description['new']
    if [r['atom'] for r in plan['records']] != list(nodes):
        raise ValueError('the plan must treat every record of the route once')
    changes = {(t['field'], t['old']): t['new'] for t in plan['texts']}
    used = Counter()

    def rewrite(field, text):
        if (field, text) not in changes:
            return text
        used[field, text] += 1
        return changes[field, text]

    lines = plan['lines']
    for record in plan['records']:
        state = nodes[record['atom']]['routes'][route]
        refs = state['closure_evidence']
        dropped = record.get('dropped_evidence', [])
        if any(source not in {r['source'] for r in refs} for source in dropped):
            raise ValueError('unknown evidence to replace on ' + record['atom'])
        refs = [dict(r, sections=rewrite('ref.sections', r['sections']), scope=rewrite('ref.scope', r['scope']))
                for r in refs if r['source'] not in dropped]
        for field in ('closure_note', 'next_action', 'remaining_condition'):
            if state.get(field):
                state[field] = rewrite(field, state[field])
        state['hypothesis_checks'] = (
            [record['transfer_check'], record['domain'], record['second_transfer']] + [lines[name] for name in record['hypotheses']]
            + [rewrite('hypothesis_checks', text) for text in state['hypothesis_checks']])
        state['excluded_claims'] = ([rewrite('excluded_claims', text) for text in state['excluded_claims']]
                                    + [lines[name] for name in record['exclusions']])
        state['closure_evidence'] = refs + spin_references(record['evidence'], ids)
        if 'status_review' in record:
            field = ('completion' if state['status'] == 'complete' else 'partial') + '_status_review'
            if field in state:
                state['prior_' + field] = state[field]
            state[field] = ids[record['status_review']]
    if used != Counter({(t['field'], t['old']): t['count'] for t in plan['texts']}):
        raise ValueError('a text change of the plan does not match the frozen records')
    previous = ledger['route_assessment_scopes'][route]
    ledger['route_assessment_scopes'][route] = {
        'prior_scope_before_overlap_spin': previous,
        'spin': 'Majorana field antiperiodic on all four axes. Links periodic. Limits on tori with equal sides.',
        'availability_basis': 'Previous pins retained. The transfer notes of two model families, the criterion and the '
                              'reviews are added. Evidence that concerns the former spin only is replaced where the plan says so.',
        'assessed_main': ledger['assessed_main'],
        'latest_scope_review_commit': plan['packets']['pr854']['commit'],
    }


def spin_words(ledger, route='adjoint_overlap'):
    """Old names of the former spin that survive in a record. Source identifiers are not text."""
    found = []
    for name, node in spin_nodes(ledger).items():
        state = node['routes'][route]
        texts = [state['closure_note'], state['next_action'], state.get('remaining_condition', '')]
        texts += state['hypothesis_checks'] + state['excluded_claims'] + node.get('route_acceptance', {}).get(route, [])[:1]
        texts += [ref[field] for ref in state['closure_evidence'] for field in ('sections', 'scope')]
        shared = set(node['acceptance'])
        found += [(name, text) for text in texts if SPIN_WORDS.search(text) and text not in shared]
    return found


def apply_spin_decision(ledger, plan, ids, entry):
    """Close one leaf by a new proof for the declared spin, with its author and reviewer families."""
    route = plan['route']
    revision = ledger['scoring_revision']
    part, weight = next((p, w) for m in ledger['milestones'] for p, w in atomic_entries(m) if p['id'] == entry['atom'])
    state = part['routes'][route]
    sources = {s['id']: s for s in spin_relabel(ledger, 'assessed_main')['evidence']}
    if state['status'] != entry['prior_status'] or grade_of(state) != Fraction(1, 2) or not on_main(state, sources):
        raise ValueError('expected a default partial record before the decision on ' + entry['atom'])
    reviews = [{'source': ids[r['source']], 'sections': r['sections'],
                'scope': 'Separate scope review of ' + entry['atom'] + ' by ' + r['reviewer']['name'] + ' ('
                         + r['reviewer']['family'] + '). ' + r['decision']} for r in entry['reviews']]
    refs = (spin_references(entry['evidence'] + entry['review_evidence'], ids) + reviews
            + [{'source': ids[plan['criterion_scope']], 'sections': '8',
                'scope': 'The lines that a record of this route must carry. It decides nothing about this completion.'}])
    credit = lambda people: '; '.join(p['name'] + ' (' + p['family'] + ')' for p in people)
    lines = plan['lines']
    complete = {
        'status': 'complete',
        'closure_note': ' '.join([entry['finding']] + [f'Clause {i}. {text}' for i, text in enumerate(entry['clauses'], 1)]),
        'closure_evidence': refs,
        'hypothesis_checks': [
            'Majorana field antiperiodic on all four axes. This is a new proof for this spin and not a transfer of '
            'the former partial result.', entry['domain']] + [lines[name] for name in entry['hypotheses']]
            + entry['further_hypotheses']
            + ['Attribution. ' + entry['attribution'] + 'Authors: ' + credit(entry['authors']) + '. Scope reviewers: '
               + credit(r['reviewer'] for r in entry['reviews']) + '.'],
        'excluded_claims': [lines[name] for name in entry['exclusions']] + entry['further_exclusions'],
        'remaining_condition': '', 'next_action': entry['next'],
        'completion_status_review': reviews[0]['source'],
    }
    part['routes'][route] = complete
    if 'conjunction' in entry:
        claim = entry['conjunction']
        parent = next(m for m in ledger['milestones'] if m['id'] == claim['parent'])
        if (parent['routes'][route]['status'] != 'partial' or entry['atom'] not in {c['id'] for c in parent['credit_parts']}
                or any(child['routes'][route]['status'] != 'complete' for child, _ in part_entries(parent))):
            raise ValueError('incomplete or unrelated parent conjunction for ' + entry['atom'])
        parent['routes'][route] = dict(copy.deepcopy(complete), closure_note=claim['finding'])
    proof = plan['packets'][entry['proof_packet']]['commit']
    revision['proof_decisions'].append({
        **({'parent_closed_by_conjunction': entry['conjunction']['parent']} if 'conjunction' in entry else {}),
        'route': route, 'atom': entry['atom'], 'weight': weight, 'prior_grade': Fraction(1, 2),
        'grade': grade_of(complete), 'proof_commit': proof, 'scope_review': reviews[0]['source'],
        'reviewer': entry['reviews'][0]['reviewer']['name'], 'authors': entry['authors'],
        'scope_reviews': [dict(source=ids[r['source']], sections=r['sections'], reviewer=r['reviewer'])
                          for r in entry['reviews']],
        'cross_family_reading': ids[entry['cross_family_reading']] if entry['cross_family_reading'] else None,
        'attribution': entry['attribution'].strip(),
    })


def overlap_spin_ledger(*, candidate=False, decisions=None, receipt=True):
    """Replay map 1.12.0 from the frozen publication: first the transfer, then each decision.

    decisions limits the number of new decisions. Zero gives the neutral revision. Without receipt the result is
    the ledger that the implementation reviewer reads.
    """
    if SPIN_MAIN is None and not candidate:
        raise ValueError('SPIN_MAIN is not set. Map 1.12.0 can be published only from a commit of origin/main that '
                         'contains all its evidence. Use --candidate for a local run before the merge')
    if SPIN_MAIN is not None and candidate:
        raise ValueError('SPIN_MAIN is set, so there is no candidate before the merge')
    plan = spin_plan()
    ledger, old = spin_baseline('ledger.json'), spin_baseline('assessment.json')
    for key, name in (('previous_ledger_blob', 'ledger.json'), ('previous_assessment_blob', 'assessment.json'),
                      ('previous_project_blob', 'project.json')):
        if plan[key] != SPIN_PINS[name]:
            raise ValueError('the plan names another predecessor: ' + key)
    if not ledger['map_version'] == old['map_version'] == plan['inherited_version']:
        raise ValueError('wrong predecessor of map 1.12.0')
    frozen = copy.deepcopy(ledger)
    stages = [dict(stage='before', map_version=ledger['map_version'], **spin_totals(ledger), grade_changes=[])]
    main = plan['base_main'] if candidate else SPIN_MAIN
    prior = ledger['scoring_revision']
    ledger['scoring_revision_history'].append(prior)
    ledger.update(map_version=plan['version'], assessment_date=plan['date'], assessment_timezone=plan['timezone'],
                  assessed_main=main['commit'], assessed_main_tree=main['tree'])
    ledger['review_scope'] += plan['review_scope']
    revision = ledger['scoring_revision'] = {
        'from_map_version': plan['inherited_version'], 'to_map_version': plan['version'],
        'kind': 'graded_overlap_spin', 'date': plan['date'], 'timezone': plan['timezone'],
        'human_operator': plan['human_operator'], 'implementation_author': plan['implementation_author'],
        'review_status': 'pending', 'distinct_code_review': 'pending',
        'parent_commit': main['commit'], 'previous_assessed_main': frozen['assessed_main'],
        'previous_ledger_blob': SPIN_PINS['ledger.json'],
        'previous_assessment_path': 'history/map_1_11_0_mixed/assessment.json',
        'previous_assessment_blob': SPIN_PINS['assessment.json'], 'criteria_and_decisions_blob': SPIN_PLAN,
        'previous_route_scores_rational': old['route_scores_rational'],
        'previous_main_only_route_scores_rational': old['main_only_route_scores_rational'],
        'accounting_change_reason': plan['reason'], 'prior_graded_revision': prior, 'proof_decisions': [],
    }
    ids = spin_evidence(ledger, plan, candidate)
    revision.update(
        criteria=ids[plan['criterion']], scope_review=ids[plan['criterion_scope']],
        criterion_author=plan['criterion_author'],
        criterion_reviews=[dict(r, source=ids[r['source']]) for r in plan['criterion_reviews']],
        retention_reviews=[dict(r, review=ids[r['review']], notes=[dict(n, source=ids[n['source']]) for n in r['notes']])
                           for r in plan['retention_reviews']],
        reading=plan['reading'], not_opened=plan['not_opened'], only_searched=plan['only_searched'])
    if candidate:
        waiting = [p for p in plan['packets'].values() if not p['on_base_main']]
        revision['publication'] = {
            'state': 'local candidate before the merge, not published',
            'expected_on_main': [{'commit': p['commit'], 'pull_request': p['pull_request'],
                                  'paths': [i['path'] for i in p['sources'].values()]} for p in waiting],
            'main_only_basis': ('The main-only totals count these sources as merged. The diagnostic without them '
                                'tests the proposed spin without its criterion. It leaves the frozen 1.11.0 intact.'),
        }
    apply_spin_transfer(ledger, plan, ids)
    if spin_words(ledger):
        raise ValueError('an old name of the former spin survives on ' + spin_words(ledger)[0][0])
    changes = spin_grade_changes(frozen, ledger)
    stages.append(dict(stage='transfer', map_version=plan['version'], **spin_totals(ledger), grade_changes=changes))
    for entry in plan['decisions'][:decisions]:
        before = copy.deepcopy(ledger['milestones'])
        apply_spin_decision(ledger, plan, ids, entry)
        stages.append(dict(stage='decision ' + entry['atom'], map_version=plan['version'], **spin_totals(ledger),
                           grade_changes=spin_grade_changes({'milestones': before}, ledger)))
    revision['stages'] = stages
    if receipt and SPIN_CODE_REVIEW is not None:
        revision.update(review_status='accepted', distinct_code_review='accepted',
                        implementation_review=dict(SPIN_CODE_REVIEW))
    return ledger


def validate_overlap_spin(ledger, *, candidate=False):
    """Require the frozen predecessor, a neutral transfer, the listed decisions and nothing else."""
    try:
        if 'publication' in ledger['scoring_revision'] and not candidate:
            raise ValueError('this ledger is a local candidate before the merge of its evidence, not a publication. '
                             'Use --candidate to check it')
        old, before, project = (spin_baseline(name) for name in ('ledger.json', 'assessment.json', 'project.json'))
        errors = validate_spectral_sources(old)
        if errors:
            return errors
        if (exact_json(assess_graded(old)) + '\n').encode() != (SPIN_BASE / 'assessment.json').read_bytes():
            raise ValueError('predecessor does not replay byte for byte')
        if exact_json(ledger) != exact_json(overlap_spin_ledger(candidate=candidate)):
            raise ValueError('unexpected change to inputs, texts, grades, decisions or receipt')
        plan = spin_plan()
        root = HERE.parents[1]
        pins = runpy.run_path(str(HERE / 'published_pin.py'))
        source = project['milestone_source']
        pins['verify'](json.loads((root / 'coordination/overlap_mixed_assessment_pin_1_11.json').read_bytes()),
                       source['commit'], source['assessment_path'], source['assessment_blob'],
                       (SPIN_BASE / 'assessment.json').read_bytes())
        for packet in plan['packets'].values():
            for item in packet['sources'].values():
                if git_blob((root / item['path']).read_bytes()) != item['blob_sha']:
                    raise ValueError('reviewed evidence changed: ' + item['path'])
        if not candidate:
            pins['verify_spin_sources'](plan, SPIN_MAIN)
        neutral = overlap_spin_ledger(candidate=candidate, decisions=0)
        spin_neutrality(old, neutral, plan)
        spin_retention(neutral)
        # Keep the specific scientific diagnostics available after a receipt has been installed.
        if SPIN_CODE_REVIEW is not None:
            reviewed = pins['verify_review'](SPIN_CODE_REVIEW, spin=True)
            spin_reviewed_bytes(reviewed, pins['SPIN_SOURCES_PIN'])
        stages = ledger['scoring_revision']['stages']
        after = assess_graded(ledger)
        for key in ('route_scores_rational', 'main_only_route_scores_rational', 'headline_score_rational'):
            if stages[0][key] != before[key] or stages[-1][key] != after[key]:
                raise ValueError('a stage disagrees with the assessment: ' + key)
        if [s['stage'] for s in stages] != ['before', 'transfer'] + ['decision ' + d['atom'] for d in plan['decisions']]:
            raise ValueError('wrong list of stages')
        decisions = ledger['scoring_revision']['proof_decisions']
        sources = {s['id']: s for s in spin_relabel(ledger, 'assessed_main')['evidence']}
        leaves = {p['id']: p for m in ledger['milestones'] for p, _ in atomic_entries(m)}
        for item in decisions:
            state = leaves[item['atom']]['routes'][item['route']]
            refs = [sources[r['source']] for r in state['closure_evidence']]
            reviews = {r['source'] for r in item['scope_reviews']}
            if (state['status'] != 'complete' or not on_main(state, sources) or not state['excluded_claims']
                    or not any(r['kind'] == 'proof_note' and r['commit'] == item['proof_commit'] for r in refs)
                    or not reviews or not reviews <= {r['id'] for r in refs if r['kind'] == 'scope_review'}):
                raise ValueError('missing analytic proof, scope review or exclusions on ' + item['atom'])
        for route in before['route_scores']:
            delta = sum(d['weight'] * (d['grade'] - d['prior_grade']) for d in decisions if d['route'] == route)
            lost = sum(c['weight'] * (c['grade'] - c['previous_grade']) for c in stages[1]['grade_changes'] if c['route'] == route)
            for key in ('route_scores', 'main_only_route_scores'):
                if after[key][route] != before[key][route] + lost + delta:
                    raise ValueError('unexplained change in ' + key + ' for ' + route)
        return []
    except (KeyError, OSError, AttributeError, ValueError, TypeError, IndexError, StopIteration) as exc:
        return ['spin refinement: ' + str(exc)]


def spin_reviewed_bytes(reviewed, sources_pin):
    """The accepted plan, sources, ledger and assessment are those of the reviewed commit, up to the receipt."""
    folder = 'n1/milestones/'
    if (reviewed[folder + 'overlap_spin_1_12.json'] != SPIN_PLAN
            or reviewed[sources_pin] != git_blob((HERE / Path(sources_pin).name).read_bytes())):
        raise ValueError('the reviewer read another plan or another pin of the sources')
    bare = overlap_spin_ledger(receipt=False)
    for name, content in (('ledger.json', bare), ('assessment.json', assess(bare))):
        if git_blob((exact_json(content) + '\n').encode()) != reviewed[folder + name]:
            raise ValueError('the reviewer read another ' + name)


def spin_neutrality(old, neutral, plan):
    """The transfer may change only the text and evidence of its own route."""
    route = plan['route']
    before, after = spin_nodes(old), spin_nodes(neutral)
    if list(before) != list(after):
        raise ValueError('the list of gates changed')
    for name, node in before.items():
        new = after[name]
        if node.keys() != new.keys():
            raise ValueError('changed fields on ' + name)
        for key in node.keys() - {'routes', 'route_acceptance', 'credit_parts'}:
            if node[key] != new[key]:
                raise ValueError('changed ' + key + ' on ' + name)
        for key in ('routes', 'route_acceptance'):
            others = [{r: v for r, v in n.get(key, {}).items() if r != route} for n in (node, new)]
            if exact_json(others[0]) != exact_json(others[1]):
                raise ValueError('changed another route on ' + name)
        state, fresh = node['routes'][route], new['routes'][route]
        if state['status'] != fresh['status'] or grade_of(state) != grade_of(fresh) or 'grade' in fresh:
            raise ValueError('changed the status of ' + name)
        required = [plan['lines']['H1']] + [plan['lines'][k] for k in ('X1', 'X2', 'X4')]
        if (not set(required) <= set(fresh['hypothesis_checks'] + fresh['excluded_claims'])
                or not {plan['lines']['H2'], plan['lines']['H2_center']} & set(fresh['hypothesis_checks'])):
            raise ValueError('missing hypothesis line on ' + name)
    for key in ('categories', 'scoring', 'priority_queue', 'unscored_guardrails', 'completion_target'):
        if exact_json(old[key]) != exact_json(neutral[key]):
            raise ValueError('changed ' + key)
    if [r for r in old['routes'] if r['id'] != route] != [r for r in neutral['routes'] if r['id'] != route]:
        raise ValueError('changed the description of another route')


def spin_retention(neutral):
    """Compare the statuses with the counts of each review group, and require its review on every record."""
    route, seen = 'adjoint_overlap', []
    parts = {p['id']: p['routes'][route]['status'] for m in neutral['milestones'] for p, _ in atomic_entries(m)}
    for group in neutral['scoring_revision']['retention_reviews']:
        for letter in group['letters']:
            seen.append(letter)
            counted = Counter(status for name, status in parts.items() if name[0] == letter)
            if counted != Counter({k: v for k, v in group['leaves'][letter].items() if v}):
                raise ValueError('the leaf counts disagree with the review of group ' + letter)
        for name, node in spin_nodes(neutral).items():
            if name[0] in group['letters'] and group['review'] not in {
                    r['source'] for r in node['routes'][route]['closure_evidence']}:
                raise ValueError('missing group review on ' + name)
    if sorted(seen) != sorted({name[0] for name in parts}):
        raise ValueError('a category has no group review')


def print_spin_stages(ledger):
    """The totals before the revision, after the transfer and after each decision."""
    value = lambda record: exact_decimal(Fraction(record['numerator'], record['denominator']))
    for stage in ledger['scoring_revision']['stages']:
        print(exact_json({
            'stage': stage['stage'], 'map': stage['map_version'],
            'route_scores': {r: value(v) for r, v in stage['route_scores_rational'].items()},
            'main_only': {r: value(v) for r, v in stage['main_only_route_scores_rational'].items()},
            'completed_weight': {r: value(v) for r, v in stage['completed_weight_rational'].items()},
            'headline': value(stage['headline_score_rational']), 'coverage': value(stage['cross_route_coverage_rational']),
            'grade_changes': [f'{c["route"]} {c["atom"]}: {grade_label(c["previous_grade"])} to {grade_label(c["grade"])}'
                              for c in stage['grade_changes']],
        }, indent=None))


def direct_evidence_audit(ledger):
    """Count each positive-grade leaf once, including fractional nested budgets."""
    sources = {s['id']: s for s in ledger['evidence']}
    results = {}
    for route in (r['id'] for r in ledger['routes']):
        gaps = {'empty': {}, 'no_proof_note': {}}
        for item in ledger['milestones']:
            for leaf, weight in atomic_entries(item):
                state = leaf['routes'][route]
                credit = grade_of(state) * weight
                if not credit:
                    continue
                kinds = {sources[r['source']]['kind'] for r in state['closure_evidence']}
                if not kinds:
                    gaps['empty'][leaf['id']] = credit
                if 'proof_note' not in kinds:
                    gaps['no_proof_note'][leaf['id']] = credit
        results[route] = {k: {'atoms': sorted(v), 'credit': rational_record(sum(v.values(), Fraction()))}
                          for k, v in gaps.items()}
    return results


def require_direct_proofs(ledger):
    audit = direct_evidence_audit(ledger)
    for route in ACTIVE_ROUTES:
        if audit[route]['no_proof_note']['atoms']:
            raise ValueError('positive grade without direct analytic evidence on ' + route)
    return audit


def prepare_spectral_evidence(ledger, plan, ids, review):
    """Append the separately reviewed partial basis. Preserve all old evidence and grades."""
    sources = {s['id']: s for s in ledger['evidence']}
    for key, source in plan['retained_references'].items():
        item = sources[source]
        if (item['availability'] != 'assessed_main' or key in ids
                or git_blob((HERE.parents[1] / item['path']).read_bytes()) != item['blob_sha']):
            raise ValueError('invalid retained source ' + key)
        ids[key] = source
    nodes = {p['id']: p for m in ledger['milestones'] for p, _ in atomic_entries(m)}
    seen = set()
    for entry in plan['partial_evidence'] + plan['decisions']:
        atom, route = entry['atom'], entry['route']
        if (route, atom) in seen or route not in ACTIVE_ROUTES:
            raise ValueError('duplicate or inactive evidence decision')
        seen.add((route, atom))
        state = nodes[atom]['routes'][route]
        if state['status'] != 'partial' or 'grade' in state:
            raise ValueError('expected a default partial before adding references')
        refs = state['closure_evidence']
        held = {r['source'] for r in refs}
        for key in entry['references']:
            if not key.startswith('overlap_' if route == 'adjoint_overlap' else 'wilson_'):
                raise ValueError('other route used for source ' + key)
            if ids[key] not in held:
                refs.append({'source': ids[key], 'sections': 'Full note',
                             'scope': atom + ' within its stated mass and volume domain only.'})
                held.add(ids[key])
        refs.append({'source': review, 'sections': entry['scope_section'],
                     'scope': 'Independent decision on ' + route + ' ' + atom + '.'})
        if 'claim' in entry:
            state['closure_note'] = entry['claim']
            state['remaining_condition'] = entry['remainder']
            state['next_action'] = entry['remainder']
            state['excluded_claims'].append('This partial result leaves the following work. ' + entry['remainder'])
            state['hypothesis_checks'].append(
                'Use only the cited family on its own regulator, mass and periods. See scope section '
                + entry['scope_section'] + ' and the evidence schedule.')
        if not on_main(state, sources) or not any(sources[r['source']]['kind'] == 'proof_note' for r in refs):
            raise ValueError('missing direct main proof on ' + atom)
    if not {(r, mid + suffix) for r in ACTIVE_ROUTES for mid in plan['criteria']
            for suffix in ('.1', '.2')} <= seen:
        raise ValueError('missing review of an inherited split state')
    require_direct_proofs(ledger)


def local_products_ledger(with_proofs=True):
    return refined_ledger(
        with_proofs, product_baseline, PRODUCT_PINS, product_plan(), PRODUCT_PLAN, PRODUCT_CODE_REVIEW,
        '1.9.0', 'local_products', ' Map 1.9.0 distinguishes local singlet distributions, the first '
        'transformation on those products and multiple current collisions.')


def ordered_ward_ledger(with_proofs=True):
    return refined_ledger(
        with_proofs, ward_baseline, WARD_PINS, ward_plan(), WARD_PLAN, WARD_CODE_REVIEW,
        '1.10.0', 'ordered_ward', ' Map 1.10.0 distinguishes covariant difference products, repeated '
        'breakings, local displacement, the bracket comparison and joint ordered responses.')


def refined_ledger(with_proofs, baseline, pins, plan, plan_blob, receipt, version, name, scope,
                   *, references_only=False):
    """Replay a reviewed predecessor before applying any new proof decisions."""
    ledger = baseline('ledger.json')
    old = baseline('assessment.json')
    suffix = version.rsplit('.', 1)[0].replace('.', '_')
    previous = ledger['map_version']
    if previous != old['map_version'] or previous != plan['inherited_version']:
        raise ValueError('wrong refinement predecessor')
    split_physical(ledger, plan)
    prior = ledger['scoring_revision']
    ledger['scoring_revision_history'].append(prior)
    ledger.update(map_version=version, assessment_date=plan['date'], assessment_timezone='UTC')
    ledger['review_scope'] += scope
    revision = ledger['scoring_revision'] = {
        'from_map_version': previous, 'to_map_version': version,
        'kind': 'graded_' + name, 'date': plan['date'], 'timezone': 'UTC',
        'human_operator': 'Li Botao', 'implementation_author': 'OpenAI Codex GPT-6 /root',
        'review_status': 'pending', 'distinct_code_review': 'pending',
        'parent_commit': plan['main'], 'previous_assessed_main': ledger['assessed_main'],
        'previous_ledger_blob': pins['ledger.json'],
        'previous_assessment_path': 'history/map_' + previous.replace('.', '_') + '/assessment.json',
        'previous_assessment_blob': pins['assessment.json'],
        'criteria_and_decisions_blob': plan_blob,
        'previous_route_scores_rational': old['route_scores_rational'],
        'previous_main_only_route_scores_rational': old['main_only_route_scores_rational'],
        'accounting_change_reason': plan['reason'],
        'prior_graded_revision': prior, 'proof_decisions': [],
    }
    if not with_proofs:
        return ledger
    ledger.update(assessed_main=plan['main'], assessed_main_tree=plan['tree'])
    ids = physical_evidence(ledger, plan)
    review = ids[name + '_scope_' + suffix]
    revision.update(criteria=ids[name + '_' + suffix], scope_review=review,
                    criterion_reviewer=plan['criterion_reviewer'])
    if version == '1.11.0':
        prepare_spectral_evidence(ledger, plan, ids, review)
        if references_only:
            return ledger
    apply_physical_decisions(ledger, plan, ids, review)
    if receipt is not None:
        revision.update(review_status='accepted', distinct_code_review='accepted',
                        implementation_review=dict(receipt))
    return ledger


def validate_local_products(ledger):
    return validate_refinement(
        ledger, PRODUCT_BASE, product_baseline, validate_physical, product_plan,
        local_products_ledger, PRODUCT_CODE_REVIEW, 'products', 'physical_assessment_pin_1_8.json')


def validate_ordered_ward(ledger):
    return validate_refinement(
        ledger, WARD_BASE, ward_baseline, validate_local_products, ward_plan,
        ordered_ward_ledger, WARD_CODE_REVIEW, 'ward', 'local_products_assessment_pin_1_9.json')


def validate_spectral_sources(ledger):
    return validate_refinement(
        ledger, SPECTRAL_BASE, spectral_baseline, validate_ordered_ward, spectral_plan,
        spectral_sources_ledger, SPECTRAL_CODE_REVIEW, 'spectral', 'ordered_ward_assessment_pin_1_10.json')


def validate_refinement(ledger, folder, baseline, validate_prior, read_plan, replay, receipt, kind, proof):
    """Require the entire predecessor, a neutral split and the reviewed decision list."""
    try:
        old = baseline('ledger.json')
        before = baseline('assessment.json')
        project = baseline('project.json')
        errors = validate_prior(old)
        if errors:
            return errors
        if (exact_json(assess_graded(old)) + '\n').encode() != (folder / 'assessment.json').read_bytes():
            raise ValueError('predecessor does not replay byte for byte')
        if exact_json(ledger) != exact_json(replay()):
            raise ValueError('unexpected change to inputs, criteria, grades, decisions or receipt')
        pins = runpy.run_path(str(HERE / 'published_pin.py'))
        source = project['milestone_source']
        root = HERE.parents[1]
        pins['verify'](json.loads((root / 'coordination' / proof).read_bytes()),
                       source['commit'], source['assessment_path'], source['assessment_blob'],
                       (folder / 'assessment.json').read_bytes())
        if receipt is not None:
            pins['verify_review'](receipt, **{kind: True})
        plan = read_plan()
        for packet in plan['packets'].values():
            for item in packet['sources'].values():
                if git_blob((root / item['path']).read_bytes()) != item['blob_sha']:
                    raise ValueError('reviewed evidence changed: ' + item['path'])
        neutral = assess_graded(replay(False), frozen_availability=True)
        after = assess_graded(ledger)
        if kind == 'spectral':
            pins['verify_means_inputs'](means_plan())
            if MEANS_CODE_REVIEW is not None:
                pins['verify_review'](MEANS_CODE_REVIEW, means=True)
            pins['verify_step_inputs'](step_plan())
            if STEP_CODE_REVIEW is not None:
                pins['verify_review'](STEP_CODE_REVIEW, step=True)
            pins['verify_trajectory_inputs'](trajectory_plan())
            if TRAJECTORY_CODE_REVIEW is not None:
                pins['verify_review'](TRAJECTORY_CODE_REVIEW, trajectory=True)
            pins['verify_induction_inputs'](induction_plan())
            if INDUCTION_CODE_REVIEW is not None:
                pins['verify_review'](INDUCTION_CODE_REVIEW, induction=True)
            pins['verify_witness_inputs'](witness_plan())
            if WITNESS_CODE_REVIEW is not None:
                pins['verify_review'](WITNESS_CODE_REVIEW, witness=True)
            pins['verify_mass_inputs'](mass_plan())
            if MASS_CODE_REVIEW is not None:
                pins['verify_review'](MASS_CODE_REVIEW, mass=True)
            pins['verify_mixed_inputs'](mixed_plan())
            if MIXED_CODE_REVIEW is not None:
                pins['verify_review'](MIXED_CODE_REVIEW, mixed=True)
            prepared = replay(references_only=True)
            check = assess_graded(prepared)
            for key in ('route_scores', 'main_only_route_scores', 'route_credit_breakdown', 'categories',
                        'cross_route_coverage', 'main_only_cross_route_coverage', 'atomic_status_counts',
                        'grade_counts', 'refined_milestones', 'status_counts'):
                if neutral[key] != check[key]:
                    raise ValueError('evidence-only step affected ' + key)
            if receipt is not None and receipt['reviewer'] != '/root/map111_implementation':
                raise ValueError('unexpected spectral implementation reviewer')
            audit = after['direct_evidence_audit']
            for route in ACTIVE_ROUTES:
                if audit['live'][route]['no_proof_note']['atoms']:
                    raise ValueError('direct proof missing on ' + route)
        for key in ('route_scores', 'main_only_route_scores', 'route_credit_breakdown', 'status_counts',
                    'cross_route_coverage', 'main_only_cross_route_coverage', 'headline_score',
                    'main_only_headline_score', 'explicit_grade_count'):
            if neutral[key] != before[key]:
                raise ValueError('subdivision changed ' + key)
        if [c['scores'] for c in neutral['categories']] != [c['scores'] for c in before['categories']]:
            raise ValueError('subdivision changed a category score')
        count = before['atomic_gate_count'] + len(plan['criteria'])
        if (neutral['atomic_gate_count'], after['atomic_gate_count']) != (count, count):
            raise ValueError('wrong number of refined gates')
        sources = {src['id']: src for src in ledger['evidence']}
        leaves = {p['id']: p for m in ledger['milestones'] for p, _ in atomic_entries(m)}
        if len(sources) != len(ledger['evidence']) or len(leaves) != count:
            raise ValueError('duplicate evidence or gate identifier')
        for m in ledger['milestones']:
            if sum(w for _, w in atomic_entries(m)) != m['weight']:
                raise ValueError('incorrect budget for ' + m['id'])
        decisions = ledger['scoring_revision']['proof_decisions']
        if len({(it['route'], it['atom']) for it in decisions}) != len(decisions):
            raise ValueError('duplicate scientific decision')
        for item in decisions:
            state = leaves[item['atom']]['routes'][item['route']]
            refs = [sources[r['source']] for r in state['closure_evidence']]
            if (state['status'] != 'complete' or not on_main(state, sources) or not state['hypothesis_checks']
                    or not any(r['kind'] == 'proof_note' and r['commit'] == item['proof_commit'] for r in refs)
                    or not any(r['kind'] == 'scope_review' and r['id'] == item['scope_review'] for r in refs)
                    or not state['excluded_claims']):
                raise ValueError('missing analytic proof, scope review or hypothesis checks')
        for route in before['route_scores']:
            accepted = [it for it in decisions if it['route'] == route]
            delta = sum(it['weight'] * (it['grade'] - it['prior_grade']) for it in accepted)
            for key in ('route_scores', 'main_only_route_scores'):
                if after[key][route] != before[key][route] + delta:
                    raise ValueError('unexplained change in ' + key)
            if (after['route_credit_breakdown'][route]['completed_weight']
                    != before['route_credit_breakdown'][route]['completed_weight'] + sum(it['weight'] for it in accepted)):
                raise ValueError('incorrect completed weight for ' + route)
        return []
    except (KeyError, OSError, AttributeError, ValueError, TypeError, IndexError, ZeroDivisionError) as exc:
        return [kind + ' refinement: ' + str(exc)]


def assess_graded(ledger, *, frozen_availability=False):
    """Route score = sum of weight x grade over atomic route records (graded_v1)."""
    if any(s['availability'] == 'expected_main' for s in ledger['evidence']):
        # A local candidate. The declared totals count the waiting sources as merged. The
        # diagnostic with them removed concerns only this candidate spin.
        result = assess_graded(spin_relabel(ledger, 'assessed_main'), frozen_availability=frozen_availability)
        today = assess_graded(spin_relabel(ledger, 'open_pull_request'), frozen_availability=frozen_availability)
        result['local_candidate'] = dict(
            ledger['scoring_revision']['publication'],
            main_only_route_scores_before_the_merge_rational=today['main_only_route_scores_rational'])
        return result
    spectral = ledger['map_version'] in LIVE_MAPS
    if spectral and not frozen_availability:
        direct = require_direct_proofs(ledger)
    view = legacy_view(ledger)
    legacy = assess(view)
    sources = {s['id']: s for s in ledger['evidence']}
    routes = [r['id'] for r in ledger['routes']]
    scores = {r: Fraction(0) for r in routes}
    merged = dict(scores)
    completed = dict(scores)
    grade_counts = {r: Counter() for r in routes}
    coverage = Fraction(0)
    main_coverage = Fraction(0)
    explicit = 0
    groups = []
    for group in ledger['categories']:
        items = [m for m in ledger['milestones'] if m['category'] == group['id']]
        group_scores = {r: Fraction(0) for r in routes}
        group_atomic_count = 0
        for m in items:
            for part, weight in atomic_entries(m):
                group_atomic_count += 1
                best = best_main = Fraction(0)
                for route, state in part['routes'].items():
                    grade = grade_of(state)
                    explicit += 'grade' in state
                    grade_counts[route][grade] += 1
                    credit = weight * grade
                    scores[route] += credit
                    group_scores[route] += credit
                    if state['status'] == 'complete':
                        completed[route] += weight
                    best = max(best, grade)
                    live = spectral and not frozen_availability and route in ACTIVE_ROUTES
                    if (on_main if live else historical_on_main)(state, sources):
                        merged[route] += credit
                        best_main = max(best_main, grade)
                coverage += weight * best
                main_coverage += weight * best_main
        groups.append({'id': group['id'], 'title': group['title'], 'count': len(items),
                       'budget': group['weight'], 'scores': group_scores,
                       'atomic_gate_count': group_atomic_count})
    refined = legacy['refined_milestones']
    for m in ledger['milestones']:
        if 'credit_parts' not in m:
            continue
        record = refined[m['id']]
        record['route_credit'] = {r: route_credit(m, r, sources, graded=True) for r in routes}
        record['route_credit_rational'] = {r: rational_record(record['route_credit'][r]) for r in routes}
        record['atomic_part_route_grades'] = {
            part['id']: {route: grade_label(grade_of(state)) for route, state in part['routes'].items()}
            for part, _ in atomic_entries(m)}
        for part, _ in part_entries(m):
            if 'credit_parts' in part:
                nested = record['nested_refinements'][part['id']]
                nested['route_credit'] = {r: route_credit(part, r, sources, graded=True) for r in routes}
                nested['route_credit_rational'] = {r: rational_record(nested['route_credit'][r]) for r in routes}
    result = {
        'map_version': ledger['map_version'], 'assessment_date': ledger['assessment_date'],
        'scoring_rule': GRADED_RULE,
        'milestone_count': legacy['milestone_count'], 'total_points': legacy['total_points'],
        'route_scores': scores, 'main_only_route_scores': merged,
        'headline_score': max(scores.values()), 'main_only_headline_score': max(merged.values()),
        'cross_route_coverage': coverage, 'main_only_cross_route_coverage': main_coverage,
        'categories': groups,
        'status_counts': legacy['status_counts'],
        'scope': ('Graded proof-obligation accounting under this map: each atomic route record earns its weight '
                  'times its grade. No probability, duration, or fraction of known proof length is inferred.'),
        'schema_version': 2,
        'atomic_gate_count': legacy['atomic_gate_count'],
        'atomic_status_counts': legacy['atomic_status_counts'],
        'route_scores_rational': {r: rational_record(scores[r]) for r in routes},
        'main_only_route_scores_rational': {r: rational_record(merged[r]) for r in routes},
        'headline_score_rational': rational_record(max(scores.values())),
        'route_credit_breakdown': {r: {'completed_weight': completed[r],
                                       'graded_incomplete_credit': scores[r] - completed[r]} for r in routes},
        'grade_counts': {r: {grade_label(g): grade_counts[r][g] for g in reversed(GRADES)} for r in routes},
        'explicit_grade_count': explicit,
        'assessment_state': 'proposed' if ledger['scoring_revision']['review_status'] == 'pending' else 'reviewed',
        'scoring_revision': ledger['scoring_revision'],
        'refined_milestones': refined,
    }
    if 'assessment_updates' in legacy:
        result['assessment_updates'] = legacy['assessment_updates']
    predecessors = {'1.8.0': physical_baseline, '1.9.0': product_baseline, '1.10.0': ward_baseline}
    predecessors.update({'1.11.0': spectral_baseline, '1.12.0': spin_baseline, '1.13.0': grade_baseline})
    if is_incremental_grade_map(ledger['map_version']):
        version = ledger['map_version']
        predecessors[version] = lambda name: transition_baseline(name, version=version)
    if spectral and not frozen_availability:
        result['direct_evidence_audit'] = {
            'active_routes': list(ACTIVE_ROUTES),
            'historical_routes': [r for r in routes if r not in ACTIVE_ROUTES],
            'frozen': direct_evidence_audit(predecessors[ledger['map_version']]('ledger.json')), 'live': direct,
        }
    if ledger['map_version'] in predecessors:
        # Keep historical parent reassessments intact. Audit only the current increment here.
        previous = predecessors[ledger['map_version']]
        old = previous('assessment.json')
        for key in ('graded_status_reassessments', 'main_publication'):
            result[key] = old[key]
        changes = ledger['scoring_revision']['proof_decisions']
        result['physical_supplier_audit'] = {
            'no_new_proof_route_scores_rational': old['route_scores_rational'],
            'no_new_proof_main_only_route_scores_rational': old['main_only_route_scores_rational'],
            'accounting_only_score_increment_rational': {r: rational_record(0) for r in routes},
            'new_mathematical_score_increment_rational': {
                r: rational_record(sum(d['weight'] * (d['grade'] - d['prior_grade'])
                                       for d in changes if d['route'] == r)) for r in routes},
        }
        if ledger['map_version'] in {'1.28.0','1.35.0'}:
            audit = result['physical_supplier_audit']
            for status, key in (('partial', 'scope_grade_score_increment_rational'),
                                ('complete', 'new_mathematical_score_increment_rational')):
                audit[key] = {
                    r: rational_record(sum(d['weight'] * (d['grade'] - d['prior_grade'])
                        for d in changes if d['route'] == r and d['status'] == status)) for r in routes}
            audit['completed_weight_increment_rational'] = {
                r: rational_record(completed[r] - old['route_credit_breakdown'][r]['completed_weight'])
                for r in routes}
        elif is_completion_map(ledger['map_version']):
            # A completion's actual new proof pays only its previously unearned graded
            # share; its full atomic weight moves into completed credit.
            audit = result['physical_supplier_audit']
            audit['scope_grade_score_increment_rational'] = {r: rational_record(0) for r in routes}
            audit['completed_weight_increment_rational'] = {
                r: rational_record(completed[r] - old['route_credit_breakdown'][r]['completed_weight'])
                for r in routes}
        elif ledger['map_version'] == '1.13.0' or is_incremental_grade_map(ledger['map_version']):
            # A separately reviewed grade reassessment is neither a complete
            # proof decision nor a change to the scoring rule.
            audit = result['physical_supplier_audit']
            audit['scope_grade_score_increment_rational'] = audit['new_mathematical_score_increment_rational']
            audit['new_mathematical_score_increment_rational'] = {r: rational_record(0) for r in routes}
        if ledger['map_version'] == '1.12.0':
            # The effect of the new spin alone is a computed stage and not a declared zero.
            audit, stages = result['physical_supplier_audit'], ledger['scoring_revision']['stages']
            for key in ('route_scores_rational', 'main_only_route_scores_rational'):
                audit['no_new_proof_' + key] = stages[1][key]
            value = lambda record: Fraction(record['numerator'], record['denominator'])
            audit['accounting_only_score_increment_rational'] = {
                r: rational_record(value(stages[1]['route_scores_rational'][r]) - value(old['route_scores_rational'][r]))
                for r in routes}
        return result
    reviewed = [(part, weight, route, state) for milestone in ledger['milestones']
                for part, weight in atomic_entries(milestone) for route, state in part['routes'].items()
                if 'partial_status_review' in state or 'completion_status_review' in state]
    if reviewed:
        migration = json.loads((HERE / 'history/map_1_6_0/ledger.json').read_bytes(), parse_float=Fraction)
        original = {part['id']: part for milestone in migration['milestones'] for part, _ in atomic_entries(milestone)}
        original_sources = {src['id']: src for src in migration['evidence']}
        changes = []
        for part, weight, route, state in reviewed:
            before = original[part['id']]['routes'][route]
            changes.append({'route': route, 'atom': part['id'], 'weight': weight,
                            'previous_status': before['status'], 'status': state['status'],
                            'previous_grade': grade_of(before), 'grade': grade_of(state),
                            'previous_main_only': historical_on_main(before, original_sources),
                            'main_only': historical_on_main(state, sources),
                            'scope_review': state.get('completion_status_review') or state['partial_status_review']})
        result['graded_status_reassessments'] = changes
    if 'main_publication' in ledger:
        audit = ledger['main_publication']
        frozen = json.loads((HERE / 'history/map_1_6_0/ledger.json').read_bytes(), parse_float=Fraction)
        result['main_publication'] = dict(commit=audit['commit'], reviews=audit['reviews'],
                                          completed_atoms=publication_atoms(ledger, frozen))
    return result


def assess(ledger):
    if is_graded(ledger):
        return assess_graded(ledger)
    sources = {s['id']: s for s in ledger['evidence']}
    routes = [r['id'] for r in ledger['routes']]
    scores = {r: Fraction(0) for r in routes}
    merged = dict(scores)
    groups = []
    counts = {r: Counter() for r in routes}
    atomic_counts = {r: Counter() for r in routes}
    coverage = Fraction(0)
    main_coverage = Fraction(0)
    atomic_count = 0
    for group in ledger['categories']:
        items = [m for m in ledger['milestones'] if m['category'] == group['id']]
        group_scores = {r: Fraction(0) for r in routes}
        group_atomic_count = 0
        for m in items:
            for route, state in m['routes'].items():
                counts[route][state['status']] += 1
            for part, weight in atomic_entries(m):
                atomic_count += 1
                group_atomic_count += 1
                complete_here, main_here = False, False
                for route, state in part['routes'].items():
                    atomic_counts[route][state['status']] += 1
                    if state['status'] != 'complete':
                        continue
                    complete_here = True
                    scores[route] += weight
                    group_scores[route] += weight
                    if all(sources[ref['source']]['availability'] == 'assessed_main'
                           for ref in state['closure_evidence']):
                        merged[route] += weight
                        main_here = True
                if complete_here:
                    coverage += weight
                if main_here:
                    main_coverage += weight
        item = {'id': group['id'], 'title': group['title'], 'count': len(items), 'budget': group['weight'], 'scores': group_scores}
        if ledger['schema_version'] == 2:
            item['atomic_gate_count'] = group_atomic_count
        groups.append(item)
    result = {
        'map_version': ledger['map_version'], 'assessment_date': ledger['assessment_date'],
        'milestone_count': len(ledger['milestones']), 'total_points': sum(g['budget'] for g in groups),
        'route_scores': scores, 'main_only_route_scores': merged,
        'headline_score': max(scores.values()), 'main_only_headline_score': max(merged.values()),
        'cross_route_coverage': coverage, 'main_only_cross_route_coverage': main_coverage,
        'categories': groups,
        'status_counts': {r: {s: counts[r][s] for s in sorted(STATUS)} for r in routes},
        'scope': 'Proof-obligation accounting under this map; no probability, duration, or fraction of known proof length is inferred.',
    }
    if ledger['schema_version'] == 2:
        result.update({
            'schema_version': 2,
            'atomic_gate_count': atomic_count,
            'atomic_status_counts': {r: {s: atomic_counts[r][s] for s in sorted(STATUS)} for r in routes},
            'route_scores_rational': {r: rational_record(scores[r]) for r in routes},
            'headline_score_rational': rational_record(max(scores.values())),
            'assessment_state': 'proposed' if ledger['scoring_revision']['review_status'] == 'pending' else 'reviewed',
            'scoring_revision': ledger['scoring_revision'],
            'refined_milestones': {
                m['id']: {
                    'unchanged_parent_weight': m['weight'],
                    'credit_divisor': m['credit_divisor'],
                    'parent_route_statuses': {r: state['status'] for r, state in m['routes'].items()},
                    'route_credit': {r: route_credit(m, r, sources) for r in routes},
                    'route_credit_rational': {r: rational_record(route_credit(m, r, sources)) for r in routes},
                    'part_route_statuses': {p['id']: {r: state['status'] for r, state in p['routes'].items()}
                                           for p in m['credit_parts']},
                } for m in ledger['milestones'] if 'credit_parts' in m
            },
        })
        updates = post_revision_updates(ledger)
        if updates is not None:
            result['assessment_updates'] = updates
        if ledger['map_version'] in {'1.2.0', '1.3.0', '1.4.0', '1.5.0', '1.6.0'}:
            for m in ledger['milestones']:
                if 'credit_parts' not in m:
                    continue
                result['refined_milestones'][m['id']]['atomic_part_route_statuses'] = {
                    part['id']: {route: state['status'] for route, state in part['routes'].items()}
                    for part, _ in atomic_entries(m)}
                result['refined_milestones'][m['id']]['nested_refinements'] = {
                    part['id']: {
                        'unchanged_parent_weight_rational': rational_record(weight),
                        'credit_divisor': part['credit_divisor'],
                        'parent_route_statuses': {route: state['status'] for route, state in part['routes'].items()},
                        'route_credit': {route: route_credit(part, route, sources) for route in routes},
                        'route_credit_rational': {route: rational_record(route_credit(part, route, sources)) for route in routes},
                        'part_route_statuses': {
                            child['id']: {route: state['status'] for route, state in child['routes'].items()}
                            for child in part['credit_parts']},
                    } for part, weight in part_entries(m) if 'credit_parts' in part}
    return result


def evidence_text(ref, sources):
    src = sources[ref['source']]
    text = f'[{src["path"]}]({src["url"]})'
    if ref['sections']:
        text += f', sections {ref["sections"]}'
    location = 'assessed main' if src['availability'] == 'assessed_main' else f'open pull request #{src["pull_request"]}'
    if src['availability'] == 'expected_main':
        location = f'expected on main with pull request #{src["pull_request"]}'
    text += f' ({location}; {src["kind"].replace("_", " ")})'
    if ref['scope']:
        text += ' — ' + ref['scope']
    return text


def render_credit_parts(milestone, names, sources, graded=False, grade_basis=False):
    out = ['', '**Versioned atomic credit within this unchanged parent:**', '',
           milestone.get('credit_refinement_conjunction', milestone['credit_conjunction']), '',
           'The parent acceptance and original aggregate route records above are retained. '
           'Only complete parts earn their whole declared weight; the parent is not counted again.', '']
    if graded:
        out[-2] = ('The parent acceptance and original aggregate route records above are retained. '
                   'Each leaf part earns its weight times its grade; the parent is not counted again.')
    for part, weight in part_entries(milestone):
        refined = 'credit_parts' in part
        heading = '#' * (3 + part['id'].count('.'))
        out += [f'{heading} {part["id"]}', '',
                f'**{part["title"]} — {weight.numerator}/{weight.denominator} point ({exact_decimal(weight)}).**', '',
                '| Route | Part status | Grade | Earned |' if graded else '| Route | Part status | Earned |',
                '|---|---|---:|---:|' if graded else '|---|---|---:|']
        for route, state in part['routes'].items():
            if graded:
                earned = (route_credit(part, route, sources, graded=True) if refined
                          else weight * grade_of(state))
                grade = 'sum of parts' if refined else grade_label(grade_of(state))
                out.append(f'| {names[route]} | {state["status"]} | {grade} | '
                           f'{exact_decimal(earned)}/{exact_decimal(weight)} |')
                continue
            earned = (route_credit(part, route, sources) if refined
                      else weight if state['status'] == 'complete' else Fraction(0))
            out.append(f'| {names[route]} | {state["status"]} | {exact_decimal(earned)}/{exact_decimal(weight)} |')
        if refined:
            out += ['', '**Retained non-atomic group:** its budget is distributed over the nested atoms below; '
                    'the group adds no separate credit. Its original acceptance and route records remain in force.', '',
                    part['credit_conjunction']]
        out += ['', '**Full part acceptance:**', '']
        out += [f'{index}. {text}' for index, text in enumerate(part['acceptance'], 1)]
        out += ['', '**Scope boundary:** ' + part['scope_boundary'], '',
                '**Part dependencies:** ' + (', '.join(part.get('depends_on_parts', [])) or 'None.')]
        for route, state in part['routes'].items():
            out += ['', f'**{names[route]} part acceptance:**', '']
            out += ['- ' + text for text in part['route_acceptance'][route]]
            out += ['', '**Assessment:** ' + state['closure_note']]
            if grade_basis and 'grade_basis' in state:
                out += ['', 'Nondefault grade basis: ' + state['grade_basis'], '',
                        'Grade review: ' + state['grade_review']['reviewer']]
                out += ['- ' + evidence_text(ref, sources) for ref in state['grade_review']['evidence']]
            if state.get('hypothesis_checks'):
                out += ['', 'Hypothesis checks:', ''] + ['- ' + text for text in state['hypothesis_checks']]
            if state.get('excluded_claims'):
                out += ['', 'Outside this part: ' + '; '.join(state['excluded_claims'])]
            if state.get('remaining_condition'):
                out += ['', 'Remaining condition: ' + state['remaining_condition']]
            out += ['', 'Next action: ' + state['next_action']]
            if state['closure_evidence']:
                out += ['', 'Closure evidence:', '']
                out += ['- ' + evidence_text(ref, sources) for ref in state['closure_evidence']]
        if part.get('evidence'):
            out += ['', 'Supporting evidence:', '']
            out += ['- ' + evidence_text(ref, sources) for ref in part['evidence']]
    return out


def spin_candidate_note(result):
    """A visible warning on every page that a local candidate renders."""
    waiting = result['local_candidate']['expected_on_main']
    return ('**Local candidate, not published.** The files of ' + ', '.join(
        f'pull request #{p["pull_request"]}' for p in waiting) + ' are not on main yet. The totals and the '
        'availability labels below count them as merged. The implementation has no independent review.')


def render_catalog(ledger, result):
    sources = {s['id']: s for s in ledger['evidence']}
    names = {r['id']: r['title'] for r in ledger['routes']}
    out = ['# Complete milestone catalog', '',
           f'**Map {ledger["map_version"]} · {result["milestone_count"]} milestones · {result["total_points"]} points · assessed {ledger["assessment_date"]}.**', '',
           'Generated from [ledger.json](ledger.json). Read [the scoring and revision rules](workflow.md) and [the scope audit](scope_audit.md) before interpreting completion.', '',
           'A milestone receives its whole weight only on routes marked **complete**. Partial, open, and blocked receive zero. Evidence is pinned; an open pull request is explicitly labeled. Dependencies state the intended proof architecture, not a requirement to postpone every preliminary calculation.', '',
           ' | '.join(f'[{g["id"]}: {g["title"]}](#{g["id"].lower()})' for g in ledger['categories']), '']
    graded = is_graded(ledger)
    if ledger['schema_version'] == 2:
        out[6] = ('Each atomic gate receives its whole weight only on routes marked complete. '
                  'Partial, open and blocked atoms receive zero. A refined parent earns only the sum of its complete parts; '
                  'its unchanged original aggregate status does not add a second credit.')
        if graded:
            out[6] = ('Each atomic gate earns its weight times its grade on each route. Default grades: complete 1, '
                      'partial 1/2, open 0, blocked 0. A different grade (partial 1/4 or 3/4; open or blocked 1/4) '
                      'needs a stated basis and sign-off by a reviewer from a different model family than the author. '
                      'A refined parent earns the sum of its parts; its aggregate status adds no second credit. '
                      'Evidence is pinned; an open pull request is explicitly labeled.')
        out += [f'**{result["atomic_gate_count"]} atomic gates within {result["milestone_count"]} stable milestone identifiers.**', '',
                '**Assessment state:** ' + result['assessment_state'] + ('. Scoring revision: ' if graded else
                '. Historical map-refinement record: ') + ledger['scoring_revision']['accounting_change_reason'], '',
                '[Original map 1.0.0 assessment](history/map_1_0_0/assessment.json) · '
                '[B08 refinement and scope](B08_refinement_1_1.md)', '']
        if ledger['map_version'] == '1.2.0':
            out[-2] = ('[Original map 1.0.0 assessment](history/map_1_0_0/assessment.json) · '
                       '[Previous map 1.1.0 assessment](history/map_1_1_0/assessment.json) · '
                       '[B08.2 refinement and scope](B08_refinement_1_2.md)')
        elif ledger['map_version'] == '1.3.0':
            out[-2] = ('[Original map 1.0.0 assessment](history/map_1_0_0/assessment.json) · '
                       '[Previous map 1.1.0 assessment](history/map_1_1_0/assessment.json) · '
                       '[Previous map 1.2.0 assessment](history/map_1_2_0/assessment.json) · '
                       '[Absolute-anchor refinement and scope](B08_refinement_1_3.md)')
        elif ledger['map_version'] == '1.4.0':
            out[-2] = ('[Original map 1.0.0 assessment](history/map_1_0_0/assessment.json) · '
                       '[Previous map 1.3.0 assessment](history/map_1_3_0/assessment.json) · '
                       '[Physical-tuning refinement and scope](B08_refinement_1_4.md)')
        elif ledger['map_version'] == '1.5.0':
            out[-2] = ('[Original map 1.0.0 assessment](history/map_1_0_0/assessment.json) · '
                       '[Previous map 1.4.0 assessment](history/map_1_4_0/assessment.json) · '
                       '[Complete-current supplier refinement and scope](B08_refinement_1_5.md)')
        elif ledger['map_version'] == '1.6.0':
            out[-2] = ('[Frozen map 1.5.0 assessment](history/map_1_5_0/assessment.json) · '
                       '[Independent overlap route and baseline](overlap_route_1_6.md)')
        elif is_incremental_grade_map(ledger['map_version']):
            proposal = transition_plan(ledger['map_version'])
            if ledger['map_version'] == '1.40.0':
                suffix = '. D01.2 completes at the unchanged original selected physical spectral-window scope; all 103 adjoint overlap atomic leaves complete at their stated scope.'
            elif ledger['map_version'] == '1.39.0':
                suffix = '. E07.2 completes on the unchanged original physical source scope and common normalized defect; D01.2 remains held.'
            elif ledger['map_version'] == '1.38.0':
                suffix = '. E12.2 completes on its unchanged original full degree-prescribed generator scope; all other statuses unchanged.'
            elif ledger['map_version'] == '1.37.0':
                suffix = '. E08.2 and E10.2 complete on unchanged original criteria; all other statuses unchanged.'
            elif ledger['map_version'] == '1.36.0':
                suffix = '. D01.2 advances from 1/2 to 3/4 on its unchanged criterion, full completion held. No completed-weight or status change.'
            elif ledger['map_version'] == '1.35.0':
                suffix = '. E15.2 and E16.2 complete at unchanged original scope; E07.2 advances to 3/4, full completion held.'
            elif ledger['map_version'] == '1.28.0':
                suffix = ('. D03.2.2 remains partial at grade 3/4; D04.2, D07.2 and D10.2 '
                          'receive completion credit. All other statuses and criteria unchanged.')
            elif ledger['map_version'] in {'1.21.0', '1.22.0'}:
                atoms = ' and '.join(d['atom'] for d in proposal['decisions'])
                wording = ('proposed completions' if result['assessment_state'] == 'proposed'
                           else 'independently reviewed completions')
                suffix = f'. Two {wording} of {atoms}; all other statuses and criteria unchanged.'
            elif ledger['map_version'] == '1.34.0':
                wording = ('proposed completion' if result['assessment_state'] == 'proposed' else 'independently reviewed completion')
                suffix = f'. One {wording} of E13.2 on the unchanged original multi-current distributional contact scope; all other statuses unchanged.'
            elif ledger['map_version'] == '1.33.0':
                wording = ('proposed completion' if result['assessment_state'] == 'proposed' else 'independently reviewed completion')
                suffix = f'. One {wording} of E14.2 on the unchanged retained physical stress/translation and vacuum scope; all other statuses unchanged.'
            elif ledger['map_version'] == '1.32.0':
                wording = ('proposed completions' if result['assessment_state'] == 'proposed' else 'independently reviewed completions')
                suffix = f'. Three {wording} of D06.2, D11 and D08 on the unchanged criteria, after zero-credit D05 paired-witness adoption; all other statuses unchanged.'
            elif ledger['map_version'] == '1.31.0':
                wording = ('proposed completions' if result['assessment_state'] == 'proposed'
                           else 'independently reviewed completions')
                suffix = f'. Four {wording} of D12, E09, E11 and F06 on their specified common physical scope; all other statuses and criteria unchanged.'
            elif ledger['map_version'] == '1.30.0':
                wording = ('proposed completions' if result['assessment_state'] == 'proposed'
                           else 'independently reviewed completions')
                suffix = f'. Four {wording} of the existing gates; all other statuses and criteria unchanged.'
            elif ledger['map_version'] == '1.29.0':
                wording = ('proposed completion' if result['assessment_state'] == 'proposed'
                           else 'independently reviewed completion')
                suffix = f'. One {wording} of F09 in the specified ordinary vacuum sector; all other statuses and criteria unchanged.'
            elif ledger['map_version'] == '1.24.0':
                wording = ('proposed completion' if result['assessment_state'] == 'proposed'
                           else 'independently reviewed completion')
                suffix = f'. One {wording} of F10; all other statuses and criteria unchanged.'
            else:
                suffix = ('. One independently reviewed F02 completion; all other statuses and criteria unchanged.'
                          if is_completion_map(ledger['map_version']) else '. No completed-weight or status change.')
            out[-2] = ' · '.join(transition_links(proposal)) + suffix
            if ledger['map_version'] == '1.40.0':
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; all adjoint overlap atomic leaves are complete at their stated scope. No independent H1/U1 or mass-gap credit.', '']
            elif ledger['map_version'] == '1.39.0':
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; consult atomic leaves for current closure and credit. E07 is also now atomically complete on adjoint overlap.', '']
            elif ledger['map_version'] == '1.38.0':
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; consult atomic leaves for current closure and credit. E12 is also now atomically complete on adjoint overlap.', '']
            elif ledger['map_version'] == '1.37.0':
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; consult atomic leaves for current closure and credit. E08 and E10 are also now atomically complete on adjoint overlap.', '']
            if ledger['map_version'] in {'1.35.0', '1.36.0'}:
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; consult atomic leaves for current closure and credit. On adjoint overlap every atomic leaf of D03, D04, D06, D07, D10, E13, E14, E15 and E16 is complete at its stated scope.', '']
            if ledger['map_version'] == '1.34.0':
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; consult the atomic leaves for current closure and credit. On adjoint overlap every atomic leaf of D03, D04, D06, D07, D10, E13 and E14 is complete at its stated scope.', '']
            if ledger['map_version'] == '1.33.0':
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; consult the atomic leaves for current closure and credit. On adjoint overlap every atomic leaf of D03, D04, D06, D07, D10 and E14 is complete at its stated scope.', '']
            if ledger['map_version'] == '1.32.0':
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; consult the atomic leaves for current closure and credit. On adjoint overlap every atomic leaf of D03, D04, D06, D07 and D10 is complete at its stated scope.', '']
            if ledger['map_version'] in {'1.30.0', '1.31.0'}:
                out += ['**Reading refined parents:** Aggregate statuses and parent prose remain frozen; '
                        'consult the atomic leaves for current closure and credit. On adjoint overlap every '
                        'atomic leaf of D03, D04, D07 and D10 is complete at its stated scope.', '']
            if ledger['map_version'] in {'1.28.0', '1.29.0'}:
                out += ['**Reading refined parents:** Their aggregate route statuses, parent-level gap and '
                        'next-action prose are frozen historical records; consult the atomic leaves for '
                        'current closure and credit. On adjoint overlap, every atomic leaf of D04, D07 and D10 '
                        'is complete under the retained-level mixed composite prescription. Their broader '
                        'parent prose is not a new open atomic obligation.', '']
            if result['assessment_state'] == 'proposed':
                out += ['**Local candidate, not published.** Independent implementation review is pending.', '']
        elif ledger['map_version'] == '1.13.0':
            out[-2] = ('[Frozen map 1.12.0](history/map_1_12_0/assessment.json) · '
                       '[Reviewed partial-grade proposal](../research/overlap_adjoint_20261205/overlap_grade_proposals_review_dec25.md) · '
                       '[F01 scope review](../research/overlap_adjoint_20261205/overlap_f01_grade_scope_dec25.md) · '
                       '[Corrected atomic arithmetic](../research/overlap_adjoint_20261205/overlap_partial_grade_arithmetic_dec25.md). '
                       'No completed-weight or status change.')
            if result['assessment_state'] == 'proposed':
                out += ['**Local candidate, not published.** Independent implementation review is pending.', '']
        elif ledger['map_version'] == '1.12.0':
            out[-2] = ('[Frozen map 1.11.0](history/map_1_11_0_mixed/assessment.json) · '
                       '[Spin of the adjoint overlap route](overlap_spin_1_12.md) · '
                       '[Its scope review](overlap_spin_scope_1_12.md) · '
                       '[Transfer of the proofs](../research/overlap_adjoint_20261205/overlap_antiperiodic_transfer_dec25.md) · '
                       '[Transfer of the partial results](../research/overlap_adjoint_20261205/overlap_antiperiodic_partials_dec25.md) · '
                       '[Decisions on C18 and C14.2, first review](../research/overlap_adjoint_20261205/overlap_ap_scope_dec25.md) · '
                       '[Decisions on C18, C14.2 and B09, second review](../research/overlap_adjoint_20261205/overlap_antiperiodic_scope_radius_dec25.md). '
                       'Native records retain historical availability.')
        elif ledger['map_version'] == '1.11.0':
            out[-2] = ('[Frozen map 1.10.0](history/map_1_10_0/assessment.json) · '
                       '[Physical means and tensor criteria](spectral_sources_1_11.md) · '
                       '[Independent decisions](spectral_sources_scope_1_11.md) · '
                       '[Overlap means](../research/overlap_adjoint_20261205/overlap_folded_scope_dec24.md) · '
                       '[Overlap step](../research/overlap_adjoint_20261205/overlap_full_activities_scope_dec24.md) · '
                       '[Overlap trajectory](../research/overlap_adjoint_20261205/overlap_occupied_scope_dec24.md) · '
                       '[Overlap induction](../research/overlap_adjoint_20261205/overlap_division_scope_dec25.md) · '
                       '[Overlap interaction witness](../research/overlap_adjoint_20261205/overlap_spectrum_scope_dec25.md) · '
                       '[Overlap soft mass](../research/overlap_adjoint_20261205/overlap_charged_scope_dec25.md) · '
                       '[Overlap joint coefficients](../research/overlap_adjoint_20261205/overlap_mixed_scope_dec25.md). '
                       'Native records retain historical availability.')
        elif ledger['map_version'] == '1.10.0':
            out[-2] = ('[Frozen map 1.9.0](history/map_1_9_0/assessment.json) · '
                       '[Ordered Ward criteria](ordered_ward_1_10.md) · '
                       '[Independent decisions](ordered_ward_scope_1_10.md)')
        elif ledger['map_version'] == '1.9.0':
            out[-2] = ('[Frozen map 1.8.0](history/map_1_8_0/assessment.json) · '
                       '[Local product criteria](local_products_1_9.md) · '
                       '[Independent decisions](local_products_scope_1_9.md)')
        elif ledger['map_version'] == '1.8.0':
            out[-2] = ('[Frozen map 1.7.0](history/map_1_7_0/assessment.json) · '
                       '[Physical criteria](physical_suppliers_1_8.md) · '
                       '[Initial decisions](physical_suppliers_scope_1_8.md) · '
                       '[Overlap force and defect decisions](../research/overlap_adjoint_20261205/overlap_edge_scope_dec23.md)')
        elif ledger['map_version'] == '1.7.0':
            out[-2] = ('[Frozen map 1.6.0 assessment](history/map_1_6_0/assessment.json) · '
                       '[Overlap route specification](overlap_route_1_6.md) · [Revision history](revisions.md)')
    if 'local_candidate' in result:
        out += [spin_candidate_note(result), '']
        merged = {k: v for k, v in sources.items()}
        merged.update({k: dict(v, availability='assessed_main') for k, v in sources.items()
                       if v['availability'] == 'expected_main'})
    else:
        merged = sources
    for route in ledger['routes']:
        if 'prescription' in route:
            out += [f'**Finite volume of {route["title"]}.** ' + route['description'], '']
            out += [f'{i}. {item}' for i, item in enumerate(route['prescription'], 1)] + ['', route['reading'], '']
    for group in ledger['categories']:
        out += [f'## {group["id"]}', '', f'**{group["title"]} — {group["weight"]} points.**', '', group['purpose'], '']
        for m in [m for m in ledger['milestones'] if m['category'] == group['id']]:
            out += [f'### {m["id"]}', '', f'**{m["title"]} — {m["weight"]} ' + ('point.**' if m['weight'] == 1 else 'points.**'), '',
                    '| Route | Status | Earned | Closure evidence availability |', '|---|---|---:|---|']
            if graded:
                out[-2:] = ['| Route | Status | Grade | Earned | Closure evidence availability |', '|---|---|---:|---:|---|']
            for route, state in m['routes'].items():
                include_grades = ('main_publication' in ledger and route in ('wilson_majorana', 'adjoint_overlap'))
                earned = route_credit(m, route, sources, graded=include_grades)
                if not earned:
                    availability = 'Not closed'
                elif include_grades and 'credit_parts' not in m and not state['closure_evidence']:
                    availability = 'No direct closure references'
                elif route_credit(m, route, merged, main_only=True, graded=include_grades,
                                  frozen_availability=ledger['map_version'] not in LIVE_MAPS or route not in ACTIVE_ROUTES) == earned:
                    availability = 'Assessed main'
                else:
                    availability = 'Includes open pull-request evidence'
                if graded:
                    grade = 'sum of parts' if 'credit_parts' in m else grade_label(grade_of(state))
                    out.append(f'| {names[route]} | {state["status"]} | {grade} | '
                               f'{exact_decimal(route_credit(m, route, sources, graded=True))}/{m["weight"]} | {availability} |')
                    continue
                out.append(f'| {names[route]} | {state["status"]} | {exact_decimal(earned)}/{m["weight"]} | {availability} |')
            out += ['', '**Full credit requires:**', '']
            out += [f'{i}. {item}' for i, item in enumerate(m['acceptance'], 1)]
            out += ['', '**Dependencies:** ' + (', '.join(f'[{dep}](#{dep.lower()})' for dep in m['dependencies']) or 'None within this map.')]
            if m['input_notes']:
                out += ['', '**Additional hypotheses to track:** ' + '; '.join(m['input_notes']) + '.']
            out += ['', '**Current gap or scope boundary:** ' + m['current_gap'], '',
                    '**Next concrete action:** ' + m['next_action'], '', '**Difficulty:** ' + m['difficulty'] + '.']
            if m['scope_note']:
                out += ['', '**Scope restriction:** ' + m['scope_note']]
            for route, state in m['routes'].items():
                note = state['closure_note']
                if note == m['current_gap'] and not state['closure_evidence']:
                    continue
                out += ['', f'**{names[route]} assessment.** ' + note]
                if (ledger['map_version'] == '1.13.0' or is_incremental_grade_map(ledger['map_version'])) and 'grade_basis' in state:
                    out += ['', 'Nondefault grade basis: ' + state['grade_basis'], '',
                            'Grade review: ' + state['grade_review']['reviewer']]
                    out += ['- ' + evidence_text(ref, sources) for ref in state['grade_review']['evidence']]
                if state['hypothesis_checks']:
                    out += ['', 'Hypothesis checks:', '']
                    out += ['- ' + s for s in state['hypothesis_checks']]
                if state['excluded_claims']:
                    out += ['', 'Outside this credit: ' + '; '.join(state['excluded_claims'])]
                if state['closure_evidence']:
                    out += ['', 'Closure evidence:', '']
                    out += ['- ' + evidence_text(ref, sources) for ref in state['closure_evidence']]
                if state.get('remaining_condition') and state['remaining_condition'] != m['current_gap']:
                    out += ['', 'Remaining condition: ' + state['remaining_condition']]
                if state['status'] != 'complete' and state['next_action'] != m['next_action']:
                    out += ['', 'Next route action: ' + state['next_action']]
            if m['evidence']:
                out += ['', '**Supporting or partial evidence:**', '']
                out += ['- ' + evidence_text(ref, sources) for ref in m['evidence']]
            else:
                out += ['', '**Supporting evidence:** No closing proof is supplied by the assessed repository evidence.']
            if 'credit_parts' in m:
                out += render_credit_parts(m, names, sources, graded, ledger['map_version'] == '1.13.0'
                                           or is_incremental_grade_map(ledger['map_version']))
            out += ['']
    return '\n'.join(out).rstrip() + '\n'


def render_spin_section(ledger, result, names):
    """Links, the change of spin and each stage of map 1.12.0 with its own totals."""
    revision = ledger['scoring_revision']
    value = lambda record: exact_decimal(Fraction(record['numerator'], record['denominator']))
    people = lambda items: ', '.join(f'{p["name"]} ({p["family"]})' for p in items)
    out = ['**The adjoint overlap route on tori with spin antiperiodic on all four axes**', '',
           '[Frozen 1.11.0](history/map_1_11_0_mixed/assessment.json) · '
           '[Criterion](overlap_spin_1_12.md) · [Scope review of the criterion](overlap_spin_scope_1_12.md) · '
           '[Review by another model family](../research/overlap_adjoint_20261205/overlap_spin_criterion_dec25.md) · '
           '[Data of the revision](overlap_spin_1_12.json) · [Rules](workflow.md)', '']
    if 'local_candidate' in result:
        out[:0] = [spin_candidate_note(result), '']
    out += ['The first step changes the finite volume of one route and awards nothing. Each later step is one new '
            'proof with its own scope review.', '',
            '| Step | ' + ' | '.join(names.values()) + ' | Overlap completed weight |',
            '|---|' + '---:|' * (len(names) + 1)]
    labels = {'before': 'Map 1.11.0', 'transfer': 'New spin, no new decision'}
    for stage in revision['stages']:
        label = labels.get(stage['stage'], 'After ' + stage['stage'].replace('decision ', 'the decision on '))
        scores = [value(stage['route_scores_rational'][r]) for r in names]
        completed = value(stage['completed_weight_rational']['adjoint_overlap'])
        out.append('| ' + ' | '.join([label, *scores, completed]) + ' |')
    if revision['proof_decisions']:
        out += ['', '| Decision | Weight | Authors of the proofs | Scope reviewers |', '|---|---:|---|---|']
        shared = {}
        for item in revision['proof_decisions']:
            out.append(f'| {item["atom"]} | {exact_decimal(item["weight"])} | {people(item["authors"])} | '
                       + people(r['reviewer'] for r in item['scope_reviews']) + ' |')
            shared.setdefault(item['attribution'], []).append(item['atom'])
        for text, atoms in shared.items():
            out += ['', ' and '.join(atoms) + '. ' + text]
    out += ['', 'Two model families transferred the old records. The counts below are leaves before the new decisions.', '',
            '| Group | Complete | Partial | Review of the second transfer |', '|---|---:|---:|---|']
    for group in revision['retention_reviews']:
        counts = [sum(group['leaves'][c][k] for c in group['letters']) for k in ('complete', 'partial')]
        out.append(f'| {group["group"]} | {counts[0]} | {counts[1]} | {people([group["reviewer"]])} |')
    out += ['', 'The criterion was written by ' + people([revision['criterion_author']]) + ' and accepted by '
            + people(r['reviewer'] for r in revision['criterion_reviews']) + '. All reviews named here are internal AI '
            'reviews. None of them is external refereeing.', '']
    return out


def render_grade_section(ledger, result, names):
    revision = ledger['scoring_revision']
    sources = {s['id']: s for s in ledger['evidence']}
    out = ['**Six nondefault partial-grade reassessments on the existing overlap route**', '',
           '[Frozen map 1.12.0](history/map_1_12_0/assessment.json) · '
           '[Scope review of five decisions](../research/overlap_adjoint_20261205/overlap_grade_proposals_review_dec25.md) · '
           '[F01 scope review](../research/overlap_adjoint_20261205/overlap_f01_grade_scope_dec25.md) · '
           '[Exact arithmetic correction](../research/overlap_adjoint_20261205/overlap_partial_grade_arithmetic_dec25.md) · '
           '[Decision plan](overlap_partial_grade_1_13.json)', '']
    if result['assessment_state'] == 'proposed':
        out += ['**Local candidate, not published.** Independent implementation review is pending.', '']
    out += ['The six records remain partial; their unchanged atomic weights multiply the new grades. '
            'The completed-weight, scoring rule, route and acceptance conditions stay unchanged.', '',
            '| Atom | Weight | Prior grade | New grade | Scope reviewer | Graded increment |',
            '|---|---:|---:|---:|---|---:|']
    for item in revision['proof_decisions']:
        src = sources[item['scope_review']]
        out.append('| {} | {} | {} | {} | [Independent OpenAI scope review]({}) | {} |'.format(
            item['atom'], exact_decimal(item['weight']), grade_label(item['prior_grade']),
            grade_label(item['grade']), src['url'], exact_decimal(item['weight'] * (item['grade'] - item['prior_grade']))))
    out += ['', 'No completion or new criterion is credited. The three refused grade changes D03.2.2, D09 and D12 remain at their prior grades.', '']
    return out


def transition_links(proposal):
    predecessor = proposal['predecessor']
    version = proposal['version']
    old_dir = predecessor.replace('.', '_')
    new_dir = version.replace('.', '_')
    links = [f'[Frozen map {predecessor}](history/map_{old_dir}/assessment.json)',
             f'[Decision plan](grade_transitions/map_{new_dir}.json)']
    if version in {"1.37.0", "1.38.0", "1.39.0", "1.40.0"}:
        links.extend("[Cross-family signed issue comment](" + d["review_receipt"]["url"] + ")" for d in proposal["decisions"])
        return links
    if version in {"1.35.0", "1.36.0"}:
        links.extend("[Signed third-family issue comment](" + d["review_receipt"]["url"] + ")" for d in proposal["decisions"])
        return links
    # Use the registered immutable scope-review links, never a floating branch.
    for review_key in dict.fromkeys(d['review'] for d in proposal['decisions']):
        source = proposal['sources'][review_key]
        links.append(f'[Independent scope review]({source["url"]})')
    return links


def render_incremental_grade_section(ledger, result, names):
    revision = ledger['scoring_revision']
    sources = {s['id']: s for s in ledger['evidence']}
    proposal = transition_plan(ledger['map_version'])
    if ledger['map_version'] in {'1.28.0','1.35.0'}:
        out = ['**Independent mixed review of common local and joint source hierarchy obligations**', '',
               ' · '.join(transition_links(proposal)), '']
        if result['assessment_state'] == 'proposed':
            out += ['**Local candidate, not published.** Independent implementation review is pending.', '']
        out += (['Three distinct cross-family signed issue comments support only E15.2 and E16.2 completion and E07.2 partial grade 3/4; original held raw channels and all unrelated gates remain open.'] if ledger['map_version']=='1.35.0' else ['The single cross-family review explicitly covers all four named leaves. '
                'D03.2.2 remains partial: physical nonzero normalization and identification with separately '
                'fitted current and bilinear fields are open. D04.2, D07.2 and D10.2 are complete on '
                'the retained-level mixed composite prescription at the same fitted trajectory. '
                'The cutoff limit precedes the volume limit and topological sectors are summed in the '
                'trivial-center background. Full microscopic mixed composite insertions and separate '
                'sector normalization are not claimed. Weights, routes, acceptance criteria and original '
                'aggregate parent statuses stay unchanged.'])
        out += ['',
                '| Route | Atom | Weight | Prior status and grade | New status and grade | '
                'Scope reviewer | Graded increment | Completed-weight increment |',
                '|---|---|---:|---|---|---|---:|---:|']
        for item in revision['proof_decisions']:
            src = sources[item['scope_review']]
            out.append('| {} | {} | {} | {} ({}) | {} ({}) | [Independent scope review]({}) | {} | {} |'.format(
                names[item['route']], item['atom'], exact_decimal(item['weight']),
                item['prior_status'], grade_label(item['prior_grade']), item['status'], grade_label(item['grade']),
                (item['review_receipt']['url'] if ledger['map_version']=='1.35.0' else src['url']), exact_decimal(item['weight'] * (item['grade'] - item['prior_grade'])),
                exact_decimal(item['weight'] if item['status'] == 'complete' else Fraction(0))))
        out += ['', 'No new criterion is credited. The held decisions remain at their prior grades and statuses: '
                + ', '.join(proposal['refused']) + '.', '']
        return out
    if is_completion_map(ledger['map_version']):
        heading = ('**Independent completion review on the unchanged ' +
                   ' and '.join(d['atom'] for d in proposal['decisions']) + ' criteria**'
                   if ledger['map_version'] in {'1.21.0', '1.22.0', '1.30.0', '1.31.0', '1.32.0', '1.33.0', '1.34.0', '1.37.0', '1.38.0', '1.39.0', '1.40.0'} else
                   '**Independent completion review on the unchanged F10 criterion**'
                   if ledger['map_version'] == '1.24.0' else
                   '**Independent completion review on the unchanged F09 criterion**'
                   if ledger['map_version'] == '1.29.0' else
                   '**Independent completion review on the unchanged F02 criterion**')
        out = [heading, '',
               ' · '.join(transition_links(proposal)), '']
        if result['assessment_state'] == 'proposed':
            out += ['**Local candidate, not published.** Independent implementation review is pending.', '']
        if ledger['map_version'] == '1.24.0':
            out += ['The exact norm-charge and integrated-stress proof records were already '
                    'assessed globally. This independent review applies them to the previously '
                    'unpaid F10 clauses; it does not claim a new mathematical discovery.', '']
        if ledger['map_version'] == '1.29.0':
            out += ['The actual same-chirality surface improvement is retained and suppressed in every fixed energy graph norm under the admitted filters. Completion is on the specified ordinary gauge-singlet vacuum sector only; no wall, string or other center-sector algebra is claimed.', '']
        out += ['The previously reviewed partial credit is retained and only the unearned '
                'graded share is added. The full atomic weight moves into completed credit; '
                'the scoring rule, weights, routes and acceptance conditions stay unchanged.', '',
                '| Route | Atom | Weight | Prior status and grade | New status and grade | '
                'Scope reviewer | Graded proof increment | Completed-weight increment |',
                '|---|---|---:|---|---|---|---:|---:|']
        for item in revision['proof_decisions']:
            src = sources[item['scope_review']]
            out.append('| {} | {} | {} | {} ({}) | {} ({}) | [Independent scope review]({}) | {} | {} |'.format(
                names[item['route']], item['atom'], exact_decimal(item['weight']),
                item['prior_status'], grade_label(item['prior_grade']), item['status'], grade_label(item['grade']),
                src['url'], exact_decimal(item['weight'] * (item['grade'] - item['prior_grade'])),
                exact_decimal(item['weight'])))
        out += ['', 'No new criterion is credited. The held decisions remain at their prior grades and statuses: '
                + (', '.join(proposal['refused']) or 'none') + '.', '']
        return out
    signed = ledger['map_version'] == '1.36.0'
    out = ['**Independent nondefault partial-grade reassessments**', '',
           ' · '.join(transition_links(proposal)), '']
    if result['assessment_state'] == 'proposed':
        out += ['**Local candidate, not published.** Independent implementation review is pending.', '']
    out += ['The reviewed records remain partial; their unchanged atomic weights multiply the new grades. '
            'The completed-weight, scoring rule, routes and acceptance conditions stay unchanged.', '',
            '| Route | Atom | Weight | Prior grade | New grade | Scope reviewer | Graded increment |',
            '|---|---|---:|---:|---:|---|---:|']
    for item in revision['proof_decisions']:
        src = sources[item['scope_review']]
        out.append('| {} | {} | {} | {} | {} | [Independent scope review]({}) | {} |'.format(
            names[item['route']], item['atom'], exact_decimal(item['weight']), grade_label(item['prior_grade']),
            grade_label(item['grade']), item['review_receipt']['url'] if signed else src['url'],
            exact_decimal(item['weight'] * (item['grade'] - item['prior_grade']))))
    out += ['', 'No completion or new criterion is credited. The held grade decisions remain at their prior grades: '
            + (', '.join(proposal['refused']) or 'none') + '.', '']
    return out


def render_readme(ledger, result):
    names = {r['id']: r['title'] for r in ledger['routes']}
    routes = list(names)
    sources = {s['id']: s for s in ledger['evidence']}
    completed = []
    for route in routes:
        ids = [m['id'] for m in ledger['milestones']
               if m['id'].startswith(('D', 'F')) and m['routes'][route]['status'] == 'complete']
        if ids:
            listing = ids[0] if len(ids) == 1 else ', '.join(ids[:-1]) + ' and ' + ids[-1]
            completed.append(f'{names[route]} has completed {listing}.')
    progress = ' '.join(completed) or 'No route has completed a D or F milestone.'
    native_open = sorted({
        m['id'] for m in ledger['milestones']
        for route, state in m['routes'].items()
        if route.startswith('native_') and state['status'] == 'complete'
        and any(sources[ref['source']]['availability'] == 'open_pull_request'
                for ref in state['closure_evidence'])
    })
    if 'main_publication' in result:
        summary = (f'**Strongest coherent route {exact_decimal(result["headline_score"])}/100. '
                   f'Main-only strongest route {exact_decimal(result["main_only_headline_score"])}/100.**')
        inventory = (f'The cross-route inventory covers **{exact_decimal(result["cross_route_coverage"])}/100**. '
                     'It counts the highest grade per gate across distinct constructions. '
                     'The archived native routes retain their historical PR labels for '
                     + (', '.join(native_open) or 'no gates') + '.')
    else:
        summary = f'**Strongest coherent route: {exact_decimal(result["headline_score"])}/100, including scoped proof evidence in open pull requests. Main-only strongest route: {exact_decimal(result["main_only_headline_score"])}/100.**'
        inventory = f'The cross-route inventory covers **{exact_decimal(result["cross_route_coverage"])}/100**; it is not the completion of one theory. Native closures using open pull-request evidence: {", ".join(native_open) or "none"}. Wilson’s credited interface and its additional blocking/current proofs currently use reviewed open pull-request contributions. Every route-level closure in the catalog identifies its sources.'
    out = ['# N=1 SU(2): a revisable 100-point construction map', '',
           f'**{result["milestone_count"]} concrete milestones · {result["total_points"]} points · version {ledger["map_version"]} · assessed {ledger["assessment_date"]}.**', '',
           '[Full milestone catalog](catalog.md) · [Machine-readable ledger](ledger.json) · [How to work and revise the map](workflow.md) · [Scope audit](scope_audit.md) · [Known obstructions](obstructions.md) · [Revision history](revisions.md)', '',
           '## What completion means', '', ledger['completion_target'], '',
           'The finite regulator is the exact definition of the integral before its lattice spacing is removed. The physical source hierarchy means all the correlation functions generated by the declared local observables. The continuum construction must retain an interaction-sensitive observable, a positive physical state space, and local spacetime dynamics. Current identities then require both separated-point conservation and the collision terms that specify transformations. Finally the spatially integrated currents must exist as operators and obey the supersymmetry algebra on common domains.', '',
           'A mass-gap theorem, confinement, an exact condensate value, and a classification of every vacuum are outside this completion target. They can be added by a justified map revision.', '',
           '## Current score', '',
           summary, '',
           '| Area | Milestones | Budget | ' + ' | '.join(names[r] for r in routes) + ' |',
           '|---|---:|---:|' + '---:|' * len(routes)]
    for g in result['categories']:
        out.append(f'| [{g["id"]}: {g["title"]}](catalog.md#{g["id"].lower()}) | {g["count"]} | {g["budget"]} | ' + ' | '.join(exact_decimal(g['scores'][r]) for r in routes) + ' |')
    out += [f'| **Total** | **{result["milestone_count"]}** | **100** | ' + ' | '.join(f'**{exact_decimal(result["route_scores"][r])}**' for r in routes) + ' |', '',
            '| Evidence included | ' + ' | '.join(names[r] for r in routes) + ' |', '|---|' + '---:|' * len(routes),
            '| Assessed main only | ' + ' | '.join(exact_decimal(result['main_only_route_scores'][r]) for r in routes) + ' |',
            '| Assessed main plus reviewed open pull requests | ' + ' | '.join(exact_decimal(result['route_scores'][r]) for r in routes) + ' |', '',
            inventory, '',
            'These are declared weights of proof obligations. They do not estimate a probability of success, elapsed research time, or the fraction of a known proof length. The historical 25/100 used a coarser cross-route rubric. The initial roadmap contribution added no scientific completion points; subsequent proof contributions change the score only when their unchanged acceptance conditions pass review. The assessment updates below distinguish those new proofs from changes of accounting.', '',
            (f'**{progress}** D01.2 advances to 3/4 for the physical two-point family on the common trajectory. Sharp partitions inside the low part stay open for opposite-Weyl pairs and higher composites.' if ledger['map_version'] == '1.36.0' else f'**{progress}** E15.2 and E16.2 complete on the reviewed original normalized source prescription; E07.2 remains partial with separate raw channels held.' if ledger['map_version'] == '1.35.0' else f'**{progress}** E13.2 closes the original multi-current collision prescription and current-current stress, gauge, derivative and improvement contacts on the common selected physical local distributional domain. The result is not a new Hilbert-space charge algebra; separate raw generator, field-equation and anomaly obligations remain open.' if ledger['map_version'] == '1.34.0' else f'**{progress}** E14.2 closes the local stress tensor, insertion translation identities and physical translation/vacuum normalization on the retained hierarchy. Separate measured edge deformations and E14.1 lattice displacement comparison are not shown; other contact/anomaly obligations remain open.' if ledger['map_version'] == '1.33.0' else f'**{progress}** D06.2, D11 and D08 close on the independently reviewed common physical scope; D05 receives evidence only, no additional credit. The held source normalization and Ward/anomaly obligations remain open.' if ledger['map_version'] == '1.32.0' else f'**{progress}** D12 identifies a selected supported physical vacuum sector. E09 fixes the physical current normalization; E11 gives conservation in the full declared separated source hierarchy; F06 identifies the normalized physical charge action. Full measured-source preservation, unrestricted coincidence and quantum anomaly obligations remain open.' if ledger['map_version'] == '1.31.0' else f'**{progress}** The four named local hierarchy and physical operator obligations close on their stated common ordinary AP scope. Physical current normalization and spectator Ward scope, selected vacuum-sector identification, and the prescribed local supersymmetry action remain separate obligations; full source preservation, arbitrary raw coincidence and quantum anomaly obligations remain open.' if ledger['map_version'] == '1.30.0' else f'**{progress}** F09 completes the same-chirality algebra and actual surface improvement suppression on the specified ordinary local gauge-singlet vacuum sector. Other sectors, equal-radius products and wider contact/operator obligations remain open.' if ledger['map_version'] == '1.29.0' else f'**{progress}** The joint retained-level mixed composite hierarchy pays D04.2, D07.2 and D10.2 completion credit; D03.2.2 remains partial because physical normalization and independent-fit identification remain open. No microscopic mixed insertion, separate sector normalization or new current contact theorem is inferred.' if ledger['map_version'] == '1.28.0' else f'**{progress}** E15.2 gains partial credit for exact rational Ward-number coefficients, counterterm image inclusion and quantum consistency on the selected interacting coincident current/bilinear hierarchy and one-stress-linear data. Original marked-lattice functional matching, unrestricted stress products and full gauge/sector anomaly matching remain open.' if ledger['map_version'] == '1.27.0' else f'**{progress}** E08.2 gains partial credit for normalized breaking estimates and restricted renormalized contacts on the selected interacting construction. Full physical marked-source matching, unrestricted composite insertions and remaining breaking channels stay open.' if ledger['map_version'] == '1.26.0' else f'**{progress}** E10.2 gains partial credit for exact finite-regulator field equations and their renormalized contact identities on the selected interacting construction and admitted insertion class. Full coincident and unrestricted physical-source identities remain open.' if ledger['map_version'] == '1.25.0' else f'**{progress}** F10 establishes a supersymmetric vacuum on the selected interacting construction with the same physical stress and translation normalization and vanishing unnormalized independently localized chiral charge approximants in the admitted class. Real or actual finite-adjoint-compatible profiles, the unrestricted observable hierarchy and remaining contact and full-theory obligations stay open.' if ledger['map_version'] == '1.24.0' else f'**{progress}** E13.2 gains partial credit for explicit field-valued multi-current contacts and nested collision prescriptions on the selected interacting construction. Higher numerical contacts, simultaneous cutoff and original marked-lattice matching, and the unrestricted observable hierarchy stay open.' if ledger['map_version'] == '1.23.0' else f'**{progress}** The F03 and F07 decisions concern time-independent physical charges, vanishing boundary leakage and their Weyl-spinor covariance on the selected interacting construction. The unrestricted observable hierarchy, full coincident stress/current Ward extension and remaining full-theory algebra obligations stay open.' if ledger['map_version'] == '1.22.0' else f'**{progress}** The F04 and F08 decisions establish closed physical adjoint domains and the mixed supercharge algebra on the selected interacting construction. Integrated stress/translation identification is proved on the stated graph core; the unrestricted observable hierarchy, full coincident stress/current Ward extension and remaining full-theory algebra obligations stay open.' if ledger['map_version'] == '1.21.0' else f'**{progress}** F02 closes the strong localized charge limits on the selected interacting local graph core. The unrestricted observable hierarchy, full physical stress normalization, and remaining algebra and domain obligations are still open.' if ledger['map_version'] == '1.20.0' else f'**{progress}** The existing local current identities and subtractions in E do not yet give a conserved renormalized supercurrent or a charge algebra.'), '',
            '## The next work packets', '',
            'Each item below specifies a concrete deliverable on its named route. The queue develops the strongest coherent route while retaining explicit native source, covariance and positivity targets. Work on distinct routes is not added into one completion total.', '',
            '| Milestone and route | Next deliverable | Why it comes next |', '|---|---|---|']
    for task in ledger['priority_queue']:
        mid = task['milestone']
        out.append(f'| [{mid}](catalog.md#{mid.lower()}) — {names[task["route"]]} | {task["deliverable"]} | {task["reason"]} |')
    out += ['', 'C11–C18 organize the critical local domain, actual small-field and complementary-field integration, parameter extraction, massless source control, and full scale induction. A norm theorem retains its declared extensive losses and local hypotheses. E07 must use physical source estimates to control the full exact current defect. D and F remain the construction and operator targets, with their own acceptance statements.', '',
            '## Limits and dependencies', '',
            'The identifiers are stable labels, not a chronological sorting rule. D10 removes the physical-volume boundary in Euclidean space. D06–D07 then establish full covariance and positivity of that whole-space hierarchy; D11 identifies the intended global theory and surviving interaction witness. D08 performs the spacetime reconstruction, after those hypotheses are proved. Controlled volume-first or joint limits are permitted when their compatibility is established.', '',
            'Complete milestones have a scoped proof and route-specific closure evidence. Partial, open, and blocked milestones receive zero until their full acceptance statements are met. Difficulty labels describe the kind of missing theorem; they are not calendar estimates.', '',
            '## Evidence baseline and maintenance', '',
            f'- Main: [`{ledger["assessed_main"]}`](https://github.com/{ledger["repository"]}/commit/{ledger["assessed_main"]}).']
    branch_label = 'Historical PR pin' if 'main_publication' in result else 'Open pull request'
    for branch in ledger['evidence_branches']:
        out.append(f'- {branch_label} [#{branch["pull_request"]}](https://github.com/{ledger["repository"]}/pull/{branch["pull_request"]}): [`{branch["commit"]}`](https://github.com/{ledger["repository"]}/commit/{branch["commit"]}).')
    out += ['', 'Proof notes may remain pinned to an earlier assessed ancestor of main when their contents are unchanged. Each stored blob hash identifies the exact reviewed text.']
    for update in ledger.get('assessment_updates', []):
        out += ['', '**Assessment update:** ' + update['summary']]
    out += ['', ledger['review_scope'], '',
            'Edit the ledger, record a versioned change when the obligations change, then regenerate and validate:', '',
            '```sh', 'python -I -B n1/milestones/manage.py render', 'python -I -B n1/milestones/manage.py check', '```', '',
            'The validator checks the 100-point allocation, route status, pinned evidence metadata, the dependency graph, and agreement between the ledger and generated documents. It does not certify analytic proofs. See [assessment.json](assessment.json) for the exact computed totals.', '']
    if ledger['schema_version'] == 2:
        old_rule = ('Complete milestones have a scoped proof and route-specific closure evidence. Partial, open, and blocked milestones receive zero until their full acceptance statements are met. Difficulty labels describe the kind of missing theorem; they are not calendar estimates.')
        new_rule = ('Complete atomic gates have a scoped proof and route-specific closure evidence. Partial, open and blocked atoms receive zero. A refined parent records the sum of its complete parts while retaining the original aggregate scientific status; it is not counted twice. Difficulty labels describe the missing theorem and are not calendar estimates.')
        graded = is_graded(ledger)
        if graded:
            new_rule = ('Complete atomic gates have a scoped proof and route-specific closure evidence. Each atomic gate earns its weight times its grade (default: complete 1, partial 1/2, open 0, blocked 0). A refined parent records the sum of its parts while retaining the original aggregate scientific status; it is not counted twice. Difficulty labels describe the missing theorem and are not calendar estimates.')
            old_points = next(line for line in out if line.startswith('These are declared weights of proof obligations.'))
            out[out.index(old_points)] = (
                'These are declared weights of proof obligations. They do not estimate a probability of success, '
                'elapsed research time, or the fraction of a known proof length. The historical 25/100 used a coarser '
                'cross-route rubric. A score changes through a reviewed status change or an other-family reviewed '
                'grade change. The assessment updates below distinguish new proofs from changes of accounting.')
        out = [new_rule if line == old_rule else line for line in out]
        b08 = next(m for m in ledger['milestones'] if m['id'] == 'B08')
        complete_parts = [p['id'] for p, _ in atomic_entries(b08)
                          if p['routes']['wilson_majorana']['status'] == 'complete']
        wilson = result['route_scores']['wilson_majorana']
        banner = [
            '**Versioned B08 refinement; assessment state: ' + result['assessment_state'] + '.**', '',
            ledger['scoring_revision']['accounting_change_reason'], '',
            f'The {result["milestone_count"]} stable milestone identifiers now contain '
            f'{result["atomic_gate_count"]} atomic gates. B08 keeps its original one-point acceptance; '
            f'its original Wilson aggregate status is {b08["routes"]["wilson_majorana"]["status"]}. '
            'Five parts of one fifth each replace its indivisible scoring rule. Complete Wilson parts: '
            + (', '.join(complete_parts) or 'none') + '. Every incomplete part earns zero.', '',
            f'The exact current Wilson total is {wilson.numerator}/{wilson.denominator} = {exact_decimal(wilson)}. '
            f'Native totals are {exact_decimal(result["route_scores"]["native_original"])} and '
            f'{exact_decimal(result["route_scores"]["native_corners"])}. '
            'The previous map 1.0.0 Wilson total is 40. The initial map 1.1 accounting baseline is 201/5 = 40.2; '
            'that baseline change claims zero new mathematical score increment. All sums use exact rational arithmetic.', '',
            '[Frozen original assessment](history/map_1_0_0/assessment.json) · '
            '[B08 refinement, evidence and remaining obligations](B08_refinement_1_1.md)', '',
        ]
        if ledger['map_version'] == '1.2.0':
            banner = [
                '**Versioned B08.2 refinement; assessment state: ' + result['assessment_state'] + '.**', '',
                ledger['scoring_revision']['accounting_change_reason'], '',
                f'The {result["milestone_count"]} stable milestone identifiers contain '
                f'{result["atomic_gate_count"]} atomic gates. All five previous B08 part records remain. '
                'B08.2 keeps its one-fifth budget and complete acceptance, now divided into two atomic tenths. '
                'Only complete leaves earn credit; neither B08.2 nor B08 is counted again. '
                f'Original Wilson B08 is {b08["routes"]["wilson_majorana"]["status"]}; '
                f'B08.2 is {b08["credit_parts"][1]["routes"]["wilson_majorana"]["status"]}. '
                'Complete Wilson atoms: ' + (', '.join(complete_parts) or 'none') + '.', '',
                f'The exact current Wilson total is {wilson.numerator}/{wilson.denominator} = {exact_decimal(wilson)}. '
                f'Native totals are {exact_decimal(result["route_scores"]["native_original"])} and '
                f'{exact_decimal(result["route_scores"]["native_corners"])}. '
                'The prior map-1.1.0 assessment and the revised-map old-evidence baseline both equal 201/5 = 40.2. '
                'This subdivision alone adds zero points. A new 1/10 requires a separately accepted new theorem '
                'and actual immutable proof/review evidence; no prospective result receives credit.', '',
                '[Original map 1.0.0](history/map_1_0_0/assessment.json) · '
                '[Previous map 1.1.0](history/map_1_1_0/assessment.json) · '
                '[B08.2 refinement and evidence](B08_refinement_1_2.md)', '',
            ]
        elif ledger['map_version'] == '1.3.0':
            banner = [
                '**Historical B08.2.2 refinement; current assessment state: ' + result['assessment_state'] + '.**', '',
                'Historical map-refinement record: ' + ledger['scoring_revision']['accounting_change_reason'], '',
                f'The {result["milestone_count"]} stable milestone identifiers contain '
                f'{result["atomic_gate_count"]} atomic gates. Every prior B08 acceptance and route record remains. '
                'B08.2.2 keeps its one-tenth budget and full actual-domain conditioning statement. '
                'Its absolute-calibration leaf has weight 1/50; its remaining actual-domain leaf has weight 4/50. '
                'Only complete leaves earn credit, without a separate parent award. '
                f'Original Wilson B08 is {b08["routes"]["wilson_majorana"]["status"]}. '
                'Complete Wilson atoms: ' + (', '.join(complete_parts) or 'none') + '.', '',
                f'The exact current Wilson total is {wilson.numerator}/{wilson.denominator} = {exact_decimal(wilson)}. '
                f'Native totals are {exact_decimal(result["route_scores"]["native_original"])} and '
                f'{exact_decimal(result["route_scores"]["native_corners"])}. '
                'The prior map-1.2.0 assessment and revised-map old-evidence baseline both equal 403/10 = 40.3. '
                'The subdivision itself added zero points. The refinement separately recorded 1/50 for '
                'accepted absolute physical calibration. Its statement that the actual-domain leaf was partial '
                'records that historical assessment; current atomic statuses and subsequent proof increments '
                'are reported separately. The general-theta family remains unassessed.', '',
                '[Original map 1.0.0](history/map_1_0_0/assessment.json) · '
                '[Previous map 1.1.0](history/map_1_1_0/assessment.json) · '
                '[Previous map 1.2.0](history/map_1_2_0/assessment.json) · '
                '[Absolute-anchor refinement and evidence](B08_refinement_1_3.md)', '',
            ]
        if ledger['map_version'] == '1.4.0':
            tuning = next(part for part in b08['credit_parts'] if part['id'] == 'B08.3')
            banner = [
                '**B08.3 hundredth-unit refinement; assessment state: ' + result['assessment_state'] + '.**', '',
                ledger['scoring_revision']['accounting_change_reason'], '',
                f'The {result["milestone_count"]} stable milestones contain {result["atomic_gate_count"]} atomic gates. '
                'B08.3 retains its one-fifth total and full original tuning acceptance. '
                'Its five scientific obligations have weights 1/100, 1/100, 5/100, 5/100 and 8/100. '
                'The first two recognize separate actual-model theorems; the remaining eighteen hundredths '
                'require actual tuning suppliers. No finite test, reference limit or conditional estimate '
                'is counted as actual tuning. A complete alternative proof retains its original admissibility. '
                f'Original B08 is {b08["routes"]["wilson_majorana"]["status"]}; '
                f'B08.3 is {tuning["routes"]["wilson_majorana"]["status"]}. '
                'Complete Wilson atoms: ' + (', '.join(complete_parts) or 'none') + '.', '',
                f'The exact Wilson total is {wilson.numerator}/{wilson.denominator} = {exact_decimal(wilson)}. '
                f'Native totals are {exact_decimal(result["route_scores"]["native_original"])} and '
                f'{exact_decimal(result["route_scores"]["native_corners"])}. '
                'The frozen map-1.3.0 total remains 202/5 = 40.40. Recognition of two previously uncredited '
                'proved obligations changes the map-1.4.0 old-evidence baseline by 1/50; it claims zero '
                'new mathematical score increment in this revision. New supporting calculations are reported '
                'separately. The general-theta family remains unassessed.', '',
                '[Frozen map 1.3.0](history/map_1_3_0/assessment.json) · '
                '[B08.3 refinement and evidence](B08_refinement_1_4.md)', '',
            ]
        elif ledger['map_version'] == '1.5.0':
            tuning = next(part for part in b08['credit_parts'] if part['id'] == 'B08.3')
            banner = [
                '**B08.3 complete-current supplier refinement; assessment state: ' + result['assessment_state'] + '.**', '',
                ledger['scoring_revision']['accounting_change_reason'], '',
                f'The {result["milestone_count"]} stable milestones contain {result["atomic_gate_count"]} atomic gates. '
                'B08.3 retains its original one-fifth total and every physical tuning requirement. '
                'Its six leaf weights are 1/100, 1/100, 4/100, 4/100, 8/100 and 2/100. '
                'The first two completed obligations retain their prior credit. The final two hundredths '
                'form one shared complete-current normalization and local-transport supplier. '
                'Actual signs and the full admissibility or controlled-residual remainder remain separate. '
                'An alternative complete original tuning proof discharges every child. '
                f'Original B08 is {b08["routes"]["wilson_majorana"]["status"]}; '
                f'B08.3 is {tuning["routes"]["wilson_majorana"]["status"]}. '
                'Complete Wilson atoms: ' + (', '.join(complete_parts) or 'none') + '.', '',
                f'The exact Wilson total is {wilson.numerator}/{wilson.denominator} = {exact_decimal(wilson)}. '
                f'Native totals are {exact_decimal(result["route_scores"]["native_original"])} and '
                f'{exact_decimal(result["route_scores"]["native_corners"])}. '
                'The frozen map-1.4.0 total and this revision\'s old-evidence baseline both remain '
                '2021/50 = 40.42. Subdivision alone adds zero. Only the separately reviewed new supplier '
                'can add its whole 1/50, producing 1011/25 = 40.44. The requested 40.50 requires '
                'additional proved original obligations; the general-theta family remains unassessed.', '',
                '[Frozen map 1.4.0](history/map_1_4_0/assessment.json) · '
                '[Complete-current supplier and evidence](B08_refinement_1_5.md)', '',
            ]
        if ledger['map_version'] == '1.6.0':
            banner = [
                '**Map 1.6.0: independent adjoint overlap route; assessment state: '
                + result['assessment_state'] + '.**', '',
                ledger['scoring_revision']['accounting_change_reason'], '',
                'The 75 existing milestone identifiers, 86 atomic gates and all six category budgets '
                'are unchanged. The overlap route has its own evidence and score; no Wilson or native '
                'credit is transferred automatically. Earlier routes retain their recorded evidence '
                'availability; their historical main-only labels were not re-audited by this route addition.', '',
                '[Frozen map 1.5.0](history/map_1_5_0/README.md) · '
                '[Overlap route specification](overlap_route_1_6.md)', '',
            ]
        if ledger['map_version'] in {'1.7.0', '1.8.0', '1.9.0', '1.10.0', *LIVE_MAPS}:
            breakdown = result['route_credit_breakdown']
            banner = [
                '**Map ' + ledger['map_version'] + ': graded credit; assessment state: ' + result['assessment_state'] + '.**', '',
                ledger['scoring_revision']['accounting_change_reason'], '',
                'Each atomic route record earns its exact weight times a grade. Allowed grades: complete 1; '
                'partial 1/4, 1/2 or 3/4; open or blocked 0 or 1/4. Defaults: complete 1, partial 1/2, open 0, '
                'blocked 0. A grade other than the default needs a stated basis (clauses met and what remains) '
                'and sign-off by a reviewer from a different model family than the author. '
                f'Explicit grades in this ledger: {result["explicit_grade_count"]}.', '',
                '| Route | Complete gates | Graded credit of incomplete gates | Route score | Main-only score |',
                '|---|---:|---:|---:|---:|']
            if 'physical_supplier_audit' in result:
                banner[-2] = banner[-2].replace('Complete gates', 'Weight of complete gates')
            for route in routes:
                banner.append('| {} | {} | {} | {} | {} |'.format(
                    names[route], exact_decimal(breakdown[route]['completed_weight']),
                    exact_decimal(breakdown[route]['graded_incomplete_credit']),
                    exact_decimal(result['route_scores'][route]),
                    exact_decimal(result['main_only_route_scores'][route])))
            if result['route_scores']['adjoint_overlap'] == 100:
                banner += ['', '**A score of 100 means that every listed proof obligation on this route has a '
                           'written argument accepted by AI review.** Those arguments are conditional on the '
                           'cited inputs, including the November 2026 manuscript. It is not a refereed or fully '
                           'formalized proof that the theory has been constructed.']
            if 'main_publication' in result:
                statement = ('The main-only total for each active route equals its own score. '
                             if 'physical_supplier_audit' in result else
                             'Each active route’s main-only total now equals its own reviewed score. ')
                banner += ['', statement +
                           '[Publication audit](../../docs/maintenance/reviews/main_evidence_20261213/README.md) '
                           'covers availability only. All earlier source IDs and scientific grades are retained.']
                for route in ('wilson_majorana', 'adjoint_overlap'):
                    empty = {a['id']: w * grade_of(a['routes'][route]) for m in ledger['milestones']
                             for a, w in atomic_entries(m) if not a['routes'][route]['closure_evidence']
                             and grade_of(a['routes'][route]) > 0}
                    if empty:
                        banner += ['', f'{names[route]} retains {exact_decimal(sum(empty.values()))} '
                                   'points on records without direct closure references ('
                                   + ', '.join(empty) + '). The existing main-only rule counts these '
                                   'records. Verification of direct citations does not audit their '
                                   'separate supporting evidence.']
            banner += ['', '| Route | ' + ' | '.join('grade ' + label for label in result['grade_counts'][routes[0]])
                       + ' |', '|---|' + '---:|' * len(result['grade_counts'][routes[0]])]
            for route in routes:
                banner.append('| ' + names[route] + ' | ' + ' | '.join(
                    str(count) for count in result['grade_counts'][route].values()) + ' |')
            banner += ['', '[Frozen map 1.6.0](history/map_1_6_0/README.md) · '
                       '[Overlap route specification](overlap_route_1_6.md) · [Revision history](revisions.md)', '']
        if 'physical_supplier_audit' in result:
            audit = result['physical_supplier_audit']
            def display(field, route):
                item = audit[field][route]
                return exact_decimal(Fraction(item['numerator'], item['denominator']))
            local_products = ledger['map_version'] == '1.9.0'
            ordered_ward = ledger['map_version'] == '1.10.0'
            spectral = ledger['map_version'] in LIVE_MAPS
            incremental_grade = is_incremental_grade_map(ledger['map_version'])
            mixed_128 = ledger['map_version'] in {'1.28.0','1.35.0'}
            grade_only = ledger['map_version'] == '1.13.0' or (
                incremental_grade and not is_completion_map(ledger['map_version']) and not mixed_128)
            if incremental_grade:
                banner += render_incremental_grade_section(ledger, result, names)
            elif grade_only:
                banner += render_grade_section(ledger, result, names)
            elif ledger['map_version'] == '1.12.0':
                banner += render_spin_section(ledger, result, names)
            elif spectral:
                banner += ['**Physical means, spectral variation and four-space tensor tests**', '',
                           '[Frozen 1.10.0](history/map_1_10_0/assessment.json) · '
                           '[Criteria](spectral_sources_1_11.md) · '
                           '[Evidence schedule](spectral_sources_evidence_1_11.md) · '
                           '[Independent reviews](spectral_sources_scope_1_11.md) · '
                           '[Initial assessment](history/map_1_11_0_initial/assessment.json) · '
                           '[Overlap means](../research/overlap_adjoint_20261205/overlap_folded_scope_dec24.md) · '
                           '[Means assessment](history/map_1_11_0_means/assessment.json) · '
                           '[Overlap step](../research/overlap_adjoint_20261205/overlap_full_activities_scope_dec24.md) · '
                           '[Step assessment](history/map_1_11_0_step/assessment.json) · '
                           '[Overlap trajectory](../research/overlap_adjoint_20261205/overlap_occupied_scope_dec24.md) · '
                           '[Trajectory assessment](history/map_1_11_0_trajectory/assessment.json) · '
                           '[Overlap induction](../research/overlap_adjoint_20261205/overlap_division_scope_dec25.md) · '
                           '[Induction assessment](history/map_1_11_0_induction/assessment.json) · '
                           '[Overlap interaction witness](../research/overlap_adjoint_20261205/overlap_spectrum_scope_dec25.md) · '
                           '[Witness assessment](history/map_1_11_0_witness/assessment.json) · '
                           '[Overlap soft mass](../research/overlap_adjoint_20261205/overlap_charged_scope_dec25.md) · '
                           '[Soft-mass assessment](history/map_1_11_0_mass/assessment.json) · '
                           '[Overlap joint coefficients](../research/overlap_adjoint_20261205/overlap_mixed_scope_dec25.md)', '',
                           'All credited active records now cite a proof. The two dormant native routes '
                           'keep their historical grades and availability. The frozen direct-evidence '
                           'audit below includes empty lists in the last column. Repairs add zero points.', '',
                           '| Route | Old credit with empty references | Old credit without a proof note |',
                           '|---|---:|---:|']
                for route in routes:
                    row = result['direct_evidence_audit']['frozen'][route]
                    values = [x['credit'] for x in (row['empty'], row['no_proof_note'])]
                    banner.append('| ' + names[route] + ' | ' + ' | '.join(
                        exact_decimal(Fraction(v['numerator'], v['denominator'])) for v in values) + ' |')
                banner.append('')
            elif ordered_ward:
                banner += ['**Covariant differences, repeated breakings and ordered Ward identities**', '',
                           '[Frozen 1.9.0](history/map_1_9_0/assessment.json) · '
                           '[Criteria and residual clauses](ordered_ward_1_10.md) · '
                           '[Independent reviews](ordered_ward_scope_1_10.md)', '']
            elif local_products:
                banner += ['**Local gluino products, transformation contacts and multiple currents**', '',
                           '[Frozen 1.8.0](history/map_1_8_0/assessment.json) · '
                           '[Criteria and residual clauses](local_products_1_9.md) · '
                           '[Independent reviews](local_products_scope_1_9.md)', '']
            else:
                banner += ['**Physical source, first defect and bare gauge force assessments**', '',
                           '[Frozen 1.7.0](history/map_1_7_0/assessment.json) · '
                           '[Criteria and residual clauses](physical_suppliers_1_8.md) · '
                           '[Initial review](physical_suppliers_scope_1_8.md) · '
                           '[Overlap force and defect review](../research/overlap_adjoint_20261205/overlap_edge_scope_dec23.md)', '']
            banner += [f'{result["atomic_gate_count"]} atomic gates. The previous 75 aggregate '
                       'statements remain in force. Each refinement allocates the previous weight exactly.', '',
                       '| Route | Old evidence | Allocation change | ' + (
                           'Scope-grade change | Proof change | Reviewed decisions' if mixed_128 else
                           'Scope-grade change | Partial grades reassessed' if grade_only else
                           'Proof change | ' + ('New completions' if spectral else 'First leaves completed')) + ' |',
                       '|---|---:|---:|---:|---:|---|' if mixed_128 else '|---|---:|---:|---:|---|']
            for route in routes:
                completed = [d['atom'] for d in result['scoring_revision']['proof_decisions'] if d['route'] == route]
                banner.append('| ' + ' | '.join([
                    names[route], display('no_new_proof_route_scores_rational', route),
                    display('accounting_only_score_increment_rational', route),
                    *([display('scope_grade_score_increment_rational', route),
                       display('new_mathematical_score_increment_rational', route)] if mixed_128 else
                      [display('scope_grade_score_increment_rational' if grade_only else 'new_mathematical_score_increment_rational', route)]),
                    ', '.join(completed) or 'None']) + ' |')
            parents = 'D03, E12 and E13' if local_products else 'D02, E07 and E10'
            if spectral:
                parents = 'C14, D01, D04, D06, D07 and D10'
            elif ordered_ward:
                parents = 'D03, E08 and E14–E16'
            if ledger['map_version'] in {'1.12.0', '1.13.0'} or incremental_grade:
                nodes = spin_nodes(ledger)
                parents = [k for k, n in nodes.items() if 'credit_parts' in n
                           and n['routes']['adjoint_overlap']['status'] != 'complete']
                parents = 'On the adjoint overlap route the split parents ' + ', '.join(parents[:-1]) + ' and ' + parents[-1]
            if ledger['map_version'] == '1.40.0':
                banner += ['', parents + ' retain frozen historical aggregate statuses. All adjoint overlap atomic leaves are complete at their stated scope; separate unconditional mass-gap goals are not implied.', '']
            elif ledger['map_version'] == '1.39.0':
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult atomic leaves for current closure and credit: all adjoint overlap atomic leaves except D01.2 are complete at stated scope.', '']
            elif ledger['map_version'] == '1.38.0':
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult atomic leaves for current closure and credit: D03, D04, D06, D07, D10, E08, E10, E12, E13, E14, E15 and E16 now have all atomic leaves complete at stated scope.', '']
            elif ledger['map_version'] == '1.37.0':
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult atomic leaves for current closure and credit: D03, D04, D06, D07, D10, E08, E10, E13, E14, E15 and E16 now have all atomic leaves complete at stated scope.', '']
            elif ledger['map_version'] in {'1.35.0', '1.36.0'}:
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult their atomic leaves for current closure and credit: D03, D04, D06, D07, D10, E13, E14, E15 and E16 now have all atomic leaves complete at stated scope. Historical updates remain unchanged.', '']
            elif ledger['map_version'] == '1.34.0':
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult their atomic leaves for current closure and credit: D03, D04, D06, D07, D10, E13 and E14 now have all atomic leaves complete at stated scope. Historical updates remain unchanged.', '']
            elif ledger['map_version'] == '1.33.0':
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult their atomic leaves for current closure and credit: D03, D04, D06, D07, D10 and E14 now have all atomic leaves complete at stated scope. Historical updates remain unchanged.', '']
            elif ledger['map_version'] == '1.32.0':
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult their atomic leaves for current closure and credit: D03, D04, D06, D07 and D10 now have all atomic leaves complete at stated scope. Historical updates remain unchanged.', '']
            elif ledger['map_version'] in {'1.30.0', '1.31.0'}:
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult their '
                           'atomic leaves for current closure and credit: D03, D04, D07 and D10 now '
                           'have all atomic leaves complete at stated scope. Historical updates remain unchanged.', '']
            elif ledger['map_version'] in {'1.28.0', '1.29.0'}:
                banner += ['', parents + ' retain frozen historical aggregate statuses. Consult their '
                           'atomic leaves for current closure and credit: every atomic leaf of D04, D07 '
                           'and D10 is complete on the retained-level mixed composite prescription. '
                           'The active routes keep their distinct source and transport restrictions. '
                           'Historical updates below retain their original scopes.', '']
            else:
                banner += ['', parents + ' remain incomplete. The active routes keep their distinct '
                           'source and transport restrictions. Historical updates below retain their original scopes.', '']
        elif 'assessment_updates' in result and graded:
            audit = result['scoring_revision']['completion_audit']
            banner += ['**Completion record (status changes and proof anchors kept from map 1.6.0):**', '',
                       '| Route | Old-evidence baseline | Historical accepted proof | Later accepted proofs | '
                       'Complete gates | Graded credit of incomplete gates | Current score |',
                       '|---|---:|---:|---:|---:|---:|---:|']
            for route in routes:
                def value(record):
                    return Fraction(record['numerator'], record['denominator'])
                later = sum((value(update['route_point_deltas_rational'][route])
                             for update in result['assessment_updates']), Fraction(0))
                banner.append('| {} | {} | {} | {} | {} | {} | {} |'.format(
                    names[route], exact_decimal(value(audit['no_new_proof_route_scores_rational'][route])),
                    exact_decimal(value(audit['new_mathematical_score_increment_rational'][route])),
                    exact_decimal(later), exact_decimal(result['route_credit_breakdown'][route]['completed_weight']),
                    exact_decimal(result['route_credit_breakdown'][route]['graded_incomplete_credit']),
                    exact_decimal(result['route_scores'][route])))
            banner += ['', 'Only ledger updates strictly after the accepted map 1.6.0 accounting revision '
                       f'`{audit["accepted_revision_commit"]}` appear in the assessment update list. '
                       'Every later accounting-only increment is zero; completed parents receive no additional credit.', '']
        elif 'assessment_updates' in result:
            revision = result['scoring_revision']
            banner += ['**Post-refinement proof accounting under the unchanged map:**', '',
                       '| Route | Historical old-evidence baseline | Historical accepted proof | Later accepted proofs | Current score |',
                       '|---|---:|---:|---:|---:|']
            for route in routes:
                def value(record):
                    return Fraction(record['numerator'], record['denominator'])
                baseline = value(revision['no_new_proof_route_scores_rational'][route])
                historical = value(revision['new_mathematical_score_increment_rational'][route])
                later = sum((value(update['route_point_deltas_rational'][route])
                             for update in result['assessment_updates']), Fraction(0))
                banner.append('| {} | {} | {} | {} | {} |'.format(
                    names[route], str(baseline), str(historical), str(later),
                    exact_decimal(result['route_scores'][route])))
            anchor = revision.get('accepted_proof_commit', revision.get('accepted_revision_commit'))
            anchor_label = 'refinement proof' if 'accepted_proof_commit' in revision else 'accounting revision'
            banner += ['', 'Only ledger updates strictly after the unique accepted ' + anchor_label + ' '
                       f'`{anchor}` appear in the assessment update list. '
                       'Every later accounting-only increment is zero. The original refinement and full '
                       'ledger history remain unchanged; completed parents receive no additional credit.', '']
        out[4:4] = banner
    return '\n'.join(out)


def render_current_supplier_refinement(ledger):
    parent = next(part for milestone in ledger['milestones'] if milestone['id'] == 'B08'
                  for part in milestone['credit_parts'] if part['id'] == 'B08.3')
    supplier = next(part for part in parent['credit_parts'] if part['id'] == 'B08.3.6')
    sources = {source['id']: source for source in ledger['evidence']}
    out = ['# Map 1.5.0: one shared complete-current supplier', '',
           'Generated from the exact [ledger](ledger.json). Revision review status: **'
           + ledger['scoring_revision']['review_status'] + '**. The earlier complete map and assessments '
           'remain in [map 1.4.0](history/map_1_4_0/README.md).', '',
           ledger['scoring_revision']['accounting_change_reason'], '',
           '## Preserved parent acceptance', '']
    out += [str(index) + '. ' + clause for index, clause in enumerate(parent['acceptance'], 1)]
    out += ['', '**Original Wilson route:**', ''] + [
        '- ' + clause for clause in parent['route_acceptance']['wilson_majorana']]
    out += ['', '**Unchanged parent scope:** ' + parent['scope_boundary'], '',
            '**Common construction witness:** ' + parent['common_witness_rule'], '',
            '**Complete conjunction:** ' + parent['credit_conjunction'], '',
            '## Exact budget', '', '| Child | Weight | Wilson status |', '|---|---:|---|']
    out += ['| {} | {}/100 | {} |'.format(child['id'], child['credit_units'],
                                         child['routes']['wilson_majorana']['status'])
            for child in parent['credit_parts']]
    out += ['', 'The weights sum to 20/100 = 1/5. Previously complete leaves retain 1/100 each. '
            'The 8/100 admissibility or controlled-residual remainder and all its physical quantifiers remain. '
            'The new supplier receives no native intermediate credit; a complete original route proof '
            'discharges the whole conjunction.', '', '## Complete B08.3.6 criterion', '']
    out += [str(index) + '. ' + clause for index, clause in enumerate(supplier['acceptance'], 1)]
    out += ['', '**Scope boundary:** ' + supplier['scope_boundary'], '', '## Immutable application evidence', '']
    refs = supplier['routes']['wilson_majorana']['closure_evidence']
    out += (['- ' + evidence_text(ref, sources) for ref in refs] if refs else
            ['Actual immutable closure evidence has not yet been bound; this prepared candidate awards no supplier credit.'])
    out += ['', '## Separate revision review', '']
    refs = ledger['scoring_revision']['review_evidence']
    out += (['- ' + evidence_text(ref, sources) for ref in refs] if refs else
            ['The distinct review pins remain pending.'])
    return '\n'.join(out) + '\n'


def products(ledger):
    result = assess(ledger)
    sources = {s['id']: s for s in ledger['evidence']}
    obstruction_lines = [
        '# Known obstructions and invalid shortcuts', '',
        'This register carries **zero completion points**. It records why certain proposed estimates or proof strategies must be changed before they become future work packets. Its statements keep the scope of their pinned evidence.', '',
        'Generated from [ledger.json](ledger.json); see [the full milestone catalog](catalog.md) for the replacement obligations.', '',
    ]
    for guard in ledger['unscored_guardrails']:
        obstruction_lines += [f'## {guard["id"]}', '', '**' + guard['claim'] + '**', '', guard['reason'], '',
                              'Related milestones: ' + ', '.join(f'[{mid}](catalog.md#{mid.lower()})' for mid in guard['related_milestones']) + '.', '']
        if guard['evidence']:
            obstruction_lines += ['Evidence:', ''] + ['- ' + evidence_text(ref, sources) for ref in guard['evidence']] + ['']
        else:
            obstruction_lines += ['This is an acceptance-condition restriction; it receives no proof credit.', '']
    output = {
        'README.md': render_readme(ledger, result),
        'catalog.md': render_catalog(ledger, result),
        'assessment.json': exact_json(result, indent=2) + '\n',
        'obstructions.md': '\n'.join(obstruction_lines),
    }
    if ledger['map_version'] == '1.5.0':
        output['B08_refinement_1_5.md'] = render_current_supplier_refinement(ledger)
    return output


def spin_reviewed_programs():
    """While 1.12.0 is the live map, the programs are the reviewed ones apart from the two receipt constants."""
    try:
        pins = runpy.run_path(str(HERE / 'published_pin.py'))
        pins['verify_spin_programs'](pins['verify_review'](SPIN_CODE_REVIEW, spin=True))
        return []
    except (KeyError, OSError, ValueError, TypeError) as exc:
        return ['spin programs: ' + str(exc)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['render', 'check', 'replay', 'stages', 'grade-replay', 'grade-transition'],
                        help='replay writes ledger.json of map 1.12.0 from its frozen predecessor and the plan; '
                             'stages prints the totals before and after each step')
    parser.add_argument('--candidate', action='store_true',
                        help='local run before the evidence of map 1.12.0 is on main; publishes nothing')
    parser.add_argument('--version', choices=INCREMENTAL_GRADE_MAPS,
                        help='explicit grade-transition stage; defaults to the latest registered successor')
    args = parser.parse_args()
    if args.version is not None and args.command != 'grade-transition':
        parser.error('--version is only valid for grade-transition')
    current_version = None
    if args.command in ('grade-transition', 'grade-replay', 'replay', 'stages') and (HERE / 'ledger.json').exists():
        try:
            current_version = json.loads((HERE / 'ledger.json').read_text())['map_version']
        except (ValueError, OSError, KeyError, TypeError) as exc:
            print(exc, file=sys.stderr)
            return 1
    if args.command in ('grade-replay', 'replay', 'stages') and is_successor_version(current_version):
        print('The active map is ' + current_version + '; use grade-transition, not a historical replay.', file=sys.stderr)
        return 1
    if args.command == 'grade-transition':
        version = args.version or INCREMENTAL_GRADE_MAPS[-1]
        if args.candidate:
            print('WARNING: local Map ' + version + ' candidate; independent implementation review is pending. '
                  'Nothing here is a publication.', file=sys.stderr)
        try:
            proposal = transition_plan(version)
            if current_version is not None and current_version not in (proposal['predecessor'], version):
                raise ValueError('Transition requires its exact predecessor or the target stage as the active map.')
            ledger = transition_replay(version, candidate=args.candidate, receipt=not args.candidate)
            errors = validate_incremental_grade(ledger, candidate=args.candidate)
            if errors:
                raise ValueError('; '.join(errors))
            result = assess(ledger)
        except (ValueError, OSError, KeyError, TypeError) as exc:
            print(exc, file=sys.stderr)
            return 1
        (HERE / 'ledger.json').write_text(exact_json(ledger) + '\n')
        print(exact_json({'map_version': ledger['map_version'], 'candidate': args.candidate,
                          'route_scores': result['route_scores']}, indent=None))
        return 0
    if args.command == 'grade-replay':
        if args.candidate:
            print('WARNING: local Map 1.13.0 candidate; independent implementation review is pending. Nothing here is a publication.', file=sys.stderr)
        try:
            ledger = overlap_grade_ledger(candidate=args.candidate)
            errors = validate_overlap_grade(ledger, candidate=args.candidate)
            if errors:
                raise ValueError('; '.join(errors))
        except (ValueError, OSError, KeyError, TypeError) as exc:
            print(exc, file=sys.stderr)
            return 1
        (HERE / 'ledger.json').write_text(exact_json(ledger) + '\n')
        print(exact_json({'map_version': ledger['map_version'], 'candidate': args.candidate,
                          'route_scores': assess(ledger)['route_scores']}, indent=None))
        return 0
    if args.candidate:
        current = (json.loads((HERE/'ledger.json').read_text())['map_version']
                   if args.command in ('render', 'check') else None)
        is_grade = current == '1.13.0' or is_incremental_grade_map(current)
        print('WARNING: local Map ' + current + ' candidate; independent implementation review is pending. Nothing here is a publication.'
              if is_grade else 'WARNING: local candidate. The criterion of map 1.12.0 is not on main and this implementation '
              'has no independent review. Nothing here is a publication.', file=sys.stderr)
    if args.command in ('replay', 'stages'):
        if (HERE / 'ledger.json').exists() and json.loads((HERE / 'ledger.json').read_text())['map_version'] == '1.13.0':
            print('Map 1.13.0 is active in this directory; use grade-replay instead of historical 1.12 replay.', file=sys.stderr)
            return 1
        try:
            ledger = overlap_spin_ledger(candidate=args.candidate)
        except ValueError as exc:
            print(exc, file=sys.stderr)
            return 1
        if args.command == 'replay':
            (HERE / 'ledger.json').write_text(exact_json(ledger) + '\n')
        print_spin_stages(ledger)
        return 0
    ledger = json.loads((HERE / 'ledger.json').read_text(), parse_float=Fraction)
    errors = validate(ledger, candidate=args.candidate)
    if not errors and ledger.get('map_version') == '1.12.0' and SPIN_CODE_REVIEW is not None:
        errors = spin_reviewed_programs()
    if not errors and ledger.get('map_version') == '1.13.0' and not args.candidate:
        errors = grade_reviewed_programs()
    if errors:
        print('\n'.join(errors), file=sys.stderr)
        return 1
    output = products(ledger)
    if args.command == 'render':
        for name, content in output.items():
            (HERE / name).write_text(content)
    else:
        stale = [name for name, content in output.items() if not (HERE / name).exists() or (HERE / name).read_text() != content]
        if stale:
            print('Stale generated files: ' + ', '.join(stale), file=sys.stderr)
            return 1
    result = assess(ledger)
    print(exact_json({
        'valid': True, 'milestones': result['milestone_count'],
        'total_points': result['total_points'], 'route_scores': result['route_scores'],
        'main_only_route_scores': result['main_only_route_scores'],
        'headline': result['headline_score'], 'cross_route_coverage': result['cross_route_coverage'],
    } | ({'atomic_gates': result['atomic_gate_count'], 'assessment_state': result['assessment_state']}
         if ledger['schema_version'] == 2 else {})
        | ({'main_only_before_the_merge': {
            r: Fraction(v['numerator'], v['denominator']) for r, v in
            result['local_candidate']['main_only_route_scores_before_the_merge_rational'].items()}}
           if 'local_candidate' in result else {}), indent=None))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
