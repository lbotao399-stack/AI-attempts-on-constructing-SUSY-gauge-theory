#!/usr/bin/env python3
"""Validate and render the N=1 SU(2) proof-obligation ledger.

This checks accounting, references, and document consistency, not mathematical
truth. It has no third-party dependencies and makes no network requests.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATUS = {'complete', 'partial', 'open', 'blocked'}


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


def route_credit(milestone, route, sources, main_only=False):
    return sum((weight for part, weight in atomic_entries(milestone)
                if part['routes'][route]['status'] == 'complete'
                and (not main_only or all(
                    sources[ref['source']]['availability'] == 'assessed_main'
                    for ref in part['routes'][route]['closure_evidence']))), Fraction(0))


def rational_record(value):
    value = Fraction(value)
    return {'numerator': value.numerator, 'denominator': value.denominator}


def post_revision_updates(ledger):
    """Copy only later proof updates; the accepted refinement is already counted."""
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


def validate(ledger):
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
                ('1.4.0', '1.5.0'), ('1.5.0', '1.6.0')}:
            errors.append('Schema 2 supports the declared map 1.1.0 through 1.6.0 revisions.')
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


def assess(ledger):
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
    text += f' ({location}; {src["kind"].replace("_", " ")})'
    if ref['scope']:
        text += ' — ' + ref['scope']
    return text


def render_credit_parts(milestone, names, sources):
    out = ['', '**Versioned atomic credit within this unchanged parent:**', '',
           milestone.get('credit_refinement_conjunction', milestone['credit_conjunction']), '',
           'The parent acceptance and original aggregate route records above are retained. '
           'Only complete parts earn their whole declared weight; the parent is not counted again.', '']
    for part, weight in part_entries(milestone):
        refined = 'credit_parts' in part
        heading = '#' * (3 + part['id'].count('.'))
        out += [f'{heading} {part["id"]}', '',
                f'**{part["title"]} — {weight.numerator}/{weight.denominator} point ({exact_decimal(weight)}).**', '',
                '| Route | Part status | Earned |', '|---|---|---:|']
        for route, state in part['routes'].items():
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


def render_catalog(ledger, result):
    sources = {s['id']: s for s in ledger['evidence']}
    names = {r['id']: r['title'] for r in ledger['routes']}
    out = ['# Complete milestone catalog', '',
           f'**Map {ledger["map_version"]} · {result["milestone_count"]} milestones · {result["total_points"]} points · assessed {ledger["assessment_date"]}.**', '',
           'Generated from [ledger.json](ledger.json). Read [the scoring and revision rules](workflow.md) and [the scope audit](scope_audit.md) before interpreting completion.', '',
           'A milestone receives its whole weight only on routes marked **complete**. Partial, open, and blocked receive zero. Evidence is pinned; an open pull request is explicitly labeled. Dependencies state the intended proof architecture, not a requirement to postpone every preliminary calculation.', '',
           ' | '.join(f'[{g["id"]}: {g["title"]}](#{g["id"].lower()})' for g in ledger['categories']), '']
    if ledger['schema_version'] == 2:
        out[6] = ('Each atomic gate receives its whole weight only on routes marked complete. '
                  'Partial, open and blocked atoms receive zero. A refined parent earns only the sum of its complete parts; '
                  'its unchanged original aggregate status does not add a second credit.')
        out += [f'**{result["atomic_gate_count"]} atomic gates within {result["milestone_count"]} stable milestone identifiers.**', '',
                '**Assessment state:** ' + result['assessment_state'] + '. Historical map-refinement record: '
                + ledger['scoring_revision']['accounting_change_reason'], '',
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
    for group in ledger['categories']:
        out += [f'## {group["id"]}', '', f'**{group["title"]} — {group["weight"]} points.**', '', group['purpose'], '']
        for m in [m for m in ledger['milestones'] if m['category'] == group['id']]:
            out += [f'### {m["id"]}', '', f'**{m["title"]} — {m["weight"]} ' + ('point.**' if m['weight'] == 1 else 'points.**'), '',
                    '| Route | Status | Earned | Closure evidence availability |', '|---|---|---:|---|']
            for route, state in m['routes'].items():
                earned = route_credit(m, route, sources)
                if not earned:
                    availability = 'Not closed'
                elif route_credit(m, route, sources, main_only=True) == earned:
                    availability = 'Assessed main'
                else:
                    availability = 'Includes open pull-request evidence'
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
                out += render_credit_parts(m, names, sources)
            out += ['']
    return '\n'.join(out).rstrip() + '\n'


def render_readme(ledger, result):
    names = {r['id']: r['title'] for r in ledger['routes']}
    routes = list(names)
    sources = {s['id']: s for s in ledger['evidence']}
    native_open = sorted({
        m['id'] for m in ledger['milestones']
        for route, state in m['routes'].items()
        if route.startswith('native_') and state['status'] == 'complete'
        and any(sources[ref['source']]['availability'] == 'open_pull_request'
                for ref in state['closure_evidence'])
    })
    out = ['# N=1 SU(2): a revisable 100-point construction map', '',
           f'**{result["milestone_count"]} concrete milestones · {result["total_points"]} points · version {ledger["map_version"]} · assessed {ledger["assessment_date"]}.**', '',
           '[Full milestone catalog](catalog.md) · [Machine-readable ledger](ledger.json) · [How to work and revise the map](workflow.md) · [Scope audit](scope_audit.md) · [Known obstructions](obstructions.md) · [Revision history](revisions.md)', '',
           '## What completion means', '', ledger['completion_target'], '',
           'The finite regulator is the exact definition of the integral before its lattice spacing is removed. The physical source hierarchy means all the correlation functions generated by the declared local observables. The continuum construction must retain an interaction-sensitive observable, a positive physical state space, and local spacetime dynamics. Current identities then require both separated-point conservation and the collision terms that specify transformations. Finally the spatially integrated currents must exist as operators and obey the supersymmetry algebra on common domains.', '',
           'A mass-gap theorem, confinement, an exact condensate value, and a classification of every vacuum are outside this completion target. They can be added by a justified map revision.', '',
           '## Current score', '',
           f'**Strongest coherent route: {exact_decimal(result["headline_score"])}/100, including scoped proof evidence in open pull requests. Main-only strongest route: {exact_decimal(result["main_only_headline_score"])}/100.**', '',
           '| Area | Milestones | Budget | ' + ' | '.join(names[r] for r in routes) + ' |',
           '|---|---:|---:|' + '---:|' * len(routes)]
    for g in result['categories']:
        out.append(f'| [{g["id"]}: {g["title"]}](catalog.md#{g["id"].lower()}) | {g["count"]} | {g["budget"]} | ' + ' | '.join(exact_decimal(g['scores'][r]) for r in routes) + ' |')
    out += [f'| **Total** | **{result["milestone_count"]}** | **100** | ' + ' | '.join(f'**{exact_decimal(result["route_scores"][r])}**' for r in routes) + ' |', '',
            '| Evidence included | ' + ' | '.join(names[r] for r in routes) + ' |', '|---|' + '---:|' * len(routes),
            '| Assessed main only | ' + ' | '.join(exact_decimal(result['main_only_route_scores'][r]) for r in routes) + ' |',
            '| Assessed main plus reviewed open pull requests | ' + ' | '.join(exact_decimal(result['route_scores'][r]) for r in routes) + ' |', '',
            f'The cross-route inventory covers **{exact_decimal(result["cross_route_coverage"])}/100**; it is not the completion of one theory. Native closures using open pull-request evidence: {", ".join(native_open) or "none"}. Wilson’s credited interface and its additional blocking/current proofs currently use reviewed open pull-request contributions. Every route-level closure in the catalog identifies its sources.', '',
            'These are declared weights of proof obligations. They do not estimate a probability of success, elapsed research time, or the fraction of a known proof length. The historical 25/100 used a coarser cross-route rubric. The initial roadmap contribution added no scientific completion points; subsequent proof contributions change the score only when their unchanged acceptance conditions pass review. The assessment updates below distinguish those new proofs from changes of accounting.', '',
            '**No route has completed a D or F milestone.** The existing local current identities and subtractions in E do not yet give a conserved renormalized supercurrent or a charge algebra.', '',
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
    for branch in ledger['evidence_branches']:
        out.append(f'- Open pull request [#{branch["pull_request"]}](https://github.com/{ledger["repository"]}/pull/{branch["pull_request"]}): [`{branch["commit"]}`](https://github.com/{ledger["repository"]}/commit/{branch["commit"]}).')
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
        if 'assessment_updates' in result:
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['render', 'check'])
    args = parser.parse_args()
    ledger = json.loads((HERE / 'ledger.json').read_text(), parse_float=Fraction)
    errors = validate(ledger)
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
         if ledger['schema_version'] == 2 else {}), indent=None))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
