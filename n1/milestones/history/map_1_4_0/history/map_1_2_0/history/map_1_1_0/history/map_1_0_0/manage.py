#!/usr/bin/env python3
"""Validate and render the N=1 SU(2) proof-obligation ledger.

This checks accounting, references, and document consistency, not mathematical
truth. It has no third-party dependencies and makes no network requests.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATUS = {'complete', 'partial', 'open', 'blocked'}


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

    def references(items, owner):
        for ref in items:
            if ref['source'] not in sources:
                errors.append(f'{owner}: unknown source {ref["source"]}.')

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

    # Dependencies describe the declared proof architecture, so a cycle must
    # be resolved explicitly rather than hidden by a favorable point total.
    graph = {m['id']: m['dependencies'] for m in milestones}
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
    scores = {r: 0 for r in routes}
    merged = dict(scores)
    groups = []
    counts = {r: Counter() for r in routes}
    coverage = 0
    main_coverage = 0
    for group in ledger['categories']:
        items = [m for m in ledger['milestones'] if m['category'] == group['id']]
        group_scores = {r: 0 for r in routes}
        for m in items:
            complete_here, main_here = False, False
            for route, state in m['routes'].items():
                counts[route][state['status']] += 1
                if state['status'] != 'complete':
                    continue
                complete_here = True
                scores[route] += m['weight']
                group_scores[route] += m['weight']
                if all(sources[ref['source']]['availability'] == 'assessed_main' for ref in state['closure_evidence']):
                    merged[route] += m['weight']
                    main_here = True
            if complete_here:
                coverage += m['weight']
            if main_here:
                main_coverage += m['weight']
        groups.append({'id': group['id'], 'title': group['title'], 'count': len(items), 'budget': group['weight'], 'scores': group_scores})
    return {
        'map_version': ledger['map_version'], 'assessment_date': ledger['assessment_date'],
        'milestone_count': len(ledger['milestones']), 'total_points': sum(g['budget'] for g in groups),
        'route_scores': scores, 'main_only_route_scores': merged,
        'headline_score': max(scores.values()), 'main_only_headline_score': max(merged.values()),
        'cross_route_coverage': coverage, 'main_only_cross_route_coverage': main_coverage,
        'categories': groups,
        'status_counts': {r: {s: counts[r][s] for s in sorted(STATUS)} for r in routes},
        'scope': 'Proof-obligation accounting under this map; no probability, duration, or fraction of known proof length is inferred.',
    }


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


def render_catalog(ledger, result):
    sources = {s['id']: s for s in ledger['evidence']}
    names = {r['id']: r['title'] for r in ledger['routes']}
    out = ['# Complete milestone catalog', '',
           f'**Map {ledger["map_version"]} · {result["milestone_count"]} milestones · {result["total_points"]} points · assessed {ledger["assessment_date"]}.**', '',
           'Generated from [ledger.json](ledger.json). Read [the scoring and revision rules](workflow.md) and [the scope audit](scope_audit.md) before interpreting completion.', '',
           'A milestone receives its whole weight only on routes marked **complete**. Partial, open, and blocked receive zero. Evidence is pinned; an open pull request is explicitly labeled. Dependencies state the intended proof architecture, not a requirement to postpone every preliminary calculation.', '',
           ' | '.join(f'[{g["id"]}: {g["title"]}](#{g["id"].lower()})' for g in ledger['categories']), '']
    for group in ledger['categories']:
        out += [f'## {group["id"]}', '', f'**{group["title"]} — {group["weight"]} points.**', '', group['purpose'], '']
        for m in [m for m in ledger['milestones'] if m['category'] == group['id']]:
            out += [f'### {m["id"]}', '', f'**{m["title"]} — {m["weight"]} ' + ('point.**' if m['weight'] == 1 else 'points.**'), '',
                    '| Route | Status | Earned | Closure evidence availability |', '|---|---|---:|---|']
            for route, state in m['routes'].items():
                earned = m['weight'] if state['status'] == 'complete' else 0
                if not earned:
                    availability = 'Not closed'
                elif all(sources[ref['source']]['availability'] == 'assessed_main' for ref in state['closure_evidence']):
                    availability = 'Assessed main'
                else:
                    availability = 'Includes open pull-request evidence'
                out.append(f'| {names[route]} | {state["status"]} | {earned}/{m["weight"]} | {availability} |')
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
           f'**Strongest coherent route: {result["headline_score"]}/100, including scoped proof evidence in open pull requests. Main-only strongest route: {result["main_only_headline_score"]}/100.**', '',
           '| Area | Milestones | Budget | Native original | Native four-corner | Wilson–Majorana |', '|---|---:|---:|---:|---:|---:|']
    for g in result['categories']:
        out.append(f'| [{g["id"]}: {g["title"]}](catalog.md#{g["id"].lower()}) | {g["count"]} | {g["budget"]} | ' + ' | '.join(str(g['scores'][r]) for r in routes) + ' |')
    out += [f'| **Total** | **{result["milestone_count"]}** | **100** | ' + ' | '.join(f'**{result["route_scores"][r]}**' for r in routes) + ' |', '',
            '| Evidence included | Native original | Native four-corner | Wilson–Majorana |', '|---|---:|---:|---:|',
            '| Assessed main only | ' + ' | '.join(str(result['main_only_route_scores'][r]) for r in routes) + ' |',
            '| Assessed main plus reviewed open pull requests | ' + ' | '.join(str(result['route_scores'][r]) for r in routes) + ' |', '',
            f'The cross-route inventory covers **{result["cross_route_coverage"]}/100**; it is not the completion of one theory. Native closures using open pull-request evidence: {", ".join(native_open) or "none"}. Wilson’s credited interface and its additional blocking/current proofs currently use reviewed open pull-request contributions. Every route-level closure in the catalog identifies its sources.', '',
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
    return '\n'.join(out)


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
    return {
        'README.md': render_readme(ledger, result),
        'catalog.md': render_catalog(ledger, result),
        'assessment.json': json.dumps(result, ensure_ascii=False, indent=2) + '\n',
        'obstructions.md': '\n'.join(obstruction_lines),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['render', 'check'])
    args = parser.parse_args()
    ledger = json.loads((HERE / 'ledger.json').read_text())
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
    print(json.dumps({
        'valid': True, 'milestones': result['milestone_count'],
        'total_points': result['total_points'], 'route_scores': result['route_scores'],
        'main_only_route_scores': result['main_only_route_scores'],
        'headline': result['headline_score'], 'cross_route_coverage': result['cross_route_coverage'],
    }, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
