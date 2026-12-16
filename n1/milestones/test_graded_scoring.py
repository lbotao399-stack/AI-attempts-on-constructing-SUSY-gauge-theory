#!/usr/bin/env python3
"""Map 1.7.0 graded credit (graded_v1).

Each atomic route record earns weight x grade. Legacy maps keep their
whole-weight rule. Grade fixtures below are in-memory only; they assert no
mathematics and are never written.
"""
from __future__ import annotations

import copy
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
FINAL_1_6_0 = HERE / 'history/map_1_6_0'
SPEC = importlib.util.spec_from_file_location('graded_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manager)
ROUTES = ('native_original', 'native_corners', 'wilson_majorana', 'adjoint_overlap')
DEFAULT = {'complete': Fraction(1), 'partial': Fraction(1, 2), 'open': Fraction(0), 'blocked': Fraction(0)}


def read(path):
    return json.loads(Path(path).read_text(), parse_float=Fraction)


def current():
    return read(HERE / 'ledger.json')


def frozen():
    return read(FINAL_1_6_0 / 'ledger.json')


def migration():
    """Rebuild the original graded migration and verify its full immutable ledger bytes."""
    old = frozen()
    live = current()
    old.update(map_version='1.7.0', assessment_date='2026-12-06', scoring=live['scoring'],
               scoring_revision=live['scoring_revision'])
    for milestone in old['milestones']:
        for record, _ in [(milestone, None), *manager.part_entries(milestone)]:
            for (node, field), (legacy, graded) in manager.GRADED_TEXT_REPLACEMENTS.items():
                if node == record['id']:
                    record[field] = record[field].replace(legacy, graded)
    blob = manager.git_blob((manager.exact_json(old) + '\n').encode())
    if blob != 'f43d0c9bc2c416be4e5b0a1a3fb83184e07c8a1b':
        raise AssertionError('Original map 1.7.0 migration ledger changed: ' + blob)
    return old


def sources(ledger):
    return {source['id']: source for source in ledger['evidence']}


def on_main(state, ledger):
    known = sources(ledger)
    return all(known[ref['source']]['availability'] == 'assessed_main' for ref in state['closure_evidence'])


def find_state(ledger, status, unrefined=True):
    for milestone in ledger['milestones']:
        if unrefined and 'credit_parts' in milestone:
            continue
        for part, weight in manager.atomic_entries(milestone):
            if not unrefined and part is milestone:
                continue
            for route in ROUTES:
                if part['routes'][route]['status'] == status:
                    return part, route, weight
    raise AssertionError('no ' + status + ' record')


def scope_review_ref(ledger):
    source = next(s for s in ledger['evidence'] if s['kind'] == 'scope_review')
    return {'source': source['id'], 'sections': 'Synthetic fixture', 'scope': 'Synthetic grade review fixture.'}


def proof_note_ref(ledger):
    source = next(s for s in ledger['evidence'] if s['kind'] == 'proof_note')
    return {'source': source['id'], 'sections': 'Synthetic fixture', 'scope': 'Synthetic fixture.'}


def raise_grade(ledger, state, grade, **changes):
    state['grade'] = grade
    state['grade_basis'] = 'Synthetic fixture: clauses 1-2 met; clause 3 remains.'
    state['grade_review'] = {'reviewer': 'Synthetic reviewer', 'reviewer_family': 'GPT',
                             'author_family': 'Claude', 'evidence': [scope_review_ref(ledger)]}
    for key, value in changes.items():
        if value is None:
            state['grade_review'].pop(key, None)
        else:
            state['grade_review'][key] = value


class GradedScoring(unittest.TestCase):
    def test_01_current_ledger_is_valid_graded_map(self):
        data = current()
        self.assertEqual(manager.validate(data), [])
        self.assertEqual((data['map_version'], data['schema_version'], data['scoring']['rule']),
                         ('1.7.0', 2, 'graded_v1'))
        self.assertEqual(manager.assess(data)['explicit_grade_count'], 0)

    def test_02_migration_scores_are_weight_times_default_grade(self):
        data = migration()
        result = manager.assess(data)
        scores = {route: Fraction(0) for route in ROUTES}
        main = dict(scores)
        completed = dict(scores)
        coverage = main_coverage = Fraction(0)
        for milestone in data['milestones']:
            for part, weight in manager.atomic_entries(milestone):
                best = best_main = Fraction(0)
                for route in ROUTES:
                    state = part['routes'][route]
                    grade = DEFAULT[state['status']]
                    scores[route] += weight * grade
                    completed[route] += weight if state['status'] == 'complete' else 0
                    best = max(best, grade)
                    if on_main(state, data):
                        main[route] += weight * grade
                        best_main = max(best_main, grade)
                coverage += weight * best
                main_coverage += weight * best_main
        self.assertEqual(result['route_scores'], scores)
        self.assertEqual(result['main_only_route_scores'], main)
        self.assertEqual(result['cross_route_coverage'], coverage)
        self.assertEqual(result['main_only_cross_route_coverage'], main_coverage)
        self.assertEqual(result['headline_score'], max(scores.values()))
        self.assertEqual(scores, dict(zip(ROUTES, (Fraction(199, 5), Fraction(189, 5), Fraction(1177, 25), Fraction(194, 5)))))
        self.assertEqual(main, dict(zip(ROUTES, (Fraction(174, 5), Fraction(164, 5), Fraction(33, 5), Fraction(124, 5)))))
        self.assertEqual((coverage, result['headline_score']), (Fraction(262, 5), Fraction(1177, 25)))
        for route in ROUTES:
            record = result['route_credit_breakdown'][route]
            self.assertEqual(record['completed_weight'], completed[route])
            self.assertEqual(record['completed_weight'] + record['graded_incomplete_credit'], scores[route])
            self.assertEqual(sum(result['grade_counts'][route].values()), 86)
        self.assertEqual(sum(group['scores'][route] for group in result['categories']
                             for route in ROUTES), sum(scores.values()))

    def test_03_legacy_map_1_6_0_scores_and_products_unchanged(self):
        old = frozen()
        self.assertEqual(manager.validate(old), [])
        result = manager.assess(old)
        self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), Fraction(184, 5)))))
        self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, Fraction(114, 5)))))
        for name, content in manager.products(old).items():
            self.assertEqual(content, (FINAL_1_6_0 / name).read_text(), name)
        view = manager.legacy_view(migration())
        view['assessment_date'] = old['assessment_date']
        self.assertEqual(view, old)

    def test_04_every_history_ledger_still_validates(self):
        for path in sorted((HERE / 'history').glob('map_1_*_0/ledger.json')):
            with self.subTest(path=path.parent.name):
                data = read(path)
                self.assertFalse(manager.is_graded(data))
                self.assertEqual(manager.validate(data), [])
        for name in ('map_1_5_0', 'map_1_6_0'):
            data = read(HERE / 'history' / name / 'ledger.json')
            self.assertEqual(manager.exact_json(manager.assess(data), indent=2) + '\n',
                             (HERE / 'history' / name / 'assessment.json').read_text(), name)

    def test_05_allowed_grades_per_status(self):
        cases = [('complete', Fraction(3, 4)), ('complete', 0), ('partial', 0), ('partial', 1),
                 ('open', Fraction(1, 2)), ('open', 1), ('blocked', Fraction(1, 2)),
                 ('partial', Fraction(1, 3)), ('open', 0.25), ('open', True)]
        for status, grade in cases:
            with self.subTest(status=status, grade=grade):
                data = current()
                part, route, _ = find_state(data, 'open' if status == 'blocked' else status)
                state = part['routes'][route]
                state['status'] = status
                raise_grade(data, state, grade)
                errors = manager.validate(data)
                self.assertTrue(any('grade' in error for error in errors), errors)

    def test_06_missing_basis_review_family_or_scope_review_is_rejected(self):
        mutations = {
            'basis': lambda state, data: state.pop('grade_basis'),
            'empty_basis': lambda state, data: state.update(grade_basis='  '),
            'review': lambda state, data: state.pop('grade_review'),
            'reviewer': lambda state, data: state['grade_review'].pop('reviewer'),
            'same_family': lambda state, data: state['grade_review'].update(reviewer_family='claude '),
            'no_scope_review': lambda state, data: state['grade_review'].update(evidence=[proof_note_ref(data)]),
            'no_evidence': lambda state, data: state['grade_review'].update(evidence=[]),
            'unknown_source': lambda state, data: state['grade_review'].update(
                evidence=[{'source': 'missing:path', 'sections': '', 'scope': ''}]),
        }
        for name, mutate in mutations.items():
            with self.subTest(mode=name):
                data = current()
                part, route, _ = find_state(data, 'open')
                state = part['routes'][route]
                raise_grade(data, state, Fraction(1, 4))
                mutate(state, data)
                self.assertNotEqual(manager.validate(data), [])

    def test_07_stray_grade_fields_are_rejected(self):
        data = current()
        b08 = next(m for m in data['milestones'] if m['id'] == 'B08')
        raise_grade(data, b08['routes']['native_original'], Fraction(1, 2))
        self.assertTrue(any('refined group' in e for e in manager.validate(data)))
        data = current()
        part, route, _ = find_state(data, 'open')
        part['routes'][route]['grade_basis'] = 'Basis without a grade.'
        self.assertTrue(any('without an explicit grade' in e for e in manager.validate(data)))
        old = frozen()
        part, route, _ = find_state(old, 'partial')
        raise_grade(old, part['routes'][route], Fraction(3, 4))
        self.assertTrue(any('require scoring.rule' in e for e in manager.validate(old)))

    def test_08_valid_other_family_raise_adds_exact_points(self):
        base = manager.assess(current())
        for status, grade, leaf in (('open', Fraction(1, 4), False), ('partial', Fraction(3, 4), False),
                                    ('partial', Fraction(1, 4), False), ('partial', Fraction(3, 4), True)):
            with self.subTest(status=status, grade=grade, leaf=leaf):
                data = current()
                part, route, weight = find_state(data, status, unrefined=not leaf)
                raise_grade(data, part['routes'][route], grade)
                self.assertEqual(manager.validate(data), [])
                result = manager.assess(data)
                delta = weight * (grade - DEFAULT[status])
                self.assertEqual(result['route_scores'][route], base['route_scores'][route] + delta)
                self.assertEqual(result['explicit_grade_count'], 1)
                for other in ROUTES:
                    if other != route:
                        self.assertEqual(result['route_scores'][other], base['route_scores'][other])
                self.assertEqual(result['route_credit_breakdown'][route]['completed_weight'],
                                 base['route_credit_breakdown'][route]['completed_weight'])
        data = current()
        part, route, _ = find_state(data, 'partial')
        part['routes'][route]['grade'] = Fraction(1, 2)
        self.assertEqual(manager.validate(data), [])
        self.assertEqual(manager.assess(data)['route_scores'], base['route_scores'])

    def test_09_revision_arithmetic_and_audit_continuity(self):
        data = migration()
        revision = data['scoring_revision']
        old = manager.assess(frozen())
        now = manager.assess(data)
        def value(record):
            return Fraction(record['numerator'], record['denominator'])
        for kind, key in (('', 'route_scores'), ('main_only_', 'main_only_route_scores')):
            previous = {r: value(x) for r, x in revision['previous_' + kind + 'route_scores_rational'].items()}
            increment = {r: value(x) for r, x in revision['graded_' + kind + 'increment_rational'].items()}
            revised = {r: value(x) for r, x in revision['revised_' + kind + 'route_scores_rational'].items()}
            self.assertEqual(previous, old[key])
            self.assertEqual(revised, now[key])
            self.assertEqual({r: previous[r] + increment[r] for r in ROUTES}, revised)
        self.assertEqual((revision['review_status'], revision['review_basis'], revision['distinct_code_review']),
                         ('accepted', 'owner_directive', 'pending'))
        self.assertEqual(revision['completion_audit'], frozen()['scoring_revision'])
        self.assertEqual(data['scoring']['legacy_map_1_6_0'], frozen()['scoring'])
        tampers = {
            'increment': lambda d: d['scoring_revision']['graded_increment_rational'].update(
                wilson_majorana={'numerator': 1, 'denominator': 1}),
            'previous': lambda d: d['scoring_revision']['previous_main_only_route_scores_rational'].update(
                wilson_majorana={'numerator': 1, 'denominator': 1}),
            'audit': lambda d: d['scoring_revision']['completion_audit'].update(review_status='pending'),
            'legacy': lambda d: d['scoring']['legacy_map_1_6_0'].update(headline='Union of routes.'),
            'basis': lambda d: d['scoring_revision'].pop('review_basis'),
            'directive': lambda d: d['scoring_revision']['owner_directive'].update(text=' '),
            'code_review': lambda d: d['scoring_revision'].pop('distinct_code_review'),
            'not_graded': lambda d: d['scoring'].pop('rule'),
        }
        for name, tamper in tampers.items():
            with self.subTest(mode=name):
                changed = current()
                tamper(changed)
                self.assertNotEqual(manager.validate(changed), [])

    def test_10_completion_history_audit_stays_in_force(self):
        data = current()
        part, route, _ = find_state(data, 'partial')
        state = part['routes'][route]
        state.update(status='complete', closure_evidence=[proof_note_ref(data), scope_review_ref(data)],
                     hypothesis_checks=['Synthetic fixture.'], remaining_condition='')
        errors = manager.validate(data)
        self.assertTrue(any('post-revision proof updates disagrees' in e for e in errors), errors)

    def test_11_generated_products_are_current_and_use_graded_wording(self):
        data = current()
        for name, content in manager.products(data).items():
            self.assertEqual((HERE / name).read_text(), content, name)
        texts = [value for key, value in data['scoring'].items() if isinstance(value, str)]
        texts += [manager.products(data)['README.md'], manager.products(data)['catalog.md'].split('## A')[0],
                  manager.assess(data)['scope']]
        for text in texts:
            for phrase in ('only when complete', 'earn zero', 'receive zero', 'Only complete parts'):
                self.assertNotIn(phrase, text.split('**Assessment update:**')[0])

    def test_12_only_the_whole_weight_sentence_of_three_conjunctions_changed(self):
        data, old = current(), frozen()
        def nodes(ledger):
            found = {}
            def walk(record):
                found[record['id']] = record
                for part in record.get('credit_parts', []):
                    walk(part)
            for milestone in ledger['milestones']:
                walk(milestone)
            return found
        live, before = nodes(data), nodes(old)
        for (node, field), (legacy, graded) in manager.GRADED_TEXT_REPLACEMENTS.items():
            self.assertEqual(live[node][field], before[node][field].replace(legacy, graded))
            self.assertNotEqual(live[node][field], before[node][field])
        for node, record in live.items():
            for field in ('credit_conjunction', 'credit_refinement_conjunction'):
                if field in record and (node, field) not in manager.GRADED_TEXT_REPLACEMENTS:
                    self.assertEqual(record[field], before[node][field], (node, field))
        def b08_3(ledger):
            return nodes(ledger)['B08.3']
        tampers = {
            'other_words': lambda d: b08_3(d).update(credit_conjunction=b08_3(d)['credit_conjunction'].replace(
                'counted once', 'counted twice')),
            'old_sentence': lambda d: b08_3(d).update(credit_conjunction=before['B08.3']['credit_conjunction']),
            'unlisted_node': lambda d: nodes(d)['B08.2.2'].update(credit_conjunction=nodes(d)['B08.2.2'][
                'credit_conjunction'] + ' Extra.'),
        }
        for name, tamper in tampers.items():
            with self.subTest(mode=name):
                changed = current()
                tamper(changed)
                self.assertNotEqual(manager.validate(changed), [])

    def before_main_publication(self, live):
        """Reverse only the availability update before all historical assertions."""
        initial = copy.deepcopy(live)
        audit = initial.pop('main_publication')
        self.assertEqual(initial['assessed_main'], audit['commit'])
        self.assertEqual(initial['main_evidence_commits'].pop(), audit['commit'])
        self.assertEqual(len(initial['evidence']), 1288 + 191 + 3)
        self.assertEqual({row['commit'] for row in initial['evidence'][1288:]}, {audit['commit']})
        self.assertEqual([row['id'] for row in initial['evidence'][-3:]], audit['reviews'])
        del initial['evidence'][1288:]
        initial.update(assessed_main=audit['previous_main'], assessed_main_tree=audit['previous_main_tree'],
                       assessment_date=audit['previous_date'])
        refs = sources(live)
        replaced = set()
        total = 0
        for route in ('wilson_majorana', 'adjoint_overlap'):
            current_scope = initial['route_assessment_scopes'][route]
            self.assertEqual(current_scope['assessed_main'], audit['commit'])
            initial['route_assessment_scopes'][route] = current_scope['prior_scope_before_main_publication']
            for milestone in initial['milestones']:
                for part, _ in [(milestone, None), *manager.part_entries(milestone)]:
                    state = part['routes'][route]
                    for ref in state['closure_evidence']:
                        if 'previous_source' in ref:
                            total += 1
                            source = ref.pop('previous_source')
                            original, new = refs[source], refs[ref['source']]
                            self.assertEqual(original['availability'], 'open_pull_request')
                            self.assertEqual((new['commit'], new['availability'], new['kind'], new['blob_sha']),
                                             (audit['commit'], 'assessed_main', original['kind'], original['blob_sha']))
                            replaced.add((source, new['id']))
                            ref['source'] = source
                    key = route + ':' + part['id']
                    if key == 'wilson_majorana:B08.3.3':
                        state['closure_note'] = audit['previous_availability_text'][key]
                    if part['id'] == 'E08':
                        state['hypothesis_checks'][-1] = audit['previous_availability_text'][key]
        self.assertEqual((total, len(replaced), len({new for old, new in replaced})), (294, 193, 191))
        self.assertEqual(manager.git_blob((manager.exact_json(initial) + '\n').encode()),
                         '247ea74b8bf2b5a803ebe017fe132760790d4cd4')
        return initial

    def test_15_publication_is_availability_only(self):
        data = current()
        baseline = self.before_main_publication(data)
        current_result = manager.assess(data)
        old = manager.assess(baseline)
        self.assertEqual(set(current_result) - set(old), {'main_publication'})
        for key in old:
            if not key.startswith('main_only_') and key not in ('assessment_date', 'graded_status_reassessments'):
                self.assertEqual(current_result[key], old[key], key)
        routes = ('wilson_majorana', 'adjoint_overlap')
        self.assertEqual(current_result['main_only_route_scores'],
                         dict(old['main_only_route_scores'], **{r: old['route_scores'][r] for r in routes}))
        self.assertEqual(current_result['main_only_cross_route_coverage'], old['cross_route_coverage'])
        self.assertEqual(current_result['main_only_headline_score'], old['headline_score'])
        published = current_result['main_publication']
        self.assertEqual([len(published['completed_atoms'][r]) for r in routes], [44, 11])
        changed = set()
        self.assertEqual(len(old['graded_status_reassessments']), len(current_result['graded_status_reassessments']))
        for before, item in zip(old['graded_status_reassessments'], current_result['graded_status_reassessments']):
            if before != item:
                self.assertFalse(before['main_only'])
                self.assertEqual(dict(before, main_only=True), item)
                changed.add((item['route'], item['atom']))
        self.assertEqual(changed, {(routes[0], 'B08.3.3'), (routes[0], 'E08'),
                                   (routes[1], 'C16'), (routes[1], 'E08'), (routes[1], 'E16')})
        self.assertEqual(manager.validate(baseline), [])
        for r in routes:
            for m in data['milestones']:
                for a, weight in manager.atomic_entries(m):
                    self.assertTrue(on_main(a['routes'][r], data), (r, a['id']))
        for review in published['reviews']:
            altered = copy.deepcopy(data)
            sources(altered)[review]['blob_sha'] = '0' * 40
            self.assertTrue(manager.validate(altered))
        for mode in ('review', 'old', 'bytes', 'kind', 'omission', 'scope', 'revision'):
            with self.subTest(mode=mode):
                altered = copy.deepcopy(data)
                state = altered['milestones'][0]['routes']['wilson_majorana']
                ref = next(x for x in state['closure_evidence'] if 'previous_source' in x)
                entry = sources(altered)[ref['source']]
                if mode == 'review':
                    altered['main_publication']['reviews'].pop()
                elif mode == 'old':
                    ref['previous_source'] = ref['source']
                elif mode == 'bytes':
                    entry['blob_sha'] = '0' * 40
                elif mode == 'kind':
                    entry['kind'] = 'status_note'
                elif mode == 'omission':
                    state['closure_evidence'].remove(ref)
                elif mode == 'scope':
                    ref['scope'] += ' Extra.'
                else:
                    altered['main_publication']['commit'] = '1' * 40
                self.assertTrue(manager.validate(altered))

    def test_16_publication_cannot_change_coordination_grades(self):
        spec = importlib.util.spec_from_file_location('publication_coord', HERE.parents[1] / 'coordination/manage.py')
        coordinator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(coordinator)
        snapshot = manager.assess(current())
        coordinator.validate_graded_assessment(snapshot, set(ROUTES))
        for mode in ('count', 'duplicate', 'wrong_gate', 'review', 'points', 'canonical', 'main', 'overlap'):
            with self.subTest(mode=mode):
                altered = copy.deepcopy(snapshot)
                audit = altered['main_publication']
                rows = audit['completed_atoms']['wilson_majorana']
                if mode == 'count':
                    rows.pop()
                elif mode == 'duplicate':
                    rows.append(rows[0])
                elif mode == 'wrong_gate':
                    rows[-1] = 'D04'
                elif mode == 'review':
                    audit['reviews'][0] = audit['reviews'][1]
                elif mode == 'points':
                    audit['points'] = 1
                elif mode == 'canonical':
                    altered['route_scores']['wilson_majorana'] += 1
                elif mode == 'main':
                    altered['main_only_route_scores']['adjoint_overlap'] -= 1
                else:
                    item = altered['graded_status_reassessments'][0]
                    item.update(atom=rows[0], route='wilson_majorana')
                with self.assertRaises(coordinator.Invalid):
                    coordinator.validate_graded_assessment(altered, set(ROUTES))

    def test_14_later_default_partial_reassessment_is_limited_to_signed_scope(self):
        live, initial = current(), migration()
        live = self.before_main_publication(live)
        data = copy.deepcopy(live)
        source = '55730963e6a2ea757c40539c7bab107a992be62b'
        atom = next(a for m in data['milestones'] for a, _ in manager.atomic_entries(m) if a['id'] == 'B08.3.3')['routes']['wilson_majorana']
        review = source + ':docs/maintenance/reviews/score75_existing_evidence_20261212/wilson_b0833_second_review.md'
        self.assertEqual((atom['status'], atom['partial_status_review']), ('partial', review))
        self.assertEqual(manager.grade_of(atom), Fraction(1, 2))
        manifest = ('9942eea8a4cdf52620a997b54ae41ccb4e47ddd1:'
                    'n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/construction_manifest.json')
        self.assertIn(manifest, {entry['source'] for entry in atom['closure_evidence']})
        family = sources(live)[manifest]
        self.assertEqual((family['availability'], family['pull_request'], family['blob_sha']),
                         ('open_pull_request', 239, 'a220d46f9b2b9331fda57c727d194036b121e7f4'))
        self.assertFalse(on_main(atom, live))
        gap = 'No inspected evidence proves the negative signal on the prescribed interacting running family at every required cutoff.'
        atom.update(status='open', closure_note=gap, closure_evidence=[], hypothesis_checks=[],
                    remaining_condition=gap, next_action='Prove this full actual physical supplier on the common declared family or supply a complete alternative original B08.3 proof.')
        del atom['partial_status_review']
        self.assertEqual(data['main_evidence_commits'].pop(), source)
        self.assertEqual([x['commit'] for x in data['evidence'][-2:]], [source, source])
        del data['evidence'][-2:]
        data['assessed_main'] = '852495db1c48c258e2b2655b8fc6a4210b8e264e'
        data['assessed_main_tree'] = 'fea712aea018e34bea85a88935e6ceb23b320c87'
        scopes = data['route_assessment_scopes']
        scopes['wilson_majorana'] = scopes['wilson_majorana']['prior_scope_before_signed_numerator_tail']
        previous, updated = manager.assess(data), manager.assess(live)
        self.assertEqual(updated['route_credit_breakdown']['wilson_majorana']['completed_weight'],
                         previous['route_credit_breakdown']['wilson_majorana']['completed_weight'])
        self.assertEqual(updated['route_scores']['wilson_majorana'] - previous['route_scores']['wilson_majorana'],
                         Fraction(1, 50))
        self.assertEqual(updated['route_scores']['wilson_majorana'], Fraction(701, 10))
        self.assertEqual(updated['main_only_route_scores'], previous['main_only_route_scores'])
        self.assertEqual(updated['main_only_route_scores']['wilson_majorana'], Fraction(143, 5))
        self.assertEqual(updated['explicit_grade_count'], 0)
        tail = next(entry for entry in updated['graded_status_reassessments']
                    if (entry['route'], entry['atom']) == ('wilson_majorana', 'B08.3.3'))
        self.assertFalse(tail['main_only'])
        for route in ('native_original', 'native_corners', 'adjoint_overlap'):
            self.assertEqual(updated['route_scores'][route], previous['route_scores'][route])
        self.assertEqual(manager.git_blob((manager.exact_json(data) + '\n').encode()),
                         'fd0c8040deacdd6d2a3aec4ee09ef941919d9c8e')
        # Reconstruct #439 byte-for-byte before exercising every historical check below.
        overlap = read(HERE / 'history/graded_439/overlap_interface.json')
        self.assertEqual(set(overlap), {'B02', 'B03', 'B07', 'B10'})
        wilson = {'B09': 1, 'E09': 1, 'E11': 1, 'F06': 1, 'F08': 2, 'F09': 2}
        prior = copy.deepcopy(data)
        head = 'b5a81e62427dd0edde91f1bba29b0bd4bbbea476'
        self.assertEqual(prior['main_evidence_commits'][57:], [
            '96521ccab2fe4edeb7b144998da93f2a101f5bf7', '852495db1c48c258e2b2655b8fc6a4210b8e264e', head])
        self.assertEqual((data['assessed_main'], data['assessed_main_tree']),
                         ('852495db1c48c258e2b2655b8fc6a4210b8e264e', 'fea712aea018e34bea85a88935e6ceb23b320c87'))
        prior.update(assessed_main='cf0ddbd0f5fe9eaa2eb915d9a9666ff571ce6df5',
                     assessed_main_tree='7cdde751944d747219fb5b9f78bb1e6ff3a6658a')
        prior['review_scope'] = prior['review_scope'][:17743]
        self.assertEqual(len(data['evidence']), 1286)
        del prior['main_evidence_commits'][57:]
        del prior['evidence'][1236:]
        update = prior['assessment_updates'].pop()
        self.assertEqual(update['commit'], head)
        self.assertEqual(update['previous_assessment'], '9217804464d110892509c3cbac420bd09fb4d1ec')
        self.assertEqual(update['completed_route_atoms'], ['adjoint_overlap:' + g for g in sorted(overlap)])
        self.assertEqual(update['route_point_deltas_rational']['adjoint_overlap'],
                         {'numerator': 4, 'denominator': 1})
        refs = sources(data)
        base = {a['id']: a for a in initial['milestones']}
        for atom in prior['milestones']:
            gate = atom['id']
            if gate not in wilson and gate not in overlap:
                continue
            full = gate in overlap
            route = 'adjoint_overlap' if full else 'wilson_majorana'
            self.assertEqual(atom['weight'], 1 if full else wilson[gate])
            state = atom['routes'][route]
            previous_state = overlap[gate] if full else base[gate]['routes'][route]
            self.assertEqual((previous_state['status'], state['status']),
                             ('partial', 'complete') if full else ('open', 'partial'))
            self.assertFalse({'grade', 'grade_basis', 'grade_review'} & set(state))
            field = 'completion_status_review' if full else 'partial_status_review'
            self.assertEqual(refs[state[field]]['commit'], head)
            self.assertEqual(refs[state[field]]['kind'], 'scope_review')
            for key in ('closure_evidence', 'hypothesis_checks', 'excluded_claims'):
                self.assertEqual(state[key][:len(previous_state[key])], previous_state[key])
            self.assertTrue(on_main(state, data))
            self.assertTrue(any(refs[r['source']]['kind'] == 'proof_note' and
                                refs[r['source']]['commit'] == head for r in state['closure_evidence']))
            atom['routes'][route] = previous_state
        self.assertEqual(manager.git_blob((manager.exact_json(prior) + '\n').encode()),
                         'c4322dd643ac7dc00527e2b5ee1e2583ac46e916')
        self.assertEqual(manager.validate(prior), [])
        old, new = manager.assess(prior), manager.assess(data)
        self.assertEqual(new['explicit_grade_count'], 0)
        self.assertEqual(len(new['graded_status_reassessments']), 64 + 6 + 1)
        for group in ('route_scores', 'main_only_route_scores'):
            for route, delta in zip(ROUTES, (0, 0, 4, 2)):
                self.assertEqual(new[group][route], old[group][route] + delta)
        self.assertEqual(new['route_scores']['wilson_majorana'], Fraction(1752, 25))
        self.assertEqual(new['route_scores']['adjoint_overlap'], Fraction(352, 5))
        self.assertEqual(new['headline_score'], Fraction(352, 5))
        self.assertEqual(new['route_credit_breakdown']['adjoint_overlap'],
                         {'completed_weight': Fraction(204, 5), 'graded_incomplete_credit': Fraction(148, 5)})
        self.assertEqual(new['route_credit_breakdown']['wilson_majorana'],
                         {'completed_weight': Fraction(1012, 25), 'graded_incomplete_credit': Fraction(148, 5)})
        self.assertEqual((new['cross_route_coverage'], new['main_only_cross_route_coverage']),
                         (Fraction(352, 5), Fraction(629, 10)))
        for entry in new['graded_status_reassessments']:
            if entry['status'] == 'complete':
                self.assertIn(entry['atom'], overlap)
                self.assertEqual(entry['route'], 'adjoint_overlap')
                self.assertEqual(entry['grade'], 1)
                self.assertEqual(entry['previous_grade'], Fraction(1, 2) if entry['atom'] == 'B02' else 0)
        for gate in list(overlap) + list(wilson):
            bad = copy.deepcopy(data)
            full = gate in overlap
            state = next(a for a in bad['milestones'] if a['id'] == gate)['routes'][
                'adjoint_overlap' if full else 'wilson_majorana']
            del state['completion_status_review' if full else 'partial_status_review']
            self.assertTrue(manager.validate(bad), gate)
        bad = copy.deepcopy(data)
        bad['assessment_updates'][-1]['completed_route_atoms'].pop()
        self.assertTrue(manager.validate(bad))
        data = prior
        before = manager.assess(initial)
        result = manager.assess(data)
        changes = result.get('graded_status_reassessments', [])
        if not changes:
            self.assertEqual(data, initial)
            return
        earlier = {'B03', 'B07', 'D04', 'E10'}
        previous_six = earlier | {'D01', 'E07'}
        four_space = {'D03', 'D06', 'D10'}
        previous_eleven = previous_six | four_space | {'D07', 'D11'}
        ward_valence = {'B09', 'B10', 'D02', 'E15'}
        previous_fifteen = previous_eleven | ward_valence
        retained = {'C15', 'C17'}
        previous_seventeen = previous_fifteen | retained
        equation_center_records = {('wilson_majorana', 'D03'), ('wilson_majorana', 'D04'),
                                   ('wilson_majorana', 'D11'), ('adjoint_overlap', 'B08.5')}
        previous_twenty_one = {('adjoint_overlap', atom) for atom in previous_seventeen} | equation_center_records
        contacts_reconstruction_records = {('wilson_majorana', 'D08'), ('adjoint_overlap', 'E12')}
        previous_twenty_three = previous_twenty_one | contacts_reconstruction_records
        boundary_contacts_records = {('wilson_majorana', 'D09'), ('adjoint_overlap', 'E13')}
        previous_twenty_five = previous_twenty_three | boundary_contacts_records
        induction_stress_records = {('wilson_majorana', gate) for gate in
                                    {'C15', 'C17', 'C18', 'D12', 'E13', 'E14', 'E15'}}
        induction_stress_records.add(('adjoint_overlap', 'E14'))
        previous_thirty_three = previous_twenty_five | induction_stress_records
        overlap_quantum_defect_records = {('adjoint_overlap', 'E08')}
        previous_thirty_four = previous_thirty_three | overlap_quantum_defect_records
        joint60_records = {('wilson_majorana', 'E08'), ('adjoint_overlap', 'D05')}
        previous_thirty_six = previous_thirty_four | joint60_records
        equation_surplus_records = {('wilson_majorana', 'E07')}
        previous_thirty_seven = previous_thirty_six | equation_surplus_records
        joint_hierarchy_records = {('wilson_majorana', 'E16'), ('adjoint_overlap', 'E16')}
        previous_thirty_nine = previous_thirty_seven | joint_hierarchy_records
        terminal_calibration_records = {('wilson_majorana', 'C16'), ('adjoint_overlap', 'C16')}
        previous_forty_one = previous_thirty_nine | terminal_calibration_records
        joint65_weights = {
            ('wilson_majorana', 'D05'): 2,
            ('adjoint_overlap', 'D08'): 2,
            ('adjoint_overlap', 'D09'): 2,
            ('adjoint_overlap', 'D12'): 1,
            ('wilson_majorana', 'F01'): 1,
            ('wilson_majorana', 'F02'): 2,
            ('wilson_majorana', 'F03'): 1,
            ('wilson_majorana', 'F04'): 1,
            ('wilson_majorana', 'F05'): 2,
            ('wilson_majorana', 'F07'): 1,
            ('wilson_majorana', 'F10'): 2,
        }
        joint65_kinds = {
            ('wilson_majorana', 'D05'): ['proof_note', 'verification_script', 'scope_review'],
            ('adjoint_overlap', 'D08'): ['proof_note', 'scope_review'],
            ('adjoint_overlap', 'D09'): ['proof_note', 'scope_review'],
            ('adjoint_overlap', 'D12'): ['proof_note', 'verification_script', 'scope_review'],
            ('wilson_majorana', 'F01'): ['proof_note', 'verification_script', 'scope_review'],
            ('wilson_majorana', 'F02'): ['proof_note', 'scope_review', 'proof_note', 'verification_script', 'scope_review', 'proof_note', 'proof_note', 'scope_review'],
            ('wilson_majorana', 'F03'): ['proof_note', 'scope_review', 'proof_note', 'verification_script', 'scope_review', 'proof_note', 'proof_note', 'scope_review'],
            ('wilson_majorana', 'F04'): ['proof_note', 'verification_script', 'scope_review'],
            ('wilson_majorana', 'F05'): ['proof_note', 'scope_review', 'proof_note', 'verification_script', 'scope_review'],
            ('wilson_majorana', 'F07'): ['proof_note', 'verification_script', 'scope_review', 'proof_note', 'verification_script', 'scope_review'],
            ('wilson_majorana', 'F10'): ['proof_note', 'verification_script', 'scope_review', 'proof_note', 'verification_script', 'scope_review', 'proof_note', 'verification_script', 'scope_review'],
        }
        uv_weights = {('adjoint_overlap', gate): weight for gate, weight in {
            'E09': 1, 'E11': 1, 'F01': 1, 'F02': 2, 'F03': 1, 'F04': 1, 'F05': 2,
            'F06': 1, 'F07': 1, 'F08': 2, 'F09': 2, 'F10': 2,
        }.items()}
        expected = previous_forty_one | set(joint65_weights) | set(uv_weights)
        signed_blobs = dict.fromkeys(earlier, '61224c51789f3ab58ba9a34f380f5759db404b58')
        signed_blobs.update(dict.fromkeys({'D01', 'E07'}, '3ed30c886f804869332b8f37d924e77ac31d99ec'))
        signed_blobs.update(dict.fromkeys(four_space, 'd32c8bdab37f6d9bafd137376ac839241bff7287'))
        signed_blobs['D07'] = '39c6cee993010619808bd1dd177d0302f2de2fef'
        signed_blobs['D11'] = 'ca4dfb8fd051df39d41ffb23f1e27f60f8e5f6ee'
        signed_blobs['B09'] = '225dece79924f86cdb30e525c850286d1a3af6ec'
        signed_blobs['B10'] = signed_blobs['E15'] = '7e3d33d44df00bfbb8236a3ef6a2ed01204fe76c'
        signed_blobs['D02'] = 'a57bc865e3ab6c08adb2485ffce1ad2e32e11975'
        signed_blobs['C15'] = '5706e1b885886d2cec0e993da72ebdb58ad7ede2'
        signed_blobs['C17'] = 'dacb3a470ca127d2ac6ea840f788670d97c55ac9'
        signed_blobs = {('adjoint_overlap', atom): blob for atom, blob in signed_blobs.items()}
        signed_blobs.update({
            ('wilson_majorana', 'D03'): '9bf27b39734f69dcc2abcb99135a6a9fdad6ec28',
            ('wilson_majorana', 'D04'): '9bf27b39734f69dcc2abcb99135a6a9fdad6ec28',
            ('wilson_majorana', 'D11'): '80b1bd793529272747bda21640decc883463ffa4',
            ('adjoint_overlap', 'B08.5'): 'c04384686fe9e014c18b633e503ae85026dba856',
            ('wilson_majorana', 'D08'): '8214b431bcd81cb46083fccc3eff238521aead95',
            ('adjoint_overlap', 'E12'): '3ad4782dcfde13275961816bdf0b8b97098adc4f',
            ('wilson_majorana', 'D09'): '36783c43faa5aa3299590003dfc61d3633b230d2',
            ('adjoint_overlap', 'E13'): 'd2643352804b27bf531560495552fd7fbfef175e',
        })
        signed_blobs.update({
            ('adjoint_overlap', 'E14'): '4fc70838573457561870669c6da7ef6e53a575b6',
            ('wilson_majorana', 'C15'): '171b1a48cb3d4e82fe48c56e48ed4478bcc4f795',
            ('wilson_majorana', 'C17'): '1debe7a9a9be7b15e9ca7d644953a97f602ebcf6',
            ('wilson_majorana', 'C18'): '9311135cdf78b4abf79a1744c67816c361e17ff3',
            ('wilson_majorana', 'D12'): 'a2b4e9638d733ca884d822774d1ff2a2809fa823',
            ('wilson_majorana', 'E13'): '684570234ea64bd52baea43f5bf4ee04614e8151',
            ('wilson_majorana', 'E14'): '4fc70838573457561870669c6da7ef6e53a575b6',
            ('wilson_majorana', 'E15'): 'f639783cb002ea08ed4fbf94c3ea8e81944eaab1',
        })
        signed_blobs[('adjoint_overlap', 'E08')] = '78f56db47a28496dcfa5e1b92458af036b2cc827'
        signed_blobs.update({
            ('wilson_majorana', 'E08'): 'ca0be93358bc82651bf32d1b896fa1e400603df9',
            ('adjoint_overlap', 'D05'): '86c92fc31f263346da278396d652872c1366c096',
        })
        signed_blobs[('wilson_majorana', 'E07')] = '2f5bd372004a62bf60125d9d10dbe719f5fe3a6d'
        signed_blobs.update(dict.fromkeys(joint_hierarchy_records,
                                         'a8355f50220e6ceed5e6c4847050f322673c0cbe'))
        signed_blobs.update(dict.fromkeys(terminal_calibration_records,
                                         '8d1fc47e888bab24406b140dae1098cc28f79f4f'))
        signed_blobs.update({
            ('wilson_majorana', 'D05'): 'ff220c6d670c1bed5e93aa2e02f936a89aecd5a3',
            ('adjoint_overlap', 'D08'): '56478a2a8e43eb05407997b289de14c3e441d83f',
            ('adjoint_overlap', 'D09'): '56478a2a8e43eb05407997b289de14c3e441d83f',
            ('adjoint_overlap', 'D12'): '441cbae0a7bac78f9b4842980229d0dc03d6f035',
            ('wilson_majorana', 'F01'): '2d91a88a9146c668537357ec46f07e3596adaeb5',
            ('wilson_majorana', 'F02'): 'cc17273b427fccfcf5144cda2476c999451cbc27',
            ('wilson_majorana', 'F03'): 'cc17273b427fccfcf5144cda2476c999451cbc27',
            ('wilson_majorana', 'F04'): '2d91a88a9146c668537357ec46f07e3596adaeb5',
            ('wilson_majorana', 'F05'): '771df697fd479f40f7e2b4f10cf01b705e5157d7',
            ('wilson_majorana', 'F07'): 'b9a20d7c3bad45430cec3e4a3af1936ab47306f3',
            ('wilson_majorana', 'F10'): 'b5d69bed7186b15ca02892bd40a38e47032cc010',
        })
        for key in uv_weights:
            if key[1] in {'E09', 'E11'}:
                signed_blobs[key] = '0187e535c97470b45c67f1078b3ef546c03504bd'
            elif key[1] in {'F06', 'F08', 'F09'}:
                signed_blobs[key] = '64e13e04993082be43e16ad968d4a1ae68e87246'
            else:
                signed_blobs[key] = '6f125adae2d8a5dfcf59acce7e509b56f5c217c8'
        self.assertEqual(set(signed_blobs), expected)
        refs = sources(data)
        previous, actual = {}, {}
        for ledger, records in ((initial, previous), (data, actual)):
            for milestone in ledger['milestones']:
                for atom, weight in manager.atomic_entries(milestone):
                    for route in ROUTES:
                        records[route, atom['id']] = (weight, atom['routes'][route])
        self.assertEqual({key for key in actual if actual[key] != previous[key]}, expected)
        self.assertEqual({key: record[0] for key, record in actual.items()},
                         {key: record[0] for key, record in previous.items()})
        self.assertEqual((len(previous_twenty_one), len(previous_twenty_three),
                          len(previous_twenty_five), len(previous_thirty_three),
                          len(previous_thirty_four), len(previous_thirty_seven),
                          len(previous_thirty_nine), len(previous_forty_one), len(expected)),
                         (21, 23, 25, 33, 34, 37, 39, 41, 64))
        self.assertEqual(len(changes), len(expected))
        self.assertEqual({(entry['route'], entry['atom']) for entry in changes}, expected)
        # Preserve all pre-PR412 state payloads and evidence, not only their grades.
        twenty_one_records = {route + ':' + atom: actual[route, atom][1]
                              for route, atom in sorted(previous_twenty_one)}
        self.assertEqual(manager.git_blob((manager.exact_json(twenty_one_records) + '\n').encode()),
                         '51496d6803214d16fdaf0ea8cf2f370b7ec5e166')
        # Freeze the entire preceding 23-state / 983-evidence publication.
        twenty_three_records = {route + ':' + atom: actual[route, atom][1]
                                for route, atom in sorted(previous_twenty_three)}
        self.assertEqual(manager.git_blob((manager.exact_json(twenty_three_records) + '\n').encode()),
                         'ce5264557b19cc2ad4e86334f2e9b16f742d66c5')
        # Preserve the complete previous 25-state / 995-evidence checkpoint.
        twenty_five_records = {route + ':' + atom: actual[route, atom][1]
                               for route, atom in sorted(previous_twenty_five)}
        self.assertEqual(manager.git_blob((manager.exact_json(twenty_five_records) + '\n').encode()),
                         '92ccdf8150f308b0445059bc1d712c2190cb5a30')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:995]) + '\n').encode()),
                         'da760b4c479dad4ddc3789ed1c4661d7c8469e07')
        # Preserve the complete PR417 checkpoint, not just its score.
        thirty_three_records = {route + ':' + atom: actual[route, atom][1]
                                for route, atom in sorted(previous_thirty_three)}
        self.assertEqual(manager.git_blob((manager.exact_json(thirty_three_records) + '\n').encode()),
                         'fc1d0f8b8c641870b6d199b2d15b93f508d4fb90')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:1040]) + '\n').encode()),
                         'fd37cd7353cd904498e0f63b25df50414d42d85a')
        # Preserve every payload and evidence entry from the preceding 34-state checkpoint.
        thirty_four_records = {route + ':' + atom: actual[route, atom][1]
                               for route, atom in sorted(previous_thirty_four)}
        self.assertEqual(manager.git_blob((manager.exact_json(thirty_four_records) + '\n').encode()),
                         'c2c346dc2154a3f2e6f2308b09018bc54536043a')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:1047]) + '\n').encode()),
                         '399836d1336ad2719c29a69e2d1adcb2c3c992cf')
        thirty_six_records = {route + ':' + atom: actual[route, atom][1]
                               for route, atom in sorted(previous_thirty_six)}
        self.assertEqual(manager.git_blob((manager.exact_json(thirty_six_records) + '\n').encode()),
                         '5b7186ad86a262b678878c3119026c2fee0e2317')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:1061]) + '\n').encode()),
                         '8a9249d0f6235d1008f5ae59d1ab416cd0a5141d')
        # Preserve every route payload and source object from the preceding
        # 37-state / 1068-evidence assessment before adding the two E16 records.
        thirty_seven_records = {route + ':' + atom: actual[route, atom][1]
                                for route, atom in sorted(previous_thirty_seven)}
        self.assertEqual(manager.git_blob((manager.exact_json(thirty_seven_records) + '\n').encode()),
                         'abd435888c14a7ec94c54775b578c92c270581ea')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:1068]) + '\n').encode()),
                         '8d50f6bdf81e1b16a97b526d0665544f6e988436')
        # Preserve every preceding 39-state payload and all 1102 source objects.
        thirty_nine_records = {route + ':' + atom: actual[route, atom][1]
                               for route, atom in sorted(previous_thirty_nine)}
        self.assertEqual(manager.git_blob((manager.exact_json(thirty_nine_records) + '\n').encode()),
                         '8f44db3a74235d31377a1bf53f7a0f0968dbe51b')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:1102]) + '\n').encode()),
                         '90724b9c58a162e487aeb235206f4df99520a065')
        # Bind every preexisting payload and source plus the reviewed additions.
        forty_one_records = {route + ':' + atom: actual[route, atom][1]
                             for route, atom in sorted(previous_forty_one)}
        joint65_records = {route + ':' + atom: actual[route, atom][1]
                           for route, atom in sorted(joint65_weights)}
        self.assertEqual(manager.git_blob((manager.exact_json(forty_one_records) + '\n').encode()),
                         '2dfe614ee22e5ff0d933d9270f0350a37e004f3f')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:1162]) + '\n').encode()),
                         '7d5e338cfdb867c89fc3675d44cbd3a50d4e23a0')
        self.assertEqual(len(data['evidence']), 1236)
        self.assertEqual(manager.git_blob((manager.exact_json(joint65_records) + '\n').encode()),
                         '84ad99ee0f6d2a93a4ecd32e88056f509aeb2d92')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][1162:1203]) + '\n').encode()),
                         'c4d7cf690b6df5f9e08f881e851710a5579a0b2a')
        self.assertEqual({k: previous[k][0] for k in joint65_weights}, joint65_weights)
        self.assertEqual(data['main_evidence_commits'][52:55],
                         ['273f9dd0e56da557f47bb04152d118b982e38027', '52fb2def1d17510e9f0b1fc0d65383e05e67b423', 'e0db2ff6877dbcad0645d7fe72ad54e410580f7c'])
        # Bind every new record to its actual review and pin the complete new suffix.
        uv_records = {gate: actual[route, gate][1] for route, gate in sorted(uv_weights)}
        self.assertEqual({k: previous[k][0] for k in uv_weights}, uv_weights)
        self.assertEqual(sum(uv_weights.values()), 17)
        self.assertEqual(manager.git_blob((manager.exact_json(uv_records) + '\n').encode()),
                         '47fafe7889e6d9d098aeeb7b3c13bb77d254e948')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][1203:]) + '\n').encode()),
                         'b9beb9061b5074d5f2b9c3f8b6e63c02dd20f3e6')
        self.assertEqual(manager.git_blob(data['review_scope'][17064:].encode()), 'ecbdf4b3c4c3dd76fe7db91078e176186d87ba51')
        self.assertEqual(data['main_evidence_commits'][55:], [
            'cf0ddbd0f5fe9eaa2eb915d9a9666ff571ce6df5', '3e07755a6fc6960f7637fc49509691963920c5d2'])
        # Rebuild #437 byte for byte, then run the existing #430 restoration.
        prior_publication = copy.deepcopy(data)
        prior_publication.update(assessed_main='273f9dd0e56da557f47bb04152d118b982e38027',
                                 assessed_main_tree='b46d1a66b962a6b2398f13f8c397277af6214b79')
        del prior_publication['evidence'][1203:]
        del prior_publication['main_evidence_commits'][55:]
        prior_publication['review_scope'] = data['review_scope'][:17064]
        for route, gate in uv_weights:
            old = next(m for m in prior_publication['milestones'] if m['id'] == gate)
            old['routes'][route] = previous[route, gate][1]
        self.assertEqual(manager.git_blob((manager.exact_json(prior_publication) + '\n').encode()),
                         '35a012448bcc4e86c0613660a29635a9e971ec76')
        prior_publication['assessment_date'] = '2026-12-11'
        prior_publication['assessed_main'] = 'ebf7797977670bd6c550ebc90cb76f057abc928a'
        prior_publication['assessed_main_tree'] = '75533a336c1a8a09f069b2f7c3382b6fa1d0601b'
        del prior_publication['evidence'][1162:]
        del prior_publication['main_evidence_commits'][52:]
        self.assertEqual(manager.git_blob(data['review_scope'][16196:17064].encode()),
                         '5979973b15b6fc3a9682e0cbcad3bf4297bd0db4')
        prior_publication['review_scope'] = data['review_scope'][:16196]
        for route, gate in joint65_weights:
            old = next(m for m in prior_publication['milestones'] if m['id'] == gate)
            old['routes'][route] = previous[route, gate][1]
        self.assertEqual(manager.git_blob((manager.exact_json(prior_publication) + '\n').encode()),
                         '009c35c1212384ac59a174871a67d6d1afe20243')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][1102:1162]) + '\n').encode()),
                         '579548121048f273eded3a9d9b7166142a5c8f1c')
        calibration_records = {route + ':' + atom: actual[route, atom][1]
                               for route, atom in sorted(terminal_calibration_records)}
        self.assertEqual(manager.git_blob((manager.exact_json(calibration_records) + '\n').encode()),
                         '1c21d42e36eac7f321eeacee21af20713a5f4068')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][1068:1102]) + '\n').encode()),
                         '1bfc5bc985261813ed61b92a81e976e9dd891176')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][1047:1061]) + '\n').encode()),
                         '1bb0083fb2dd823f84bb00cc29ded637c43f81a4')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:983]) + '\n').encode()),
                         '0607e78d8f3aa6d7eb277fdfbdf4fa5570ce8253')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][:971]) + '\n').encode()),
                         '9ba61b0160e89fe6c65d13e34669bb0fd981d8f8')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][971:983]) + '\n').encode()),
                         '04469f2fc73603fa0e0cb606b3750d3823b82b16')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][983:995]) + '\n').encode()),
                         '2f707a944c39c4f926abcfa9b86294dd63c95ae8')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][995:1040]) + '\n').encode()),
                         '3cfc46b6869862982c563e84a7981efbc9bc9bf1')
        self.assertEqual(manager.git_blob((manager.exact_json(data['evidence'][1040:1047]) + '\n').encode()),
                         '94f25b73da693df5269754c9a071b5fb6d1e3cd8')
        self.assertEqual((data['assessed_main'], data['assessed_main_tree']),
                         ('cf0ddbd0f5fe9eaa2eb915d9a9666ff571ce6df5', '7cdde751944d747219fb5b9f78bb1e6ff3a6658a'))
        earlier_records = {m['id']: m['routes']['adjoint_overlap'] for m in data['milestones'] if m['id'] in earlier}
        self.assertEqual(manager.git_blob((manager.exact_json(earlier_records) + '\n').encode()),
                         '0a821cec66e9d3adcef8e11136f79d48efe632e1')
        six_records = {m['id']: m['routes']['adjoint_overlap'] for m in data['milestones'] if m['id'] in previous_six}
        self.assertEqual(manager.git_blob((manager.exact_json(six_records) + '\n').encode()),
                         '13a4dc68986a9ff88cc30b01457747d9c7f2ecbf')
        self.assertEqual({gate: previous['adjoint_overlap', gate][0] for gate in four_space | {'D07', 'D11'}},
                         {'D03': 2, 'D06': 1, 'D07': 1, 'D10': 2, 'D11': 2})
        eleven_records = {m['id']: m['routes']['adjoint_overlap']
                          for m in data['milestones'] if m['id'] in previous_eleven}
        self.assertEqual(manager.git_blob((manager.exact_json(eleven_records) + '\n').encode()),
                         '143d2f1918e8f406bbb9abd53a56afe3d8067816')
        self.assertEqual({gate: previous['adjoint_overlap', gate][0] for gate in ward_valence},
                         {'B09': 1, 'B10': 1, 'D02': 2, 'E15': 1})
        fifteen_records = {m['id']: m['routes']['adjoint_overlap']
                           for m in data['milestones'] if m['id'] in previous_fifteen}
        self.assertEqual(manager.git_blob((manager.exact_json(fifteen_records) + '\n').encode()),
                         'fe9e84d20bfcf297e2f8119f5cdbca40cf92bab1')
        self.assertEqual({gate: previous['adjoint_overlap', gate][0] for gate in retained},
                         {'C15': 2, 'C17': 2})
        self.assertEqual({key: previous[key][0] for key in equation_center_records},
                         {('wilson_majorana', 'D03'): 2, ('wilson_majorana', 'D04'): 1,
                          ('wilson_majorana', 'D11'): 2, ('adjoint_overlap', 'B08.5'): Fraction(1, 5)})
        self.assertEqual({key: previous[key][0] for key in contacts_reconstruction_records},
                         {('wilson_majorana', 'D08'): 2, ('adjoint_overlap', 'E12'): 2})
        self.assertEqual({key: previous[key][0] for key in boundary_contacts_records},
                         {('wilson_majorana', 'D09'): 2, ('adjoint_overlap', 'E13'): 2})
        self.assertEqual({key: previous[key][0] for key in induction_stress_records},
                         {('wilson_majorana', 'C15'): 2, ('wilson_majorana', 'C17'): 2,
                          ('wilson_majorana', 'C18'): 1, ('wilson_majorana', 'D12'): 1,
                          ('wilson_majorana', 'E13'): 2, ('wilson_majorana', 'E14'): 1,
                          ('wilson_majorana', 'E15'): 1, ('adjoint_overlap', 'E14'): 1})
        self.assertEqual({key: previous[key][0] for key in overlap_quantum_defect_records},
                         {('adjoint_overlap', 'E08'): 2})
        self.assertEqual({key: previous[key][0] for key in joint60_records},
                         {('wilson_majorana', 'E08'): 2, ('adjoint_overlap', 'D05'): 2})
        self.assertEqual({key: previous[key][0] for key in equation_surplus_records},
                         {('wilson_majorana', 'E07'): 2})
        self.assertEqual({key: previous[key][0] for key in joint_hierarchy_records},
                         {('wilson_majorana', 'E16'): 1, ('adjoint_overlap', 'E16'): 1})
        self.assertEqual({key: previous[key][0] for key in terminal_calibration_records},
                         {('wilson_majorana', 'C16'): 2, ('adjoint_overlap', 'C16'): 2})
        for entry in changes:
            route, gate = entry['route'], entry['atom']
            expected_weight = previous[route, gate][0]
            review_blob = signed_blobs[route, gate]
            self.assertEqual((entry['route'], entry['weight'], entry['previous_status'], entry['status'],
                              entry['previous_grade'], entry['grade']),
                             (route, expected_weight, 'open', 'partial', 0, Fraction(1, 2)))
            self.assertEqual(refs[entry['scope_review']]['blob_sha'], review_blob)
            if (route, gate) in uv_weights:
                state = actual[route, gate][1]
                self.assertTrue(entry['main_only'])
                self.assertFalse({'grade', 'grade_basis', 'grade_review'} & set(state))
                self.assertEqual(state['partial_status_review'], entry['scope_review'])
                self.assertEqual(refs[entry['scope_review']]['commit'], '3e07755a6fc6960f7637fc49509691963920c5d2')
                self.assertEqual(refs[entry['scope_review']]['pull_request'], 438)
                self.assertEqual(refs[entry['scope_review']]['kind'], 'scope_review')
                self.assertTrue(on_main(state, data))
                self.assertTrue(any(refs[r['source']]['kind'] == 'proof_note' and
                                    refs[r['source']]['pull_request'] == 438 for r in state['closure_evidence']))
            if (route, gate) in joint65_weights:
                self.assertTrue(entry['main_only'])
                self.assertEqual(refs[entry['scope_review']]['commit'], '52fb2def1d17510e9f0b1fc0d65383e05e67b423')
                self.assertEqual(refs[entry['scope_review']]['pull_request'], 436)
                state = actual[route, gate][1]
                self.assertFalse({'grade', 'grade_basis', 'grade_review'} & set(state))
                self.assertTrue(on_main(state, data))
                self.assertEqual(state['partial_status_review'], entry['scope_review'])
                added = [refs[item['source']] for item in state['closure_evidence']
                         if refs[item['source']]['commit'] == '52fb2def1d17510e9f0b1fc0d65383e05e67b423']
                self.assertEqual([ref['kind'] for ref in added], joint65_kinds[route, gate])
            if (route, gate) in terminal_calibration_records:
                self.assertEqual(refs[entry['scope_review']]['commit'], '8ecdee4a745432d4ffd613b54054cffe6682b720')
                self.assertEqual(refs[entry['scope_review']]['availability'], 'assessed_main')
                state = actual[route, gate][1]
                self.assertNotIn('grade', state)
                self.assertNotIn('grade_basis', state)
                self.assertNotIn('grade_review', state)
                state_sources = {item['source'] for item in state['closure_evidence']}
                self.assertIn(entry['scope_review'], state_sources)
                self.assertEqual(entry['main_only'], route == 'wilson_majorana')
                prefix = ('n1/research/joint60_20261211/wilson/' if route == 'wilson_majorana'
                          else 'n1/research/overlap_adjoint_20261205/terminal_calibration_20261211/')
                manifest_source = '8ecdee4a745432d4ffd613b54054cffe6682b720:' + prefix + 'sources.json'
                self.assertIn(manifest_source, state_sources)
                manifest_bytes = (HERE.parents[1] / prefix / 'sources.json').read_bytes()
                self.assertEqual(manager.git_blob(manifest_bytes), refs[manifest_source]['blob_sha'])
                manifest = json.loads(manifest_bytes)
                self.assertEqual(len(manifest['sources']), 21 if route == 'wilson_majorana' else 6)
                for item in manifest['sources']:
                    identifier = item['commit'] + ':' + item['path']
                    self.assertIn(identifier, state_sources)
                    self.assertEqual(refs[identifier]['blob_sha'], item['git_blob'])
                open_sources = [refs[source] for source in state_sources
                                if refs[source]['availability'] == 'open_pull_request']
                if route == 'wilson_majorana':
                    self.assertEqual(open_sources, [])
                else:
                    self.assertEqual(len(open_sources), 2)
                    self.assertEqual({item['pull_request'] for item in open_sources}, {268})
                    self.assertEqual({item['commit'] for item in open_sources},
                                     {'1d383577891aae0fb515c86c5817da9657528b94'})
                    self.assertEqual({item['path'] for item in open_sources}, {
                        'n1/research/openai_november_reproduction_20261201/overlap/'
                        'REAL_COARSE_JETS_OF_COMPACT_COEFFICIENT_GAS.md',
                        'n1/research/openai_november_reproduction_20261201/overlap/'
                        'C04_FULL_SOURCE_SCHUR_AND_ROOTED_NORM.md',
                    })
            if (route, gate) in induction_stress_records:
                self.assertTrue(entry['main_only'])
                self.assertEqual(refs[entry['scope_review']]['commit'],
                                 '20c81a7a584bd7bbb7f075150311114b44cb6b7f')
            if (route, gate) in overlap_quantum_defect_records:
                self.assertFalse(entry['main_only'])
                self.assertEqual(refs[entry['scope_review']]['commit'],
                                 'c055ba327f8e361718258da2a2eb31556144ff98')
                dependencies = [refs[item['source']] for item in actual[route, gate][1]['closure_evidence']
                                if refs[item['source']]['availability'] == 'open_pull_request']
                self.assertEqual(len(dependencies), 4)
                self.assertEqual({item['pull_request'] for item in dependencies}, {268})
                self.assertEqual({item['commit'] for item in dependencies},
                                 {'1d383577891aae0fb515c86c5817da9657528b94'})
            if (route, gate) in joint60_records:
                self.assertEqual(refs[entry['scope_review']]['commit'],
                                 '5b45584dced465f89efc72c79c40ca7d910d86f2')
                self.assertEqual(refs[entry['scope_review']]['availability'], 'assessed_main')
            if (route, gate) in joint_hierarchy_records:
                self.assertEqual(refs[entry['scope_review']]['commit'],
                                 'da528642b862ce2608d36c123a77755203a65404')
                self.assertEqual(refs[entry['scope_review']]['availability'], 'assessed_main')
                state = actual[route, gate][1]
                self.assertNotIn('grade', state)
                self.assertNotIn('grade_basis', state)
                self.assertNotIn('grade_review', state)
                state_sources = {item['source'] for item in state['closure_evidence']}
                self.assertIn(entry['scope_review'], state_sources)
                self.assertEqual(entry['main_only'], route == 'wilson_majorana')
                if route == 'wilson_majorana':
                    self.assertEqual(len(state['closure_evidence']), 17)
                    self.assertTrue(all(refs[source]['availability'] == 'assessed_main'
                                        for source in state_sources))
                    expected_inputs = {
                        'n1/research/stage30_20261124/wilson/ward/current_and_ward.md':
                            '05529a8a27a14f7d99d927dc5f1daac5a51e85f5',
                        'n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md':
                            'c0622959cf28b586e86b71bf18abdea4ca146998',
                        'n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md':
                            '48ebb8f7a62e39833bffa066a3c3ae8a52c4f951',
                        'n1/research/stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md':
                            '08960e226b35d863f765518642d6941dde22fb3e',
                        'n1/research/stage40_connected_20261124/extraction/stabilizing_compensator_input.md':
                            '7bfcc41dafaef87ff8444ee7ad0217f064cb03de',
                        'n1/research/stage40_connected_20261124/extraction/all_depth_guarded_majorana_sources.md':
                            '6fc4b75abe882cb535afa5c18d02b2cbfb5c740a',
                        'n1/research/stage40_connected_20261124/extraction/global_stabilized_majorana_reference.md':
                            '0e7fc3774222a5a8788a9968fc5ae6239abe91a5',
                        'n1/research/joint60_20261209/wilson/full_defect_compact_block.md':
                            '1444825970278d6fcaf873fadd5eec94973cf27c',
                        'n1/research/november_majorana_transfer_20261201/wilson_double_current_contacts_dec09.md':
                            '24801e0e91eaf9ad534e7974e87960826b0ad316',
                        'n1/research/stage45_october_curved_composites_20261128/conditional_composite_sources.md':
                            '5eabe7c683623fd08993813101db19bdd6d21064',
                    }
                    for path, blob in expected_inputs.items():
                        source = 'bd345f8212dc5bd2f684d497edde3888f98a10cb:' + path
                        self.assertIn(source, state_sources)
                        self.assertEqual(refs[source]['blob_sha'], blob)
                        self.assertEqual(refs[source]['availability'], 'assessed_main')
                else:
                    self.assertEqual(len(state['closure_evidence']), 21)
                    dependencies = [refs[source] for source in state_sources
                                    if refs[source]['availability'] == 'open_pull_request']
                    self.assertEqual(len(dependencies), 4)
                    self.assertEqual({item['pull_request'] for item in dependencies}, {268})
                    self.assertEqual({item['commit'] for item in dependencies},
                                     {'1d383577891aae0fb515c86c5817da9657528b94'})
                    self.assertEqual({item['path'] for item in dependencies}, {
                        'n1/research/openai_november_reproduction_20261201/overlap/'
                        'C04_FULL_SOURCE_SCHUR_AND_ROOTED_NORM.md',
                        'n1/research/openai_november_reproduction_20261201/overlap/'
                        'GUARDED_CHUNK_NETWORK_EXPANSION.md',
                        'n1/research/openai_november_reproduction_20261201/overlap/'
                        'EXACT_FIRST_COMPACT_REAL_COEFFICIENT_GAS.md',
                        'n1/research/openai_november_reproduction_20261201/overlap/'
                        'REAL_COARSE_JETS_OF_COMPACT_COEFFICIENT_GAS.md',
                    })
                    for name, blob in {
                        'finite_contact_forest_extension.md':
                            '5cdbf18e863cb4166c5ea28a6cfafef179519002',
                        'overlap/joint_quadratic_stress_sources.md':
                            '98d1f744e1636c04eefd6c655294f5171a3992d4',
                    }.items():
                        source = ('da528642b862ce2608d36c123a77755203a65404:'
                                  'n1/research/joint60_20261210/' + name)
                        self.assertIn(source, state_sources)
                        self.assertEqual(refs[source]['blob_sha'], blob)
            if (route, gate) == ('wilson_majorana', 'E07'):
                self.assertTrue(entry['main_only'])
                self.assertEqual(refs[entry['scope_review']]['commit'],
                                 '60d01d709541d23bd791f2e1c1f8776b1f5ba5e6')
                state = actual[route, gate][1]
                self.assertNotIn('grade', state)
                self.assertEqual(len(state['closure_evidence']), 9)
                self.assertTrue(all(refs[item['source']]['availability'] == 'assessed_main'
                                    for item in state['closure_evidence']))
                expected_inputs = {
                    'ce301a0aa5a4d3428e4f948e7f7bd04e8845f23d:n1/research/stage30_20261124/wilson/ward/current_and_ward.md': '05529a8a27a14f7d99d927dc5f1daac5a51e85f5',
                    '0ae1ee7f77a6c5c5fa0fa2c26223755685f58e26:n1/research/november_majorana_transfer_20261201/wilson_equation_distributions_dec07.md': '3e30c28545f76b2563ca8681e35fe39fafca7275',
                    '5b45584dced465f89efc72c79c40ca7d910d86f2:n1/research/joint60_20261209/wilson/full_defect_compact_block.md': '1444825970278d6fcaf873fadd5eec94973cf27c',
                }
                for source, expected_blob in expected_inputs.items():
                    self.assertIn(source, {item['source'] for item in state['closure_evidence']})
                    self.assertEqual(refs[source]['blob_sha'], expected_blob)
                self.assertEqual(refs['8dacbdc8b7edef99362347318f66de3fa810fbcd:n1/research/stage30_20261124/wilson/ward/current_and_ward.md']['availability'], 'open_pull_request')
            if (route, gate) == ('wilson_majorana', 'E08'):
                self.assertFalse(entry['main_only'])
                dependencies = [refs[item['source']] for item in actual[route, gate][1]['closure_evidence']
                                if refs[item['source']]['availability'] == 'open_pull_request']
                self.assertEqual(len(dependencies), 8)
                self.assertEqual({item['id'] for item in dependencies}, {
                    '8dacbdc8b7edef99362347318f66de3fa810fbcd:'
                    'n1/research/stage30_20261124/wilson/ward/current_and_ward.md',
                    '8dacbdc8b7edef99362347318f66de3fa810fbcd:'
                    'n1/research/stage30_20261124/wilson/ward/source_link_derivative.md',
                    '724a2c5c7779f23ca1ae4438220ff155008e53eb:'
                    'n1/research/stage35_followup_20261124/gauge/curved_operator_extension.md',
                    '060bbb817a775fdffec43e2393f6dc53f626bba1:'
                    'n1/research/stage40_connected_20261124/compact/uniform_interacting_compact_component.md',
                    '060bbb817a775fdffec43e2393f6dc53f626bba1:'
                    'n1/research/stage40_connected_20261124/extraction/stabilizing_compensator_input.md',
                    '060bbb817a775fdffec43e2393f6dc53f626bba1:'
                    'n1/research/stage40_connected_20261124/quartic/majorana_forest_before_compact_integration.md',
                    '060bbb817a775fdffec43e2393f6dc53f626bba1:'
                    'n1/research/stage40_connected_20261124/extraction/all_depth_guarded_majorana_sources.md',
                    '060bbb817a775fdffec43e2393f6dc53f626bba1:'
                    'n1/research/stage40_connected_20261124/extraction/global_stabilized_majorana_reference.md',
                })
            if (route, gate) == ('adjoint_overlap', 'D05'):
                self.assertTrue(entry['main_only'])
                self.assertTrue(all(refs[item['source']]['availability'] == 'assessed_main'
                                    for item in actual[route, gate][1]['closure_evidence']))
                for path, blob in {
                    'reflected_chiral_powers.md': 'd2bf399dc4abe6e977c17d17dd8ed9c8ea378ed1',
                    'thermal_charge_one.md': '0fe92b78b7991192b601a93c7a769c1a06405871',
                    'smooth_thermal_singular_values.md': '154a1450f519a8c53060da8484afc4ce9901749d',
                }.items():
                    source = ('1617836c3360bdd26a4ec40f516f9c2bcb6b3332:'
                              'n1/research/overlap_adjoint_20261205/' + path)
                    self.assertIn(source, {item['source'] for item in actual[route, gate][1]['closure_evidence']})
                    self.assertEqual(refs[source]['blob_sha'], blob)
                    self.assertEqual(refs[source]['availability'], 'assessed_main')
        self.assertEqual(result['route_scores'], before['route_scores'] |
                         {'wilson_majorana': Fraction(1502, 25) + Fraction(6, 1), 'adjoint_overlap': Fraction(599, 10) + Fraction(17, 2)})
        self.assertEqual(result['main_only_route_scores'], before['main_only_route_scores'] |
                         {'wilson_majorana': Fraction(93, 5) + Fraction(6, 1), 'adjoint_overlap': Fraction(434, 10) + Fraction(17, 2)})
        self.assertEqual(result['route_credit_breakdown']['adjoint_overlap']['completed_weight'], Fraction(184, 5))
        self.assertEqual(result['route_credit_breakdown']['wilson_majorana']['completed_weight'],
                         before['route_credit_breakdown']['wilson_majorana']['completed_weight'])
        self.assertEqual(result['route_credit_breakdown']['wilson_majorana']['completed_weight'], Fraction(1012, 25))
        self.assertEqual(result['route_credit_breakdown']['wilson_majorana']['graded_incomplete_credit'],
                         Fraction(98, 5) + Fraction(6, 1))
        self.assertEqual(result['route_credit_breakdown']['adjoint_overlap']['graded_incomplete_credit'],
                         Fraction(231, 10) + Fraction(17, 2))
        self.assertEqual(result['headline_score'], Fraction(342, 5))
        self.assertEqual((result['cross_route_coverage'], result['main_only_cross_route_coverage']),
                         (Fraction(352, 5), Fraction(609, 10)))
        self.assertEqual(result['scoring_revision'], before['scoring_revision'])
        self.assertEqual(data['assessment_updates'], initial['assessment_updates'])
        for route, gate in sorted(expected):
            with self.subTest(route=route, atom=gate):
                bad = copy.deepcopy(data)
                state = next(atom for milestone in bad['milestones']
                             for atom, _ in manager.atomic_entries(milestone)
                             if atom['id'] == gate)['routes'][route]
                state.pop('partial_status_review')
                errors = manager.validate(bad)
                self.assertTrue(any(gate + ': changing an incomplete status requires its distinct scope review'
                                    in error for error in errors), errors)

    def test_13_coordination_copy_accepts_the_graded_assessment(self):
        root = HERE.parents[1]
        spec = importlib.util.spec_from_file_location('graded_coordination', root / 'coordination/manage.py')
        coordination = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(coordination)
        project, assessment, tasks, raw = coordination.read_inputs(root)
        self.assertEqual(raw, (HERE / 'assessment.json').read_bytes())
        coordination.validate(project, assessment, tasks, raw)
        bad = copy.deepcopy(assessment)
        bad['scoring_revision']['graded_increment_rational']['wilson_majorana'] = {'numerator': 1, 'denominator': 1}
        with self.assertRaises(coordination.Invalid):
            coordination.validate(project, bad, tasks, raw)
        bad = copy.deepcopy(assessment)
        bad['route_credit_breakdown']['adjoint_overlap']['completed_weight'] = Fraction(37)
        with self.assertRaises(coordination.Invalid):
            coordination.validate(project, bad, tasks, raw)
        if assessment.get('graded_status_reassessments'):
            for field, value in [('grade', 0), ('scope_review', 'e' * 40 + ':other.md'),
                                 ('previous_status', 'complete')]:
                bad = copy.deepcopy(assessment)
                entry = next(x for x in bad['graded_status_reassessments'] if x['status'] == 'complete')
                entry[field] = value
                with self.assertRaises(coordination.Invalid):
                    coordination.validate_graded_assessment(bad, set(ROUTES))
            for mutate in (lambda entries: entries.pop(),
                           lambda entries: entries.append(copy.deepcopy(entries[0])),
                           lambda entries: entries[0].update(main_only=not entries[0]['main_only'])):
                bad = copy.deepcopy(assessment)
                mutate(bad['graded_status_reassessments'])
                with self.assertRaises(coordination.Invalid):
                    coordination.validate_graded_assessment(bad, set(ROUTES))
        if 'commit' in project['milestone_source'].get('pending_pins', []):
            bad = copy.deepcopy(project)
            bad['milestone_source']['commit'] = 'f' * 40
            with self.assertRaises(coordination.Invalid):
                coordination.validate(bad, assessment, tasks, raw)

    def synthetic_grade_copy(self, adjustments):
        # No file or pin is edited. Reuse a source ID only as a schema fixture.
        root = HERE.parents[1]
        spec = importlib.util.spec_from_file_location('copy_grades', root / 'coordination/manage.py')
        coordinator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(coordinator)
        data = current()
        leaves = {p['id']: p for m in data['milestones'] for p, _ in manager.atomic_entries(m)}
        pin = data['main_publication']['reviews'][0]
        for route, atom, grade in adjustments:
            state = leaves[atom]['routes'][route]
            raise_grade(data, state, grade)
            state['grade_review']['evidence'][0]['source'] = pin
        self.assertEqual(manager.validate(data), [])
        assessment = manager.assess(data)
        raw = (manager.exact_json(assessment) + '\n').encode()
        project, _, tasks, _ = coordinator.read_inputs(root)
        project['milestone_source']['assessment_blob'] = coordinator.git_blob_sha(raw)
        coordinator.validate(project, json.loads(raw, parse_float=Fraction), tasks, raw)
        return coordinator, assessment, pin

    def test_grade_only_and_status_plus_grade_are_counted_once(self):
        w, o = 'wilson_majorana', 'adjoint_overlap'
        base = manager.assess(current())
        _, result, pin = self.synthetic_grade_copy([
            (w, 'C14', Fraction(3, 4)), (w, 'B08.3.5', Fraction(1, 4)),
            (w, 'C18', Fraction(3, 4)), (o, 'C14', Fraction(1, 4))])
        deltas = {w: Fraction(1, 2) + Fraction(1, 50) + Fraction(1, 4), o: -Fraction(1, 2)}
        for route in ROUTES:
            for key in ('route_scores', 'main_only_route_scores'):
                self.assertEqual(result[key][route] - base[key][route], deltas.get(route, 0))
        self.assertEqual(result['atomic_status_counts'], base['atomic_status_counts'])
        self.assertEqual(result['assessment_updates'], base['assessment_updates'])
        rows = result['graded_status_reassessments']
        self.assertEqual(len(rows), len(base['graded_status_reassessments']) + 3)
        adjusted = {(row['route'], row['atom']): row for row in rows if 'grade_review' in row}
        self.assertEqual(len(adjusted), 4)
        for key, row in adjusted.items():
            self.assertEqual(row['grade_review']['scope_review'], pin)
            if key == (w, 'C18'):
                self.assertEqual((row['previous_status'], row['status']), ('open', 'partial'))
                self.assertNotEqual(row['scope_review'], pin)
            else:
                self.assertEqual(row['previous_status'], row['status'])
                self.assertEqual(row['scope_review'], pin)

    def test_grade_only_copy_rejects_invalid_rows(self):
        coordinator, result, _ = self.synthetic_grade_copy([('adjoint_overlap', 'C14', Fraction(3, 4))])
        for label, mutate in {
            'duplicate': lambda rows, r: rows.append(copy.deepcopy(r)),
            'route': lambda rows, r: r.update(route='nonexistent'),
            'atom': lambda rows, r: r.update(atom='C99'),
            'parent': lambda rows, r: r.update(atom='B08.2'),
            'prior': lambda rows, r: r.update(previous_status='open'),
            'weight': lambda rows, r: r.update(weight=1),
            'missing review': lambda rows, r: r.pop('grade_review'),
            'wrong pin': lambda rows, r: r['grade_review'].update(scope_review='f'*40 + ':x.md'),
            'basis': lambda rows, r: r['grade_review'].update(grade_basis=' '),
            'family': lambda rows, r: r['grade_review'].update(reviewer_family=' CLAUDE '),
        }.items():
            with self.subTest(case=label):
                changed = copy.deepcopy(result)
                rows = changed['graded_status_reassessments']
                mutate(rows, next(r for r in rows if 'grade_review' in r))
                with self.assertRaises(coordinator.Invalid):
                    coordinator.validate_graded_assessment(changed, set(ROUTES))

    def test_versions_within_a_model_family_are_not_distinct_reviews(self):
        coordinator, result, _ = self.synthetic_grade_copy([('adjoint_overlap', 'C14', Fraction(3, 4))])
        copied = next(r['grade_review'] for r in result['graded_status_reassessments'] if 'grade_review' in r)
        data = current()
        state = next(m for m in data['milestones'] if m['id'] == 'C14')['routes']['adjoint_overlap']
        for author, reviewer in (('GPT-5.5', 'GPT-6'), ('ChatGPT', 'OpenAI Codex GPT-6.2'),
                                 ('Claude', 'Claude Opus 5.5')):
            with self.subTest(author=author, reviewer=reviewer):
                raise_grade(data, state, Fraction(3, 4), author_family=author, reviewer_family=reviewer)
                self.assertTrue(any('different model family' in msg for msg in manager.validate(data)))
                copied.update(author_family=author, reviewer_family=reviewer)
                with self.assertRaisesRegex(coordinator.Invalid, 'different model family'):
                    coordinator.validate_graded_assessment(result, set(ROUTES))

    def test_explicit_default_adds_no_reassessment(self):
        _, result, _ = self.synthetic_grade_copy([('adjoint_overlap', 'C14', Fraction(1, 2))])
        original = manager.assess(current())
        self.assertEqual(result['graded_status_reassessments'], original['graded_status_reassessments'])
        self.assertEqual(result['route_scores'], original['route_scores'])
        self.assertEqual(result['explicit_grade_count'], original['explicit_grade_count'] + 1)

    def test_each_incomplete_active_atom_in_isolation(self):
        # Test arithmetic across both the frozen and changed statuses. Never
        # claim that this synthetic reviewer or one of these raises is real.
        coordinator, base, pin = self.synthetic_grade_copy([])
        data = current()
        for milestone in data['milestones']:
            for atom, weight in manager.atomic_entries(milestone):
                for route in ('wilson_majorana', 'adjoint_overlap'):
                    state = atom['routes'][route]
                    if state['status'] == 'complete' or 'grade' in state:
                        continue
                    with self.subTest(route=route, gate=atom['id']):
                        written = copy.deepcopy(state)
                        raise_grade(data, written, DEFAULT[state['status']] + Fraction(1, 4))
                        written['grade_review']['evidence'][0]['source'] = pin
                        atom['routes'][route] = written
                        try:
                            self.assertEqual(manager.validate(data), [])
                            result = manager.assess(data)
                            coordinator.validate_graded_assessment(result, set(ROUTES))
                            for other in ROUTES:
                                self.assertEqual(result['route_scores'][other] - base['route_scores'][other],
                                                 weight / 4 if other == route else 0)
                                self.assertEqual(result['main_only_route_scores'][other] -
                                                 base['main_only_route_scores'][other],
                                                 weight / 4 if other == route and on_main(state, data) else 0)
                            self.assertEqual(result['atomic_status_counts'], base['atomic_status_counts'])
                            self.assertEqual(result['assessment_updates'], base['assessment_updates'])
                        finally:
                            atom['routes'][route] = state


if __name__ == '__main__':
    unittest.main(verbosity=2)
