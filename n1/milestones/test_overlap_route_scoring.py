#!/usr/bin/env python3
"""Independent map1.6 preservation and accounting regression tests.

The scientific scope decisions are in the separately published overlap reviews.
These tests assert only immutable inputs, exact bookkeeping, mutation rejection,
and rendering. Synthetic records exist only in memory and assert no
mathematics. They borrow actual prior evidence commits, never prospective pins.
"""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FROZEN = HERE / 'history/map_1_5_0'
PACKET = 'n1/research/overlap_adjoint_20261205/'
BASELINE_IDS = ('A01', 'A02', 'A03', 'A04', 'A05', 'A06', 'A07', 'A08', 'B01')
OLD_ROUTES = ('native_original', 'native_corners', 'wilson_majorana')
ROUTES = (*OLD_ROUTES, 'adjoint_overlap')
BASELINE_COMMIT = 'd712caa70bd46cc6ddf427afa395af3f0edb82f0'
MASS_COMMIT = '292c6fc89a707bb38a19bf7f69b0deb72c1dbdf9'


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


manager = module('overlap_independent_manager', HERE / 'manage.py')
legacy = module('overlap_frozen_manager', FROZEN / 'manage.py')
builder = module('overlap_independent_builder', HERE / 'apply_overlap_route_revision.py')
coordination = module('overlap_independent_coordination', ROOT / 'coordination/manage.py')
incremental = module('overlap_independent_increment', HERE / 'apply_overlap_proof_update.py')


def read(path):
    return json.loads(path.read_text(), parse_float=Fraction)


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def nodes(ledger):
    result = {}
    def visit(item):
        if item['id'] in result:
            raise AssertionError('Duplicate node: ' + item['id'])
        result[item['id']] = item
        for child in item.get('credit_parts', []):
            visit(child)
    for milestone in ledger['milestones']:
        visit(milestone)
    return result


def atoms(ledger, routes=ROUTES):
    return {route + ':' + item['id']: weight
            for milestone in ledger['milestones']
            for item, weight in manager.atomic_entries(milestone)
            for route in routes if item['routes'][route]['status'] == 'complete'}


def records(overlap=0):
    return {route: manager.rational_record(overlap if route == 'adjoint_overlap' else 0)
            for route in ROUTES}


def build_args(ledger, mass=True):
    source = next(source for source in ledger['evidence']
                  if source['id'] == BASELINE_COMMIT + ':' + PACKET + 'overlap_baseline_review.md')
    implementation = next((source['commit'] for source in ledger['evidence']
                           if source['path'] == PACKET + 'overlap_scoring_implementation_review.md'), None)
    return argparse.Namespace(
        baseline_review_commit=BASELINE_COMMIT, mass_proof_commit=MASS_COMMIT if mass else None,
        implementation_review_commit=implementation, assessed_main=ledger['assessed_main'],
        assessed_main_tree=ledger['assessed_main_tree'], research_pr=source['pull_request'] or 308,
        availability=source['availability'])


def coordination_fixture(assessment):
    """Adapt an unpublished in-memory registry copy; do not claim publication."""
    project = read(ROOT / 'coordination/project.json')
    task_document = read(ROOT / 'coordination/tasks.json')
    if not any(route['id'] == 'adjoint_overlap' for route in project['routes']):
        project['routes'].append({'id': 'adjoint_overlap', 'title': 'Adjoint overlap',
                                  'scope': 'Independent adjoint overlap assessment fixture.'})
    raw = (manager.exact_json(assessment) + '\n').encode()
    project['milestone_source']['assessment_blob'] = git_blob(raw)
    return project, assessment, task_document, raw


class OverlapRouteScoring(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.previous = read(FROZEN / 'ledger.json')
        # Preserve all original eleven-point assertions against the exact
        # published ledger. Later proof awards are tested independently below.
        cls.current = incremental.frozen_baseline()
        cls.baseline_review = read(ROOT / PACKET / 'overlap_baseline_review.json')

    def test_01_exact_published_input_bytes(self):
        self.assertEqual(git_blob((FROZEN / 'ledger.json').read_bytes()),
                         '054ebaff99a26dfeb422657887209afeaa043915')
        self.assertEqual(git_blob((FROZEN / 'assessment.json').read_bytes()),
                         'e253fdda1645619f74d8a6841bd0f99ff0d7bf1a')
        self.assertEqual(hashlib.sha256((ROOT / PACKET / 'overlap_baseline_review.json').read_bytes()).hexdigest(),
                         '3303bb0ac06fa451dcedf47779f7e4c74dbbc994cfcd2feb4cb6c57668033670')

    def test_02_both_managers_validate_and_reproduce_all_legacy_products(self):
        self.assertEqual(manager.validate(self.previous), [])
        self.assertEqual(legacy.validate(self.previous), [])
        old_products = legacy.products(self.previous)
        self.assertEqual(set(old_products), {'README.md', 'catalog.md', 'assessment.json',
                                             'obstructions.md', 'B08_refinement_1_5.md'})
        self.assertEqual(manager.products(self.previous), old_products)
        for name, content in old_products.items():
            self.assertEqual(content.encode(), (FROZEN / name).read_bytes(), name)

    def test_03_exact_counts_budgets_and_four_route_scores(self):
        self.assertEqual(manager.validate(self.current), [])
        result = manager.assess(self.current)
        self.assertEqual((result['milestone_count'], result['atomic_gate_count'], result['total_points']), (75, 86, 100))
        self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), 11))))
        self.assertEqual(result['headline_score_rational'], {'numerator': 1012, 'denominator': 25})
        self.assertEqual([(c['id'], c['budget']) for c in result['categories']],
                         [('A', 10), ('B', 10), ('C', 25), ('D', 20), ('E', 20), ('F', 15)])
        self.assertEqual([c['scores']['adjoint_overlap'] for c in result['categories']], [9, 1, 1, 0, 0, 0])

    def test_04_complete_old_node_payloads_and_acceptance_tree_are_preserved(self):
        before, after = nodes(self.previous), nodes(self.current)
        self.assertEqual(list(before), list(after))
        def restored(old, new):
            value = copy.deepcopy(new)
            self.assertEqual(tuple(value['routes']), ROUTES)
            value['routes'].pop('adjoint_overlap')
            if 'route_acceptance' in value:
                self.assertEqual(value['route_acceptance'].pop('adjoint_overlap'), old['acceptance'])
            self.assertEqual(value['evidence'][:len(old.get('evidence', []))], old.get('evidence', []))
            if 'evidence' in old:
                value['evidence'] = old['evidence']
            else:
                value.pop('evidence')
            if 'credit_parts' in value:
                value['credit_parts'] = [restored(a, b) for a, b in zip(old['credit_parts'], new['credit_parts'])]
            self.assertEqual(value, old, old['id'])
            return value
        for old, new in zip(self.previous['milestones'], self.current['milestones']):
            restored(old, new)
        for key in ('categories', 'completion_target', 'unscored_guardrails'):
            self.assertEqual(self.current[key], self.previous[key], key)
        self.assertEqual(self.current['routes'][:3], self.previous['routes'])

    def test_05_old_evidence_and_all_history_are_preserved(self):
        for key in ('evidence', 'assessment_updates', 'main_evidence_commits', 'priority_queue'):
            self.assertEqual(self.current[key][:len(self.previous[key])], self.previous[key], key)
        self.assertEqual(self.current['scoring_revision_history'],
                         self.previous['scoring_revision_history'] + [self.previous['scoring_revision']])

    def test_06_baseline_ten_and_only_new_C08_one_have_separate_accounting(self):
        revision = self.current['scoring_revision']
        expected_atoms = set(atoms(self.previous, OLD_ROUTES)) | {'adjoint_overlap:' + atom for atom in BASELINE_IDS}
        self.assertEqual(set(revision['baseline_completed_route_atoms']), expected_atoms)
        self.assertEqual(self.baseline_review['completed_atomic_ids'], list(BASELINE_IDS))
        self.assertEqual(revision['new_mathematical_score_increment_rational'], records())
        self.assertEqual(revision['accounting_only_score_increment_rational'], records(10))
        updates = manager.post_revision_updates(self.current)
        self.assertEqual(len(updates), 1)
        self.assertEqual(updates[0]['commit'], MASS_COMMIT)
        self.assertEqual(updates[0]['completed_route_atoms'], ['adjoint_overlap:C08'])
        self.assertEqual(updates[0]['route_point_deltas_rational'], records(1))
        self.assertEqual(updates[0]['accounting_only_point_deltas_rational'], records())
        self.assertEqual(set(atoms(self.current)) - expected_atoms, {'adjoint_overlap:C08'})

    def test_07_prior_overlap_is_unassessed_without_fabricated_zero(self):
        revision = self.current['scoring_revision']
        self.assertEqual(revision['added_routes'], ['adjoint_overlap'])
        self.assertEqual(revision['previously_unassessed_routes'], ['adjoint_overlap'])
        for key in ('previous_route_scores_rational', 'original_route_scores'):
            self.assertEqual(set(revision[key]), set(OLD_ROUTES))
        self.assertEqual(revision['no_new_proof_route_scores_rational']['adjoint_overlap'], manager.rational_record(10))

    def test_08_frozen_baseline_source_blobs_are_not_replaced_by_live_bytes(self):
        sources = {source['id']: source for source in self.current['evidence']}
        for pin in self.baseline_review['evidence_pins']:
            source = sources[pin['commit'] + ':' + pin['path']]
            self.assertEqual(source['blob_sha'], pin['git_blob_sha'], pin['path'])
            self.assertEqual(source['availability'], 'assessed_main')
        actual_blob = builder.blob
        frozen_paths = {pin['path'] for pin in self.baseline_review['evidence_pins']}
        def prohibit_live_frozen_blob(path):
            self.assertNotIn(path, frozen_paths, 'Historical inputs must use their published pins.')
            return actual_blob(path)
        with mock.patch.object(builder, 'blob', side_effect=prohibit_live_frozen_blob):
            rebuilt = builder.build(build_args(self.current))
        self.assertEqual(rebuilt, self.current)

    def test_09_builder_reproduces_current_and_baseline_without_writing(self):
        paths = (FROZEN / 'ledger.json', HERE / 'ledger.json')
        before = {path: path.read_bytes() for path in paths}
        self.assertEqual(builder.build(build_args(self.current)), self.current)
        baseline = builder.build(build_args(self.current, mass=False))
        self.assertEqual(manager.assess(baseline)['route_scores']['adjoint_overlap'], 10)
        self.assertEqual(manager.post_revision_updates(baseline), [])
        for path in paths:
            self.assertEqual(path.read_bytes(), before[path])

    def test_10_assessment_and_rendering_leave_history_unchanged(self):
        data = copy.deepcopy(self.current)
        original = manager.exact_json(data)
        manager.assess(data)
        products = manager.products(data)
        self.assertEqual(manager.exact_json(data), original)
        for name, content in products.items():
            self.assertEqual(git_blob(content.encode()),
                             incremental.read_manifest()['baseline']['product_blobs'][name], name)

    def test_11_four_route_tables_and_separate_maximum_headline(self):
        products = manager.products(self.current)
        text = products['README.md']
        self.assertIn('| Area | Milestones | Budget | Native original | Native four-corner | Wilson–Majorana | Adjoint overlap |', text)
        self.assertIn('| **Total** | **75** | **100** | **25** | **26** | **40.48** | **11** |', text)
        self.assertIn('| Evidence included | Native original | Native four-corner | Wilson–Majorana | Adjoint overlap |', text)
        self.assertIn('Adjoint overlap', products['catalog.md'])
        for line in text.splitlines():
            if line.startswith('| [') and '#a)' in line:
                self.assertEqual(line.count('|'), 8)
        self.assertEqual(manager.assess(self.current)['headline_score'], Fraction(1012, 25))
        self.assertNotIn('three routes', self.current['scoring']['headline'])

    def test_12_coordination_accepts_complete_four_route_fixture(self):
        assessment = manager.assess(self.current)
        coordination.validate(*coordination_fixture(assessment))
        self.assertEqual(coordination.post_revision_deltas(assessment, set(ROUTES),
                         {m['id'] for m in self.current['milestones']}),
                         dict(zip(ROUTES, (0, 0, 0, 1))))

    def test_13_changed_criteria_weights_and_refinement_are_rejected(self):
        for mode in ('acceptance', 'weight', 'conjunction', 'child', 'old_route_acceptance', 'overlap_acceptance'):
            with self.subTest(mode=mode):
                data = copy.deepcopy(self.current)
                items = nodes(data)
                if mode == 'acceptance':
                    items['A01']['acceptance'].append('Synthetic weakened condition.')
                elif mode == 'weight':
                    items['A01']['weight'] += 1
                    items['A02']['weight'] -= 1
                elif mode == 'conjunction':
                    items['B08']['credit_refinement_conjunction'] += ' Synthetic mutation.'
                elif mode == 'child':
                    items['B08.3']['credit_parts'].pop()
                else:
                    route = 'wilson_majorana' if mode == 'old_route_acceptance' else 'adjoint_overlap'
                    items['B08.3.1']['route_acceptance'][route].append('Synthetic changed condition.')
                self.assertTrue(manager.validate(data))

    def test_14_history_mutation_and_fabricated_previous_score_are_rejected(self):
        for mode in ('evidence', 'updates', 'revision_history', 'previous_zero', 'baseline_atom', 'registration_proof'):
            with self.subTest(mode=mode):
                data = copy.deepcopy(self.current)
                revision = data['scoring_revision']
                if mode == 'evidence':
                    data['evidence'][0]['availability'] = 'open_pull_request'
                    data['evidence'][0]['pull_request'] = 308
                elif mode == 'updates':
                    data['assessment_updates'][0]['summary'] += ' Synthetic changed history.'
                elif mode == 'revision_history':
                    data['scoring_revision_history'].pop()
                elif mode == 'previous_zero':
                    revision['previous_route_scores_rational']['adjoint_overlap'] = manager.rational_record(0)
                elif mode == 'baseline_atom':
                    revision['baseline_completed_route_atoms'].append('adjoint_overlap:A01')
                else:
                    revision['new_mathematical_score_increment_rational'] = records(10)
                self.assertTrue(manager.validate(data))

    def test_15_missing_distinct_review_or_hypotheses_rejects_overlap_credit(self):
        kinds = {s['id']: s['kind'] for s in self.current['evidence']}
        for mode in ('review', 'proof', 'hypotheses'):
            with self.subTest(mode=mode):
                data = copy.deepcopy(self.current)
                state = nodes(data)['C08']['routes']['adjoint_overlap']
                if mode == 'hypotheses':
                    state['hypothesis_checks'] = []
                else:
                    kind = 'scope_review' if mode == 'review' else 'proof_note'
                    state['closure_evidence'] = [r for r in state['closure_evidence'] if kinds[r['source']] != kind]
                self.assertTrue(manager.validate(data))

    def test_16_duplicate_commit_duplicate_atom_and_old_credit_replay_rejected(self):
        for mode in ('commit', 'same_update', 'later_C08', 'baseline_A01', 'old_Wilson'):
            with self.subTest(mode=mode):
                data = copy.deepcopy(self.current)
                if mode == 'commit':
                    data['assessment_updates'].append(copy.deepcopy(data['assessment_updates'][-1]))
                elif mode == 'same_update':
                    data['assessment_updates'][-1]['completed_route_atoms'].append('adjoint_overlap:C08')
                else:
                    used = {update['commit'] for update in data['assessment_updates']}
                    source = next(s for s in data['evidence'] if s['commit'] not in used)
                    replay = ('wilson_majorana:A01' if mode == 'old_Wilson' else
                              'adjoint_overlap:A01' if mode == 'baseline_A01' else 'adjoint_overlap:C08')
                    delta = records(0 if mode == 'old_Wilson' else 1)
                    if mode == 'old_Wilson':
                        delta['wilson_majorana'] = manager.rational_record(1)
                    data['assessment_updates'].append({
                        'commit': source['commit'], 'previous_assessment': MASS_COMMIT,
                        'change_type': 'Synthetic invalid replay; no scientific claim.',
                        'route_point_deltas_rational': delta,
                        'accounting_only_point_deltas_rational': records(), 'completed_route_atoms': [replay]})
                self.assertTrue(manager.validate(data))

    def test_17_unlogged_completion_wrong_delta_or_accounting_award_rejected(self):
        for mode in ('completion', 'delta', 'accounting', 'anchor'):
            with self.subTest(mode=mode):
                data = copy.deepcopy(self.current)
                if mode == 'completion':
                    state = copy.deepcopy(nodes(data)['A01']['routes']['adjoint_overlap'])
                    nodes(data)['A09']['routes']['adjoint_overlap'] = state
                elif mode == 'delta':
                    data['assessment_updates'][-1]['route_point_deltas_rational'] = records(2)
                elif mode == 'accounting':
                    data['assessment_updates'][-1]['accounting_only_point_deltas_rational'] = records(1)
                else:
                    data['scoring_revision']['accepted_revision_commit'] = MASS_COMMIT
                self.assertTrue(manager.validate(data))

    def test_18_coordination_rejects_previous_zero_replays_and_union_headline(self):
        for mode in ('previous_zero', 'duplicate_atom', 'duplicate_commit', 'rational', 'union', 'accounting'):
            with self.subTest(mode=mode):
                assessment = copy.deepcopy(manager.assess(self.current))
                if mode == 'previous_zero':
                    assessment['scoring_revision']['previous_route_scores_rational']['adjoint_overlap'] = manager.rational_record(0)
                elif mode == 'duplicate_atom':
                    assessment['assessment_updates'][0]['completed_route_atoms'].append('adjoint_overlap:C08')
                elif mode == 'duplicate_commit':
                    assessment['assessment_updates'].append(copy.deepcopy(assessment['assessment_updates'][0]))
                elif mode == 'rational':
                    assessment['route_scores_rational']['adjoint_overlap'] = manager.rational_record(12)
                elif mode == 'accounting':
                    assessment['assessment_updates'][0]['accounting_only_point_deltas_rational'] = records(1)
                else:
                    # A pooled total is wrong even if its decimal and rational agree.
                    assessment['headline_score'] = sum(assessment['route_scores'].values())
                    assessment['headline_score_rational'] = manager.rational_record(assessment['headline_score'])
                with self.assertRaises(coordination.Invalid):
                    coordination.validate(*coordination_fixture(assessment))

    def test_19_binary_floats_and_nonterminating_credits_are_not_score_tokens(self):
        for value in (40.48, True, Fraction(1, 3)):
            with self.assertRaises((TypeError, ValueError)):
                manager.exact_decimal(value)
        with self.assertRaises(TypeError):
            manager.exact_json({'score': 40.48})
        self.assertEqual(manager.exact_decimal(Fraction(1012, 25)), '40.48')

    def test_20_coordination_renders_four_routes_with_three_route_history(self):
        project, assessment, task_document, raw = coordination_fixture(manager.assess(self.current))
        coordination.validate(project, assessment, task_document, raw)
        rendered = coordination.render(project, assessment, task_document)
        title = next(route['title'] for route in project['routes'] if route['id'] == 'adjoint_overlap')
        lines = rendered.splitlines()
        original = next(line for line in lines if line.startswith('Original map '))
        previous = next(line for line in lines if line.startswith('Previous map '))
        self.assertNotIn(title, original.split('. ', 1)[0])
        self.assertNotIn(title, previous.split('. ', 1)[0])
        self.assertIn(title + ' 10', rendered)
        self.assertIn('Previously unassessed', rendered)
        row = next(line for line in lines if line.startswith('| ' + title + ' | '))
        self.assertIn('| 11/100 |', row)
        self.assertIn('adjoint_overlap:C08', rendered)
        self.assertIn(MASS_COMMIT, rendered)

    def test_21_inherited_wilson_atoms_cannot_be_replayed_in_either_validator(self):
        used = {update['commit'] for update in self.current['assessment_updates']}
        source = next(source for source in self.current['evidence']
                      if source['commit'] not in used and source['kind'] == 'proof_note')
        credited = atoms(self.current)
        for identifier in ('B08.3.1', 'B08.3.4', 'B08.3.6'):
            with self.subTest(atom=identifier):
                atom = 'wilson_majorana:' + identifier
                self.assertIn(atom, self.current['scoring_revision']['baseline_completed_route_atoms'])
                delta = records()
                delta['wilson_majorana'] = manager.rational_record(credited[atom])
                replay = {
                    'commit': source['commit'], 'previous_assessment': MASS_COMMIT,
                    'change_type': 'Synthetic inherited-credit replay; no scientific claim.',
                    'route_point_deltas_rational': delta,
                    'accounting_only_point_deltas_rational': records(),
                    'completed_route_atoms': [atom]}
                data = copy.deepcopy(self.current)
                data['assessment_updates'].append(copy.deepcopy(replay))
                errors = manager.validate(data)
                self.assertTrue(any('duplicate or previously counted atomic gate: ' + atom in error
                                    for error in errors), errors)
                assessment = copy.deepcopy(manager.assess(self.current))
                assessment['assessment_updates'].append(copy.deepcopy(replay))
                with self.assertRaisesRegex(coordination.Invalid, 'duplicate completed atomic gate'):
                    coordination.validate(*coordination_fixture(assessment))

    def test_22_a_logged_synthetic_future_wilson_completion_remains_valid(self):
        # Existing immutable pins are structural fixtures only. Their contents
        # do not prove E07; this in-memory test awards no mathematical credit.
        data = copy.deepcopy(self.current)
        used = {update['commit'] for update in data['assessment_updates']}
        proof = next(source for source in data['evidence']
                     if source['commit'] not in used and source['kind'] == 'proof_note'
                     and any(review['commit'] == source['commit'] and review['kind'] == 'scope_review'
                             for review in data['evidence']))
        review = next(source for source in data['evidence']
                      if source['commit'] == proof['commit'] and source['kind'] == 'scope_review')
        milestone = nodes(data)['E07']
        state = milestone['routes']['wilson_majorana']
        self.assertEqual(state['status'], 'open')
        self.assertEqual(milestone['weight'], 2)
        state.update({
            'status': 'complete',
            'closure_note': 'Synthetic accounting fixture only; no E07 theorem is claimed.',
            'closure_evidence': [
                {'source': source['id'], 'sections': 'Structural test fixture only',
                 'scope': 'Borrowed published pin; no mathematical transfer or score award.'}
                for source in (proof, review)],
            'hypothesis_checks': ['Synthetic validation of a correctly logged later Wilson completion.'],
            'excluded_claims': ['This fixture establishes no mathematical E07 result.'],
            'next_action': 'Discard the in-memory fixture after the regression test.'})
        state.pop('remaining_condition')
        delta = records()
        delta['wilson_majorana'] = manager.rational_record(milestone['weight'])
        data['assessment_updates'].append({
            'commit': proof['commit'], 'previous_assessment': MASS_COMMIT,
            'change_type': 'Synthetic future Wilson completion; bookkeeping only, no scientific claim.',
            'route_point_deltas_rational': delta,
            'accounting_only_point_deltas_rational': records(),
            'completed_route_atoms': ['wilson_majorana:E07']})
        self.assertEqual(manager.validate(data), [])
        self.assertEqual(set(atoms(data)) - set(atoms(self.current)), {'wilson_majorana:E07'})
        assessment = manager.assess(data)
        self.assertEqual(assessment['route_scores'],
                         dict(zip(ROUTES, (25, 26, Fraction(1062, 25), 11))))
        self.assertEqual(assessment['headline_score_rational'], manager.rational_record(Fraction(1062, 25)))
        self.assertEqual(assessment['route_scores']['wilson_majorana']
                         - manager.assess(self.current)['route_scores']['wilson_majorana'], 2)
        self.assertEqual(assessment['assessment_updates'][-1]['route_point_deltas_rational'], delta)
        self.assertEqual(assessment['assessment_updates'][-1]['accounting_only_point_deltas_rational'], records())
        coordination.validate(*coordination_fixture(assessment))
        self.assertEqual(coordination.post_revision_deltas(assessment, set(ROUTES),
                         {item['id'] for item in data['milestones']}),
                         dict(zip(ROUTES, (0, 0, 2, 1))))


class OverlapNineGateIncrement(unittest.TestCase):
    """Published proof pins; in-memory availability fixtures make no publication claim."""

    @classmethod
    def setUpClass(cls):
        cls.baseline = incremental.frozen_baseline()
        cls.arguments = {
            'assessed_main': cls.baseline['assessed_main'],
            'assessed_main_tree': cls.baseline['assessed_main_tree'],
            'availability': 'open_pull_request',
        }
        cls.candidate = incremental.build(cls.baseline, **cls.arguments)

    def test_23_exact_nine_gate_change_and_unchanged_all_route_payloads(self):
        incremental.audit_increment(self.baseline, self.candidate)
        self.assertEqual(manager.validate(self.candidate), [])
        result = manager.assess(self.candidate)
        self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), 20))))
        self.assertEqual([category['scores']['adjoint_overlap'] for category in result['categories']],
                         [9, 4, 4, 0, 3, 0])
        self.assertEqual(result['atomic_status_counts']['adjoint_overlap']['complete'], 19)
        self.assertEqual(set(atoms(self.candidate)) - set(atoms(self.baseline)),
                         {'adjoint_overlap:' + name for name in incremental.NINE})
        before, after = nodes(self.baseline), nodes(self.candidate)
        for identifier in before:
            for route in OLD_ROUTES:
                self.assertEqual(before[identifier]['routes'][route], after[identifier]['routes'][route])
        for identifier in ('A09', 'B02', 'B03', 'B07', 'B08', 'B09', 'B10', 'C01', 'C14', 'E01', 'E03', 'E05'):
            self.assertEqual(before[identifier]['routes']['adjoint_overlap'], after[identifier]['routes']['adjoint_overlap'])

    def test_24_two_distinct_actual_updates_keep_the_baseline_and_C08_history(self):
        before = self.baseline['assessment_updates']
        self.assertEqual(self.candidate['assessment_updates'][:len(before)], before)
        updates = manager.post_revision_updates(self.candidate)
        self.assertEqual([update['commit'] for update in updates],
                         [MASS_COMMIT, incremental.CHECKPOINT_COMMIT, incremental.FINAL_COMMIT])
        self.assertEqual([update['route_point_deltas_rational'] for update in updates],
                         [records(1), records(6), records(3)])
        self.assertTrue(all(update['accounting_only_point_deltas_rational'] == records() for update in updates))
        for key in ('scoring_revision', 'scoring_revision_history', 'unscored_guardrails', 'priority_queue'):
            self.assertEqual(self.candidate[key], self.baseline[key], key)

    def test_25_changed_input_or_repeated_application_cannot_award_credit(self):
        for mode in ('criterion', 'weight', 'old_route', 'history', 'revision'):
            changed = copy.deepcopy(self.baseline)
            if mode == 'criterion':
                nodes(changed)['B04']['acceptance'].append('Synthetic changed criterion.')
            elif mode == 'weight':
                nodes(changed)['B04']['weight'] = 2
            elif mode == 'old_route':
                nodes(changed)['E07']['routes']['wilson_majorana']['closure_note'] += ' Changed.'
            elif mode == 'history':
                changed['assessment_updates'][0]['summary'] += ' Changed.'
            else:
                changed['scoring_revision']['review_status'] = 'pending'
            with self.subTest(mode=mode), self.assertRaisesRegex(ValueError, 'exact published overlap11'):
                incremental.build(changed, **self.arguments)
        with self.assertRaisesRegex(ValueError, 'already applied'):
            incremental.build(self.candidate, **self.arguments)
        self.assertEqual(git_blob(incremental.encoded(self.baseline)), incremental.INPUT_BLOB)

    def test_26_incorrect_publication_manifest_and_source_bytes_are_rejected(self):
        for mode in ('duplicate_commit', 'wrong_blob', 'wrong_gate', 'wrong_increment'):
            manifest = incremental.read_manifest()
            if mode == 'duplicate_commit':
                manifest['updates'][1]['commit'] = manifest['updates'][0]['commit']
            elif mode == 'wrong_blob':
                manifest['source_pins'][0]['blob_sha'] = manifest['source_pins'][1]['blob_sha']
            elif mode == 'wrong_gate':
                manifest['updates'][0]['atomic_ids'][0] = 'B02'
            else:
                manifest['updates'][0]['increment'] = 7
            with self.subTest(mode=mode), self.assertRaisesRegex(ValueError, 'manifest changed'):
                incremental.build(self.baseline, manifest=manifest, **self.arguments)
        target = incremental.read_manifest()['source_pins'][0]['local_path']
        def altered_reader(path):
            raw = (ROOT / path).read_bytes()
            return raw + b'\n' if path == target else raw
        with self.assertRaisesRegex(ValueError, 'Published source blob mismatch'):
            incremental.build(self.baseline, reader=altered_reader, **self.arguments)
        for value in ('', 'pending', '0' * 40, 'a' * 40, incremental.FINAL_COMMIT[:12]):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, 'observed full immutable SHA'):
                incremental.build(self.baseline, **{**self.arguments, 'assessed_main': value})

    def test_27_distinct_review_must_match_every_literal_acceptance_and_dependency(self):
        review = json.loads((ROOT / PACKET / 'review20_acceptance.json').read_text())
        incremental.validate_review(self.baseline, review, incremental.NINE)
        for mode in ('acceptance', 'dependency', 'partial', 'weight', 'missing_atom', 'reviewer', 'increment'):
            changed = copy.deepcopy(review)
            if mode == 'acceptance':
                changed['atomic_review'][0]['acceptance'][0] += ' Changed.'
            elif mode == 'dependency':
                changed['atomic_review'][0]['dependencies_unchanged'].pop()
            elif mode == 'partial':
                changed['atomic_review'][0]['status'] = 'partial'
            elif mode == 'weight':
                changed['atomic_review'][0]['credit_rational'] = '2'
            elif mode == 'missing_atom':
                changed['completed_atomic_ids'].pop()
            elif mode == 'reviewer':
                changed['reviewer'] = changed['authors'][0]
            else:
                changed['new_mathematical_increment_rational'] = '10'
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                incremental.validate_review(self.baseline, changed, incremental.NINE)

    def test_28_output_guard_rejects_extra_credit_replays_and_old_payload_mutations(self):
        for mode in ('old_route', 'criterion', 'delta', 'accounting', 'commit', 'atom', 'old_evidence', 'old_history'):
            changed = copy.deepcopy(self.candidate)
            if mode == 'old_route':
                nodes(changed)['E07']['routes']['wilson_majorana']['closure_note'] += ' Changed.'
            elif mode == 'criterion':
                nodes(changed)['B04']['dependencies'].pop()
            elif mode == 'delta':
                changed['assessment_updates'][-1]['route_point_deltas_rational'] = records(4)
            elif mode == 'accounting':
                changed['assessment_updates'][-1]['accounting_only_point_deltas_rational'] = records(1)
            elif mode == 'commit':
                changed['assessment_updates'][-1]['commit'] = incremental.CHECKPOINT_COMMIT
            elif mode == 'atom':
                changed['assessment_updates'][-1]['completed_route_atoms'][0] = 'adjoint_overlap:C08'
            elif mode == 'old_evidence':
                changed['evidence'][0]['kind'] = 'finite_certificate'
            else:
                changed['assessment_updates'][0]['summary'] += ' Changed.'
            with self.subTest(mode=mode), self.assertRaises(ValueError):
                incremental.audit_increment(self.baseline, changed)

    def test_29_candidate_output_never_writes_live_ledger_or_history(self):
        watched = (HERE / 'ledger.json', HERE / 'assessment.json', FROZEN / 'ledger.json')
        original = {path: path.read_bytes() for path in watched}
        with tempfile.TemporaryDirectory(prefix='overlap20-scoring-') as directory:
            output = Path(directory) / 'candidate'
            products = incremental.write_candidate(self.candidate, output)
            self.assertEqual(set(products), {'ledger.json', 'README.md', 'catalog.md', 'assessment.json', 'obstructions.md'})
            self.assertEqual(read(output / 'ledger.json'), self.candidate)
            for name, expected in manager.products(self.candidate).items():
                self.assertEqual((output / name).read_text(), expected, name)
            with self.assertRaisesRegex(ValueError, 'new or empty'):
                incremental.write_candidate(self.candidate, output)
        with self.assertRaisesRegex(ValueError, 'outside the repository'):
            incremental.write_candidate(self.candidate, HERE / 'candidate')
        for path, raw in original.items():
            self.assertEqual(path.read_bytes(), raw)

    def test_30_availability_is_explicit_and_never_relabels_old_evidence(self):
        # These are in-memory structural availability fixtures. They do not
        # assert that the new proof was on the historical observed main.
        opened = manager.assess(self.candidate)
        self.assertEqual(opened['main_only_route_scores']['adjoint_overlap'], 11)
        merged = incremental.build(self.baseline, **{**self.arguments, 'availability': 'assessed_main'})
        result = manager.assess(merged)
        self.assertEqual(result['main_only_route_scores']['adjoint_overlap'], 20)
        self.assertEqual(merged['evidence'][:len(self.baseline['evidence'])], self.baseline['evidence'])
        self.assertEqual(result['headline_score'], Fraction(1012, 25))
        previous = manager.assess(self.baseline)
        for route in OLD_ROUTES:
            self.assertEqual(result['main_only_route_scores'][route], previous['main_only_route_scores'][route])
        self.assertEqual(result['main_only_headline_score'],
                         max(Fraction(20), *(previous['main_only_route_scores'][route] for route in OLD_ROUTES)))

    def test_31_coordination_accepts_exact_twenty_without_pooling_routes(self):
        assessment = manager.assess(self.candidate)
        coordination.validate(*coordination_fixture(assessment))
        self.assertEqual(coordination.post_revision_deltas(assessment, set(ROUTES),
                         {item['id'] for item in self.candidate['milestones']}),
                         dict(zip(ROUTES, (0, 0, 0, 10))))
        assessment['assessment_updates'].append(copy.deepcopy(assessment['assessment_updates'][-1]))
        with self.assertRaises(coordination.Invalid):
            coordination.validate(*coordination_fixture(assessment))

    def test_32_live_accounting_is_exact_baseline_or_the_reviewed_increment(self):
        live = read(HERE / 'ledger.json')
        live_blob = git_blob(incremental.encoded(live))
        if live_blob == incremental.INPUT_BLOB:
            self.assertEqual(live, self.baseline)
        elif live_blob == '330a3051a6d91a83b73a7d6bf4409ad7e7a3352c':
            # Exact separately audited successor, not an exception for arbitrary later ledgers.
            first_block = module('overlap_first_block', HERE / 'apply_overlap_first_block_update.py')
            packet_path = HERE / 'reviews/overlap_first_block_20261205/exact_first_overlap_block.json'
            self.assertEqual(hashlib.sha256(packet_path.read_bytes()).hexdigest(), first_block.PACKET_DIGEST)
            packet = read(packet_path)
            self.assertEqual(set(packet['gates']), {'C01', 'C02', 'C03', 'C04', 'C09', 'E03'})
            updates = manager.post_revision_updates(live)
            self.assertEqual([x['commit'] for x in updates[-3:]], [x['commit'] for x in packet['updates']])
            self.assertEqual([x['route_point_deltas_rational'] for x in updates[-3:]],
                             [records(3), records(2), records(1)])
            self.assertTrue(all(x['accounting_only_point_deltas_rational'] == records() for x in updates[-3:]))
            result = manager.assess(live)
            self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), 26))))
            self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, 20))))
        elif live_blob == '2f7485ac2c5091f16ed5681fe022b866a9e6bac7':
            e05 = module('overlap_e05', HERE / 'apply_overlap_e05_update.py')
            path = HERE / 'reviews/overlap_e05_20261205/e05_exact.json'
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), e05.PACKET_SHA)
            packet = read(path)
            self.assertEqual(packet['gate'], 'E05')
            update = manager.post_revision_updates(live)[-1]
            self.assertEqual(update['commit'], packet['scope_review'].split(':', 1)[0])
            self.assertEqual(update['completed_route_atoms'], ['adjoint_overlap:E05'])
            self.assertEqual(update['route_point_deltas_rational'], records(1))
            self.assertEqual(update['accounting_only_point_deltas_rational'], records())
            result = manager.assess(live)
            self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), 27))))
            self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, 20))))
        elif live_blob == '00146e898eef008eeaa0c99a22bff5063f11e864':
            c07 = module('overlap_c07', HERE / 'apply_overlap_c07_update.py')
            path = HERE / 'reviews/overlap_c07_20261205/c07_exact.json'
            self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), c07.PACKET_SHA)
            packet = read(path)
            self.assertEqual(packet['gate'], 'C07')
            update = manager.post_revision_updates(live)[-1]
            self.assertEqual(update['commit'], packet['scope_review'].split(':', 1)[0])
            self.assertEqual(update['completed_route_atoms'], ['adjoint_overlap:C07'])
            self.assertEqual(update['route_point_deltas_rational'], records(1))
            self.assertEqual(update['accounting_only_point_deltas_rational'], records())
            result = manager.assess(live)
            self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), 28))))
            self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, 20))))
        elif live_blob == '0e11a9da2ace218beba985fdaf6dca46a75d5057':
            assessed = module('overlap_a09_e01', HERE / 'apply_overlap_a09_e01_update.py')
            self.assertEqual(assessed.BASELINE, '00146e898eef008eeaa0c99a22bff5063f11e864')
            self.assertEqual(live['assessed_main'], assessed.MAIN)
            self.assertEqual(live['assessed_main_tree'], assessed.TREE)
            self.assertIn(assessed.MAIN, live['main_evidence_commits'])
            pins = {x['path']: x for x in live['evidence'] if x['commit'] == assessed.MAIN}
            self.assertEqual(set(pins), {assessed.PREFIX + k for k in assessed.PINS})
            for filename, (sha, kind) in assessed.PINS.items():
                item = pins[assessed.PREFIX + filename]
                self.assertEqual((item['blob_sha'], item['kind'], item['availability'], item['pull_request']),
                                 (sha, kind, 'assessed_main', 316))
            self.assertEqual(manager.post_revision_updates(live)[-1]['completed_route_atoms'],
                             ['adjoint_overlap:A09', 'adjoint_overlap:E01'])
            self.assertEqual(manager.post_revision_updates(live)[-1]['route_point_deltas_rational'], records(2))
            self.assertEqual(manager.post_revision_updates(live)[-1]['accounting_only_point_deltas_rational'], records())
            result = manager.assess(live)
            self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), 30))))
            self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, 22))))
            self.assertEqual(result['headline_score'], Fraction(1012, 25))
            self.assertEqual(result['main_only_headline_score'], 22)
        elif live_blob == '3bae03f50b7c396e677c6d32aaa4887ad47d7a6f':
            update = manager.post_revision_updates(live)[-1]
            self.assertEqual(update['commit'], '80ba820edd50aa6db812c763453a0e2443e43c0b')
            self.assertEqual(update['completed_route_atoms'], ['adjoint_overlap:B08.1'])
            self.assertEqual(update['route_point_deltas_rational'], records(Fraction(1, 5)))
            self.assertEqual(update['accounting_only_point_deltas_rational'], records())
            group = next(row for row in live['milestones'] if row['id'] == 'B08')
            complete = [(atom['id'], weight) for atom, weight in manager.atomic_entries(group)
                        if atom['routes']['adjoint_overlap']['status'] == 'complete']
            self.assertEqual(complete, [('B08.1', Fraction(1, 5))])
            self.assertEqual(group['routes']['adjoint_overlap']['status'], 'partial')
            result = manager.assess(live)
            self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), Fraction(151, 5)))))
            self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, Fraction(111, 5)))))
        elif live_blob == 'cd7cac793999bb15999859f902ad17de84ef4c99':
            uv = module('overlap_real_uv', HERE / 'apply_overlap_c11_c12_c13_update.py')
            publication = read(HERE / 'reviews/overlap_c11_c12_c13_20261205/publication.json')
            self.assertEqual(uv.BASELINE_BLOB, '3bae03f50b7c396e677c6d32aaa4887ad47d7a6f')
            self.assertEqual(uv.CRITERION_BLOB, '0e11a9da2ace218beba985fdaf6dca46a75d5057')
            self.assertTrue(publication['research_merged'])
            self.assertEqual(publication['research_pull_request'], 321)
            self.assertEqual(publication['research_merge_commit'], '6893ea6b1ddaade4a07e1bf34d35a4c49ae75095')
            self.assertEqual(live['assessed_main'], publication['research_merge_commit'])
            self.assertEqual(live['assessed_main_tree'], publication['research_merge_tree'])
            all_sources = {source['id']: source for source in live['evidence']}
            for pin in publication['sources']:
                source = all_sources[pin['commit'] + ':' + pin['path']]
                for key in ('path', 'commit', 'blob_sha', 'availability', 'pull_request', 'kind'):
                    self.assertEqual(source[key], pin[key])
                if pin['path'].startswith(uv.DONOR_PREFIX):
                    self.assertEqual((pin['availability'], pin['commit'], pin['pull_request']),
                                     ('open_pull_request', uv.DONOR_COMMIT, 268))
            update = manager.post_revision_updates(live)[-1]
            self.assertEqual(update['completed_route_atoms'], ['adjoint_overlap:' + gate for gate in uv.GATES])
            self.assertEqual(update['route_point_deltas_rational'], records(6))
            self.assertEqual(update['accounting_only_point_deltas_rational'], records())
            for gate in uv.GATES:
                row = next(m for m in live['milestones'] if m['id'] == gate)
                self.assertEqual(row['weight'], 2)
                self.assertEqual(row['routes']['adjoint_overlap']['status'], 'complete')
                self.assertTrue(any(all_sources[ref['source']]['availability'] == 'open_pull_request'
                                    for ref in row['routes']['adjoint_overlap']['closure_evidence']))
            b08 = next(row for row in live['milestones'] if row['id'] == 'B08')
            self.assertEqual([(a['id'], w) for a, w in manager.atomic_entries(b08)
                              if a['routes']['adjoint_overlap']['status'] == 'complete'],
                             [('B08.1', Fraction(1, 5))])
            self.assertEqual(b08['routes']['adjoint_overlap']['status'], 'partial')
            result = manager.assess(live)
            self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012, 25), Fraction(181, 5)))))
            self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, Fraction(111, 5)))))
            self.assertEqual((result['milestone_count'], result['atomic_gate_count'], result['total_points']), (75, 86, 100))
        elif live_blob == '218e7780453dd525c106a1fb6db2398674290517':
            scored = module('overlap_massless_pr325', HERE / 'apply_overlap_massless_pr325_update.py')
            self.assertEqual(live['assessed_main'], scored.MAIN)
            self.assertIn(scored.MAIN, live['main_evidence_commits'])
            pins = {x['path']: x for x in live['evidence'] if x['commit'] == scored.MAIN}
            for filename, sha in scored.PINS:
                source = pins['n1/research/overlap_adjoint_20261205/' + filename]
                self.assertEqual((source['blob_sha'], source['availability'], source['pull_request']),
                                 (sha, 'assessed_main', 325))
            update = manager.post_revision_updates(live)[-1]
            self.assertEqual(update['route_point_deltas_rational'], records(Fraction(3, 5)))
            self.assertEqual(update['accounting_only_point_deltas_rational'], records())
            leaves = ['B08.2.1','B08.2.2.1','B08.2.2.2'] + [f'B08.3.{i}' for i in range(1,7)] + ['B08.4']
            self.assertEqual(update['completed_route_atoms'], ['adjoint_overlap:' + x for x in leaves])
            self.assertEqual(live['assessment_updates'][-1]['completed_conjunctions_without_extra_credit'],
                             ['adjoint_overlap:B08.2.2','adjoint_overlap:B08.2','adjoint_overlap:B08.3'])
            b08 = next(x for x in live['milestones'] if x['id'] == 'B08')
            self.assertEqual([a['id'] for a, w in manager.atomic_entries(b08)
                              if a['routes']['adjoint_overlap']['status'] == 'complete'], ['B08.1'] + leaves)
            self.assertEqual(b08['routes']['adjoint_overlap']['status'], 'partial')
            result = manager.assess(live)
            self.assertEqual(result['route_scores'], dict(zip(ROUTES, (25, 26, Fraction(1012,25), Fraction(184,5)))))
            self.assertEqual(result['main_only_route_scores'], dict(zip(ROUTES, (20, 21, 0, Fraction(114,5)))))
            self.assertEqual((result['milestone_count'], result['atomic_gate_count'], result['total_points']), (75, 86, 100))
        else:
            incremental.audit_increment(self.baseline, live)
        self.assertEqual(manager.validate(live), [])
        for name, expected in manager.products(live).items():
            self.assertEqual((HERE / name).read_text(), expected, name)


if __name__ == '__main__':
    unittest.main(verbosity=2)
