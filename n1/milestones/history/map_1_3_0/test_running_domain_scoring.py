#!/usr/bin/env python3
"""Recursive exact accounting controls; synthetic closures prove no physics."""
from __future__ import annotations
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('running_domain_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)

def read(relative='ledger.json'):
    return json.loads((HERE / relative).read_text(), parse_float=Fraction)

def b08(data):
    return next(m for m in data['milestones'] if m['id'] == 'B08')

def group(data):
    return next(p for p in b08(data)['credit_parts'] if p['id'] == 'B08.2')

def child(data, index=0):
    return group(data)['credit_parts'][index]

def synthetic_state(record, complete, refs):
    state = record['routes']['wilson_majorana']
    state['status'] = 'complete' if complete else 'partial'
    state['closure_evidence'] = copy.deepcopy(refs) if complete else []
    state['hypothesis_checks'] = ['Synthetic accounting fixture only; no scientific closure is asserted.']
    state['remaining_condition'] = '' if complete else 'Synthetic incomplete obligation.'


class RunningDomainAccounting(unittest.TestCase):
    def test_preserve_all_prior_milestones_parts_and_evidence(self):
        previous, current = read('history/map_1_1_0/ledger.json'), read()
        raw = (HERE / 'history/map_1_1_0/ledger.json').read_bytes()
        self.assertEqual(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
                         '96e842a10d61d49bfd4afbf0053baa0eb655fbe2')
        self.assertEqual(current['categories'], previous['categories'])
        self.assertEqual(current['evidence'][:len(previous['evidence'])], previous['evidence'])
        self.assertEqual(len(previous['evidence']), 655)
        self.assertEqual(len(current['milestones']), 75)
        self.assertEqual(sum(len(m['routes']) for m in current['milestones']), 225)
        for before, after in zip(previous['milestones'], current['milestones']):
            after = copy.deepcopy(after)
            if before['id'] == 'B08':
                after.pop('credit_refinement_conjunction')
                part = next(p for p in after['credit_parts'] if p['id'] == 'B08.2')
                for key in ('credit_parts', 'credit_divisor', 'credit_conjunction'):
                    part.pop(key)
            self.assertEqual(after, before)
        self.assertEqual(len(b08(current)['credit_parts']), 5)
        self.assertEqual(sum(len(p['routes']) for p in b08(current)['credit_parts']), 15)

    def test_both_previous_maps_render_byte_identically(self):
        for version in ('map_1_0_0', 'map_1_1_0'):
            prefix = 'history/' + version + '/'
            previous = read(prefix + 'ledger.json')
            self.assertEqual(manager.validate(previous), [])
            for name, text in manager.products(previous).items():
                self.assertEqual(text, (HERE / prefix / name).read_text(), (version, name))

    def test_old_evidence_baseline_and_current_gate_counts(self):
        data = read()
        self.assertEqual(manager.validate(data), [])
        result = manager.assess(data)
        expected = Fraction(201, 5)
        if child(data)['routes']['wilson_majorana']['status'] == 'complete':
            expected += Fraction(1, 10)
        self.assertEqual(result['route_scores'], {
            'native_original': 25, 'native_corners': 26, 'wilson_majorana': expected})
        self.assertEqual(result['milestone_count'], 75)
        self.assertEqual(result['atomic_gate_count'], 80)
        self.assertEqual(result['total_points'], 100)
        self.assertEqual(result['main_only_route_scores'], {
            'native_original': 20, 'native_corners': 21, 'wilson_majorana': 0})
        self.assertEqual(b08(data)['routes']['wilson_majorana']['status'], 'open')
        self.assertEqual(group(data)['routes']['wilson_majorana']['status'], 'partial')
        self.assertEqual(child(data, 1)['routes']['wilson_majorana']['status'], 'partial')
        for atom in group(data)['credit_parts']:
            for state in atom['routes'].values():
                state['status'] = 'partial'
        baseline = manager.assess(data)['route_scores']
        self.assertEqual(baseline, {'native_original': 25, 'native_corners': 26,
                                    'wilson_majorana': Fraction(201, 5)})
        self.assertEqual(data['scoring_revision']['no_new_proof_route_scores_rational'],
                         {route: manager.rational_record(value) for route, value in baseline.items()})

    def test_all_64_leaf_subsets_without_double_count(self):
        template = read()
        refs = b08(template)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence']
        for mask in range(64):
            data = copy.deepcopy(template)
            leaves = manager.atomic_entries(b08(data))
            self.assertEqual(len(leaves), 6)
            expected = Fraction(40)
            for index, (part, weight) in enumerate(leaves):
                complete = bool(mask & (1 << index))
                synthetic_state(part, complete, refs)
                if complete:
                    expected += weight
            synthetic_state(group(data), all(p['routes']['wilson_majorana']['status'] == 'complete'
                                            for p in group(data)['credit_parts']), refs)
            synthetic_state(b08(data), mask == 63, refs)
            self.assertEqual(manager.validate(data), [], mask)
            result = manager.assess(data)
            self.assertEqual(result['route_scores']['wilson_majorana'], expected, mask)
            self.assertEqual(result['route_scores']['native_original'], 25)
            self.assertEqual(result['route_scores']['native_corners'], 26)
            self.assertEqual(result['main_only_route_scores']['wilson_majorana'], 0)
        self.assertEqual(expected, 41)

    def test_only_one_new_completed_tenth_yields_exact_40_3(self):
        data = read()
        refs = b08(data)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence']
        synthetic_state(child(data), True, refs)
        synthetic_state(child(data, 1), False, refs)
        self.assertEqual(manager.validate(data), [])
        result = manager.assess(data)
        self.assertEqual(result['route_scores']['wilson_majorana'], Fraction(403, 10))
        self.assertEqual(result['route_scores_rational']['wilson_majorana'],
                         {'numerator': 403, 'denominator': 10})
        text = manager.exact_json(result)
        self.assertIn('"wilson_majorana": 40.3', text)
        self.assertNotIn('40.30000', text)
        self.assertEqual(json.loads(text, parse_float=Fraction), result)
        self.assertEqual(result['refined_milestones']['B08']['nested_refinements']['B08.2']
                         ['route_credit']['wilson_majorana'], Fraction(1, 10))

    def test_incomplete_leaves_are_zero_regardless_of_partial_parent(self):
        for status in ('partial', 'open', 'blocked'):
            data = read()
            child(data)['routes']['wilson_majorana']['status'] = status
            self.assertEqual(manager.assess(data)['route_scores']['wilson_majorana'], Fraction(201, 5))

    def test_invalid_nested_budgets_dependencies_and_review_records(self):
        mutations = [
            lambda x: group(x).__setitem__('credit_divisor', 0),
            lambda x: group(x).__setitem__('credit_divisor', 3),
            lambda x: child(x).__setitem__('credit_units', 2),
            lambda x: child(x).__setitem__('credit_units', True),
            lambda x: child(x).__setitem__('credit_units', 0.1),
            lambda x: child(x).__setitem__('credit_units', Fraction(1, 10)),
            lambda x: child(x).__setitem__('id', 'B08.1'),
            lambda x: child(x, 1).__setitem__('id', 'B08.2.1'),
            lambda x: child(x).__setitem__('depends_on_parts', ['B08.99']),
            lambda x: child(x).__setitem__('depends_on_parts', ['B08.3']),
            lambda x: group(x)['routes']['wilson_majorana'].__setitem__('status', 'complete'),
            lambda x: child(x)['routes']['wilson_majorana'].__setitem__('status', 'complete'),
            lambda x: x.__setitem__('schema_version', 1),
            lambda x: x['scoring_revision'].update(review_status='accepted', review_evidence=[]),
            lambda x: x['scoring_revision'].__setitem__('to_map_version', '1.1.0'),
        ]
        for mutate in mutations:
            data = read()
            # Keep this negative meaningful after any accepted finalization.
            child(data)['routes']['wilson_majorana']['status'] = 'partial'
            child(data)['routes']['wilson_majorana']['closure_evidence'] = []
            mutate(data)
            self.assertTrue(manager.validate(data), mutate)

    def test_full_child_completion_requires_retained_parent_scope(self):
        data = read()
        refs = b08(data)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence']
        for part in group(data)['credit_parts']:
            synthetic_state(part, True, refs)
        self.assertTrue(manager.validate(data))
        synthetic_state(group(data), True, refs)
        self.assertEqual(manager.validate(data), [])
        self.assertEqual(manager.assess(data)['route_scores']['wilson_majorana'], Fraction(202, 5))


if __name__ == '__main__':
    unittest.main(verbosity=2)
