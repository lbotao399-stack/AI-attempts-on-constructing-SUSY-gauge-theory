#!/usr/bin/env python3
"""Regression controls for frozen map 1.1 under the current manager.

Changed statuses below are synthetic bookkeeping fixtures. They assert no
scientific closure and never modify the ledger or its evidence files.
"""
from __future__ import annotations
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('refined_milestone_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)


def ledger():
    return json.loads((HERE / 'history/map_1_1_0/ledger.json').read_text(), parse_float=Fraction)


def parent():
    return json.loads((HERE / 'history/map_1_0_0/ledger.json').read_text(), parse_float=Fraction)


def b08(data):
    return next(item for item in data['milestones'] if item['id'] == 'B08')


class ExactAccounting(unittest.TestCase):
    def test_frozen_original_and_all_route_records(self):
        old, new = parent(), ledger()
        raw = (HERE / 'history/map_1_0_0/ledger.json').read_bytes()
        self.assertEqual(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
                         'e4de9bd123cb27b6aa89fdc5f597a5df0b913d74')
        self.assertEqual(len(old['milestones']), 75)
        self.assertEqual(len(new['milestones']), 75)
        self.assertEqual(new['categories'], old['categories'])
        self.assertEqual(new['evidence'][:len(old['evidence'])], old['evidence'])
        for previous, current in zip(old['milestones'], new['milestones']):
            if previous['id'] == 'B08':
                current = {key: value for key, value in current.items()
                           if key not in {'credit_divisor', 'credit_parts', 'credit_conjunction'}}
            self.assertEqual(current, previous)
        self.assertEqual(sum(len(item['routes']) for item in new['milestones']), 225)

    def test_old_schema_products_are_byte_identical(self):
        old = parent()
        self.assertEqual(manager.validate(old), [])
        for name, text in manager.products(old).items():
            self.assertEqual(text, (HERE / 'history/map_1_0_0' / name).read_text(), name)
        self.assertEqual(manager.assess(old)['route_scores'],
                         {'native_original': 25, 'native_corners': 26, 'wilson_majorana': 40})

    def test_current_exact_score_and_domain_counts(self):
        data = ledger()
        self.assertEqual(manager.validate(data), [])
        result = manager.assess(data)
        self.assertEqual(result['route_scores'],
                         {'native_original': Fraction(25), 'native_corners': Fraction(26),
                          'wilson_majorana': Fraction(201, 5)})
        self.assertEqual(result['milestone_count'], 75)
        self.assertEqual(result['atomic_gate_count'], 79)
        self.assertEqual(result['total_points'], 100)
        self.assertEqual(b08(data)['routes']['wilson_majorana']['status'], 'open')
        self.assertEqual(result['refined_milestones']['B08']['route_credit']['wilson_majorana'], Fraction(1, 5))
        self.assertEqual(result['main_only_route_scores'],
                         {'native_original': 20, 'native_corners': 21, 'wilson_majorana': 0})
        for route in result['status_counts']:
            self.assertEqual(sum(result['status_counts'][route].values()), 75)
            self.assertEqual(sum(result['atomic_status_counts'][route].values()), 79)

    def test_every_subset_and_no_parent_double_count(self):
        template = ledger()
        refs = copy.deepcopy(b08(template)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence'])
        for mask in range(32):
            data = copy.deepcopy(template)
            milestone = b08(data)
            for index, part in enumerate(milestone['credit_parts']):
                state = part['routes']['wilson_majorana']
                state['status'] = 'complete' if mask & (1 << index) else 'open'
                state['closure_evidence'] = refs if state['status'] == 'complete' else []
            milestone['routes']['wilson_majorana']['status'] = 'complete' if mask == 31 else 'open'
            result = manager.assess(data)
            self.assertEqual(result['route_scores']['wilson_majorana'], Fraction(200 + mask.bit_count(), 5))
            self.assertEqual(result['main_only_route_scores']['wilson_majorana'], 0)
            self.assertEqual(result['route_scores']['native_original'], 25)
            self.assertEqual(result['route_scores']['native_corners'], 26)
        self.assertEqual(manager.assess(data)['route_scores']['wilson_majorana'], 41)

    def test_incomplete_parts_always_receive_zero(self):
        for status in ('partial', 'open', 'blocked'):
            data = ledger()
            b08(data)['credit_parts'][0]['routes']['wilson_majorana']['status'] = status
            self.assertEqual(manager.assess(data)['route_scores']['wilson_majorana'], 40)

    def test_exact_decimal_and_json_round_trip(self):
        cases = {Fraction(201, 5): '40.2', Fraction(0): '0', Fraction(1, 5): '0.2',
                 Fraction(1, 40): '0.025', Fraction(-1, 8): '-0.125', Fraction(5, 2): '2.5',
                 Fraction(123456789012345678901, 5): '24691357802469135780.2'}
        for value, expected in cases.items():
            self.assertEqual(manager.exact_decimal(value), expected)
        with self.assertRaises(ValueError):
            manager.exact_decimal(Fraction(1, 3))
        with self.assertRaises(TypeError):
            manager.exact_json({'score': 40.2})
        result = manager.assess(ledger())
        text = manager.exact_json(result)
        self.assertIn('"wilson_majorana": 40.2', text)
        self.assertNotIn('40.200000', text)
        self.assertEqual(json.loads(text, parse_float=Fraction), result)
        self.assertEqual(result['route_scores_rational']['wilson_majorana'],
                         {'numerator': 201, 'denominator': 5})

    def test_invalid_credit_and_review_controls(self):
        mutations = [
            lambda x: b08(x).__setitem__('credit_divisor', 0),
            lambda x: b08(x).__setitem__('credit_divisor', 3),
            lambda x: b08(x)['credit_parts'][0].__setitem__('credit_units', Fraction(1, 5)),
            lambda x: b08(x)['credit_parts'][0].__setitem__('credit_units', 2),
            lambda x: b08(x)['credit_parts'][1].__setitem__('id', 'B08.1'),
            lambda x: x.__setitem__('schema_version', 1),
            lambda x: b08(x)['credit_parts'][0]['routes']['wilson_majorana'].__setitem__('closure_evidence', []),
            lambda x: b08(x)['credit_parts'][0].__setitem__('depends_on_parts', ['B08.2']),
            lambda x: b08(x)['routes']['wilson_majorana'].__setitem__('status', 'complete'),
            lambda x: x['scoring_revision'].update(review_status='accepted', review_evidence=[]),
        ]
        for mutate in mutations:
            data = ledger()
            mutate(data)
            self.assertTrue(manager.validate(data), mutate)


if __name__ == '__main__':
    unittest.main(verbosity=2)
