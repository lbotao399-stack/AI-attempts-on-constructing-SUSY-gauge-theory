#!/usr/bin/env python3
"""Unequal nested-credit controls. Synthetic closures assert no physics."""
from __future__ import annotations
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('absolute_anchor_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manager)


def read(path='ledger.json'):
    return json.loads((HERE / path).read_text(), parse_float=Fraction)


def b08(data):
    return next(m for m in data['milestones'] if m['id'] == 'B08')


def condition(data):
    return b08(data)['credit_parts'][1]['credit_parts'][1]


def anchor(data):
    return condition(data)['credit_parts'][0]


def residual(data):
    return condition(data)['credit_parts'][1]


def synthetic_state(record, complete, refs):
    state = record['routes']['wilson_majorana']
    state['status'] = 'complete' if complete else 'partial'
    state['closure_evidence'] = copy.deepcopy(refs) if complete else []
    state['hypothesis_checks'] = ['Synthetic accounting fixture; no scientific assertion.']
    state['remaining_condition'] = '' if complete else 'Synthetic incomplete obligation.'


def align_groups(record, refs):
    if 'credit_parts' not in record:
        return
    for child in record['credit_parts']:
        align_groups(child, refs)
    synthetic_state(record, all(c['routes']['wilson_majorana']['status'] == 'complete'
                                for c in record['credit_parts']), refs)


class AbsoluteAnchorAccounting(unittest.TestCase):
    def test_all_prior_scientific_records_and_evidence_are_retained(self):
        old = read('history/map_1_2_0/ledger.json')
        current = read()
        raw = (HERE / 'history/map_1_2_0/ledger.json').read_bytes()
        self.assertEqual(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
                         '6c82c249e379c9e29f08b926dbdea348078cf593')
        self.assertEqual(len(old['evidence']), 700)
        self.assertEqual(current['evidence'][:700], old['evidence'])
        for key in ('categories', 'routes', 'completion_target', 'scoring', 'priority_queue',
                    'assessed_main', 'assessed_main_tree', 'main_evidence_commits', 'unscored_guardrails'):
            self.assertEqual(current[key], old[key], key)
        for before, after in zip(old['milestones'], current['milestones']):
            after = copy.deepcopy(after)
            if before['id'] == 'B08':
                group = after['credit_parts'][1]['credit_parts'][1]
                for key in ('credit_parts', 'credit_divisor', 'credit_conjunction'):
                    group.pop(key)
                def restore_evidence(old_record, new_record):
                    count = len(old_record.get('evidence', []))
                    self.assertEqual(new_record.get('evidence', [])[:count], old_record.get('evidence', []))
                    if 'evidence' in old_record:
                        new_record['evidence'] = old_record['evidence']
                    for a, b in zip(old_record.get('credit_parts', []), new_record.get('credit_parts', [])):
                        restore_evidence(a, b)
                restore_evidence(before, after)
            self.assertEqual(after, before, before['id'])
        self.assertEqual(len(current['milestones']), 75)
        self.assertEqual(sum(len(m['routes']) for m in current['milestones']), 225)
        self.assertEqual(current['scoring_revision_history'][:-1], old['scoring_revision_history'])
        self.assertEqual(current['scoring_revision_history'][-1], old['scoring_revision'])

    def test_three_previous_maps_render_byte_for_byte(self):
        for version in ('map_1_0_0', 'map_1_1_0', 'map_1_2_0'):
            prefix = 'history/' + version + '/'
            old = read(prefix + 'ledger.json')
            self.assertEqual(manager.validate(old), [], version)
            for name, text in manager.products(old).items():
                self.assertEqual(text, (HERE / prefix / name).read_text(), (version, name))

    def test_exact_baseline_counts_and_pending_or_accepted_increment(self):
        data = read()
        self.assertEqual(manager.validate(data), [])
        result = manager.assess(data)
        expected = Fraction(403, 10)
        if anchor(data)['routes']['wilson_majorana']['status'] == 'complete':
            expected += Fraction(1, 50)
        self.assertEqual(result['route_scores'], {'native_original': 25, 'native_corners': 26,
                                                  'wilson_majorana': expected})
        self.assertEqual(result['atomic_gate_count'], 81)
        self.assertEqual(result['milestone_count'], 75)
        self.assertEqual(result['total_points'], 100)
        self.assertEqual(result['main_only_route_scores'], {'native_original': 20, 'native_corners': 21,
                                                            'wilson_majorana': 0})
        self.assertEqual(b08(data)['routes']['wilson_majorana']['status'], 'open')
        self.assertEqual(condition(data)['routes']['wilson_majorana']['status'], 'partial')
        self.assertEqual(residual(data)['routes']['wilson_majorana']['status'], 'partial')
        self.assertEqual(data['scoring_revision']['no_new_proof_route_scores_rational'], {
            'native_original': {'numerator': 25, 'denominator': 1},
            'native_corners': {'numerator': 26, 'denominator': 1},
            'wilson_majorana': {'numerator': 403, 'denominator': 10}})

    def test_all_128_subsets_of_unequal_leaves_without_double_credit(self):
        template = read()
        refs = b08(template)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence']
        for mask in range(128):
            data = copy.deepcopy(template)
            leaves = manager.atomic_entries(b08(data))
            self.assertEqual([weight for _, weight in leaves],
                             [Fraction(1, 5), Fraction(1, 10), Fraction(1, 50), Fraction(4, 50),
                              Fraction(1, 5), Fraction(1, 5), Fraction(1, 5)])
            expected = Fraction(40)
            for index, (record, weight) in enumerate(leaves):
                complete = bool(mask & (1 << index))
                synthetic_state(record, complete, refs)
                if complete:
                    expected += weight
            align_groups(b08(data), refs)
            self.assertEqual(manager.validate(data), [], mask)
            result = manager.assess(data)
            self.assertEqual(result['route_scores']['wilson_majorana'], expected, mask)
            self.assertEqual(result['route_scores']['native_original'], 25)
            self.assertEqual(result['route_scores']['native_corners'], 26)
        self.assertEqual(expected, 41)

    def test_one_completed_anchor_has_exact_decimal_and_rational_metadata(self):
        data = read()
        refs = b08(data)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence']
        synthetic_state(anchor(data), True, refs)
        synthetic_state(residual(data), False, refs)
        self.assertEqual(manager.validate(data), [])
        result = manager.assess(data)
        self.assertEqual(result['route_scores']['wilson_majorana'], Fraction(1008, 25))
        self.assertEqual(result['headline_score_rational'], {'numerator': 1008, 'denominator': 25})
        self.assertEqual(result['refined_milestones']['B08']['nested_refinements']['B08.2.2']
                         ['route_credit']['wilson_majorana'], Fraction(1, 50))
        text = manager.exact_json(result)
        self.assertIn('"wilson_majorana": 40.32', text)
        self.assertNotIn('40.320000', text)
        self.assertEqual(json.loads(text, parse_float=Fraction), result)

    def test_each_incomplete_status_earns_zero(self):
        for status in ('partial', 'open', 'blocked'):
            data = read()
            for leaf in (anchor(data), residual(data)):
                leaf['routes']['wilson_majorana']['status'] = status
            self.assertEqual(manager.assess(data)['route_scores']['wilson_majorana'], Fraction(403, 10))

    def test_invalid_local_budgets_cycles_closures_and_reviews_are_rejected(self):
        mutations = [
            lambda d: condition(d).__setitem__('credit_divisor', 25),
            lambda d: condition(d).__setitem__('credit_divisor', 3),
            lambda d: anchor(d).__setitem__('credit_units', True),
            lambda d: anchor(d).__setitem__('credit_units', 0),
            lambda d: residual(d).__setitem__('credit_units', 5),
            lambda d: anchor(d).__setitem__('depends_on_parts', ['B08.2']),
            lambda d: anchor(d).__setitem__('depends_on_parts', ['B08.99']),
            lambda d: condition(d)['routes']['wilson_majorana'].__setitem__('status', 'complete'),
            lambda d: anchor(d)['routes']['wilson_majorana'].update(status='complete', closure_evidence=[]),
            lambda d: d['scoring_revision'].update(review_status='accepted', review_evidence=[]),
            lambda d: d['scoring_revision'].__setitem__('from_map_version', '1.0.0'),
            lambda d: d['scoring_revision'].__setitem__('to_map_version', '1.2.0'),
        ]
        for mutate in mutations:
            data = read()
            mutate(data)
            self.assertTrue(manager.validate(data), mutate)

    def test_both_leaf_closures_require_the_unchanged_parent(self):
        data = read()
        refs = b08(data)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence']
        synthetic_state(anchor(data), True, refs)
        synthetic_state(residual(data), True, refs)
        self.assertTrue(manager.validate(data))
        synthetic_state(condition(data), True, refs)
        self.assertTrue(manager.validate(data))
        synthetic_state(b08(data)['credit_parts'][1], True, refs)
        self.assertEqual(manager.validate(data), [])
        self.assertEqual(manager.assess(data)['route_scores']['wilson_majorana'], Fraction(202, 5))


if __name__ == '__main__':
    unittest.main(verbosity=2)
