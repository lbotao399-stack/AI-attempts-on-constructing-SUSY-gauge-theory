#!/usr/bin/env python3
"""Map1.4 accounting and preservation controls; synthetic closures assert no physics.

The tests do not modify a ledger. Hypothetical status changes exercise
arithmetic and rejection rules, not the truth of an endpoint theorem.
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
ROOT = HERE.parents[1]
SPEC = importlib.util.spec_from_file_location('tuning_milestone_manager', HERE / 'manage.py')
manager = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manager)
CSPEC = importlib.util.spec_from_file_location('tuning_coordination_manager', ROOT / 'coordination/manage.py')
coordination = importlib.util.module_from_spec(CSPEC)
CSPEC.loader.exec_module(coordination)


def read(relative='history/map_1_4_0/ledger.json'):
    return json.loads((HERE / relative).read_text(), parse_float=Fraction)


def group(data):
    return next(m for m in data['milestones'] if m['id'] == 'B08')['credit_parts'][2]


def revision_anchor(data):
    return next(item for item in data['assessment_updates']
                if item['commit'] == data['scoring_revision']['accepted_revision_commit'])


def synthetic_status(record, complete, refs):
    state = record['routes']['wilson_majorana']
    state.update(status='complete' if complete else 'partial',
                 closure_evidence=copy.deepcopy(refs) if complete else [],
                 closure_note='Synthetic bookkeeping fixture; no scientific assertion.',
                 hypothesis_checks=['Synthetic closure used only to test exact accounting.'],
                 remaining_condition='' if complete else 'Synthetic unfinished obligation.',
                 next_action='No real scientific status is changed by this fixture.')


def set_synthetic_baseline(data, award):
    revision = data['scoring_revision']
    for name in ('no_new_proof_route_scores_rational', 'revised_accounting_baseline_rational'):
        revision[name]['wilson_majorana'] = manager.rational_record(Fraction(202, 5) + award)
    revision['accounting_only_score_increment_rational']['wilson_majorana'] = manager.rational_record(award)
    anchor = revision_anchor(data)
    anchor['accounting_only_point_deltas_rational']['wilson_majorana'] = manager.rational_record(award)
    anchor['completed_route_atoms'] = ['wilson_majorana:' + child['id']
                                     for child in group(data)['credit_parts']
                                     if child['routes']['wilson_majorana']['status'] == 'complete']
    revision['baseline_completed_route_atoms'] = sorted(
        route + ':' + atom['id'] for milestone in data['milestones']
        for atom, _ in manager.atomic_entries(milestone) for route in atom['routes']
        if atom['routes'][route]['status'] == 'complete')


class TuningRefinementAccounting(unittest.TestCase):
    def test_every_original_record_and_prior_credit_is_preserved(self):
        old, current = read('history/map_1_3_0/ledger.json'), read()
        raw = (HERE / 'history/map_1_3_0/ledger.json').read_bytes()
        self.assertEqual(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
                         '4a0f975695c375749f5ec003b4810b16af37dee8')
        for field in ('categories', 'routes', 'completion_target', 'scoring', 'priority_queue',
                      'assessed_main', 'assessed_main_tree', 'main_evidence_commits', 'unscored_guardrails'):
            self.assertEqual(current[field], old[field], field)
        self.assertEqual(current['evidence'][:len(old['evidence'])], old['evidence'])
        self.assertEqual(current['assessment_updates'][:-1], old['assessment_updates'])
        self.assertEqual(current['scoring_revision_history'][:-1], old['scoring_revision_history'])
        self.assertEqual(current['scoring_revision_history'][-1], old['scoring_revision'])
        for before, after in zip(old['milestones'], current['milestones']):
            restored = copy.deepcopy(after)
            if before['id'] == 'B08':
                record = restored['credit_parts'][2]
                for key in ('credit_divisor', 'credit_parts', 'credit_conjunction', 'common_witness_rule'):
                    record.pop(key)
            self.assertEqual(restored, before, before['id'])

    def test_four_historical_archives_and_prior_rendering_are_preserved(self):
        previous_spec = importlib.util.spec_from_file_location(
            'tuning_previous_map_manager', HERE / 'history/map_1_3_0/manage.py')
        previous = importlib.util.module_from_spec(previous_spec)
        previous_spec.loader.exec_module(previous)
        for version in ('map_1_0_0', 'map_1_1_0', 'map_1_2_0', 'map_1_3_0'):
            prefix = 'history/' + version + '/'
            data = read(prefix + 'ledger.json')
            archived_spec = importlib.util.spec_from_file_location(
                'tuning_archived_' + version, HERE / prefix / 'manage.py')
            archived = importlib.util.module_from_spec(archived_spec)
            archived_spec.loader.exec_module(archived)
            self.assertEqual(archived.validate(data), [], version)
            for name, content in archived.products(data).items():
                self.assertEqual(content, (HERE / prefix / name).read_text(), (version, name))
            self.assertEqual(manager.validate(data), [], version)
            self.assertEqual(manager.products(data), previous.products(data), version)

    def test_exact_old_evidence_baseline_and_accounting_only_delta(self):
        data = read()
        self.assertEqual(manager.validate(data), [])
        result = manager.assess(data)
        self.assertEqual(result['route_scores'], {'native_original': 25, 'native_corners': 26,
                                                 'wilson_majorana': Fraction(2021, 50)})
        self.assertEqual((result['milestone_count'], result['atomic_gate_count'], result['total_points']),
                         (75, 85, 100))
        self.assertEqual(result['headline_score_rational'], {'numerator': 2021, 'denominator': 50})
        self.assertEqual(group(data)['credit_divisor'], 100)
        self.assertEqual([weight for _, weight in manager.atomic_entries(group(data))],
                         [Fraction(1, 100), Fraction(1, 100), Fraction(5, 100),
                          Fraction(5, 100), Fraction(8, 100)])
        self.assertEqual(group(data)['routes']['wilson_majorana']['status'], 'partial')
        self.assertEqual(result['assessment_updates'], [])
        revision = data['scoring_revision']
        self.assertEqual(revision['accounting_only_score_increment_rational']['wilson_majorana'],
                         {'numerator': 1, 'denominator': 50})
        self.assertTrue(all(value == {'numerator': 0, 'denominator': 1}
                            for value in revision['new_mathematical_score_increment_rational'].values()))
        self.assertIn('40.42', manager.exact_json(result))
        self.assertNotIn('40.419999', manager.exact_json(result))

    def test_all_32_scientific_leaf_subsets_and_no_parent_double_credit(self):
        template = read()
        refs = group(template)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence']
        for mask in range(32):
            data = copy.deepcopy(template)
            award = Fraction(0)
            for index, (child, weight) in enumerate(manager.atomic_entries(group(data))):
                complete = bool(mask & (1 << index))
                synthetic_status(child, complete, refs)
                if complete:
                    award += weight
            synthetic_status(group(data), mask == 31, refs)
            set_synthetic_baseline(data, award)
            self.assertEqual(manager.validate(data), [], mask)
            result = manager.assess(data)
            self.assertEqual(result['route_scores']['wilson_majorana'], Fraction(202, 5) + award, mask)
            self.assertEqual(result['route_scores']['native_original'], 25)
            self.assertEqual(result['route_scores']['native_corners'], 26)
        self.assertEqual(Fraction(202, 5) + award, Fraction(203, 5))

    def test_reject_wrong_divisor_dual_anchor_and_missing_anchor(self):
        data = read()
        group(data)['credit_divisor'] = 20
        self.assertTrue(any('unchanged parent weight' in error for error in manager.validate(data)))
        data = read()
        data['scoring_revision']['accepted_proof_commit'] = data['scoring_revision']['accepted_revision_commit']
        self.assertTrue(manager.validate(data))
        data = read()
        data['scoring_revision'].pop('accepted_revision_commit')
        self.assertTrue(any('anchor' in error for error in manager.validate(data)))

    def test_reject_accounting_as_new_proof_and_inconsistent_baseline(self):
        data = read()
        data['scoring_revision']['new_mathematical_score_increment_rational']['wilson_majorana'] = \
            {'numerator': 1, 'denominator': 100}
        revision_anchor(data)['route_point_deltas_rational']['wilson_majorana'] = \
            {'numerator': 1, 'denominator': 100}
        self.assertTrue(any('must not claim a new proof' in error for error in manager.validate(data)))
        data = read()
        data['scoring_revision']['accounting_only_score_increment_rational']['wilson_majorana'] = \
            {'numerator': 3, 'denominator': 100}
        self.assertTrue(any('baseline' in error or 'delta' in error for error in manager.validate(data)))

    def test_reject_repeat_credit_in_both_ledger_and_copied_snapshot(self):
        data = read()
        zeros = {route: manager.rational_record(0) for route in ('native_original', 'native_corners', 'wilson_majorana')}
        update = {'commit': '1f014a7797c1b7c8b9208652b4343c710bf8ae8f',
                  'previous_assessment': data['scoring_revision']['accepted_revision_commit'],
                  'change_type': 'synthetic invalid repeated credit; no physical assertion',
                  'route_point_deltas_rational': {**zeros, 'wilson_majorana': manager.rational_record(Fraction(1, 100))},
                  'accounting_only_point_deltas_rational': zeros,
                  'completed_route_atoms': ['wilson_majorana:B08.3.1']}
        data['assessment_updates'].append(update)
        self.assertTrue(any('previously counted atomic gate' in error for error in manager.validate(data)))
        snapshot = manager.assess(read())
        snapshot['assessment_updates'] = [update]
        with self.assertRaisesRegex(coordination.Invalid, 'duplicate completed atomic gate'):
            coordination.post_revision_deltas(snapshot, set(zeros),
                                              {item['id'] for item in read()['milestones']})


if __name__ == '__main__':
    unittest.main(verbosity=2)
