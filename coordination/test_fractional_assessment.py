"""Compatibility checks for copied exact-rational milestone assessments.

The schema-2 inputs are synthetic metadata fixtures, not published evidence.
No source pin, task registry, ownership or scientific credit is changed.
"""
from __future__ import annotations
import copy
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FIXTURE = HERE / 'test_fixtures/map_1_0_0'
SPEC = importlib.util.spec_from_file_location('coordination_exact_scores', HERE / 'manage.py')
manage = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manage)


def old_inputs():
    raw = (FIXTURE / 'assessment.json').read_bytes()
    return (json.loads((FIXTURE / 'project.json').read_text()),
            json.loads(raw), json.loads((FIXTURE / 'tasks.json').read_text()), raw)


def fixture_bytes(assessment):
    # These two exact decimal tokens are independently specified expectations.
    text = json.dumps(assessment, ensure_ascii=False, indent=2, default=str)
    return (text.replace('"201/5"', '40.2').replace('"41/5"', '8.2')
            .replace('"403/10"', '40.3').replace('"83/10"', '8.3') + '\n').encode()


def repin_fixture(project, assessment):
    raw = fixture_bytes(assessment)
    project['milestone_source']['assessment_blob'] = manage.git_blob_sha(raw)
    return raw


def refined_inputs():
    project, assessment, tasks, _ = old_inputs()
    previous_scores = copy.deepcopy(assessment['route_scores'])
    assessment['schema_version'] = 2
    assessment['map_version'] = '1.1.0'
    assessment['atomic_gate_count'] = 79
    assessment['assessment_state'] = 'proposed'
    assessment['route_scores']['wilson_majorana'] = Fraction(201, 5)
    assessment['headline_score'] = Fraction(201, 5)
    assessment['cross_route_coverage'] = Fraction(201, 5)
    for category in assessment['categories']:
        category['atomic_gate_count'] = category['count'] + (4 if category['id'] == 'B' else 0)
        if category['id'] == 'B':
            category['scores']['wilson_majorana'] = Fraction(41, 5)
    assessment['route_scores_rational'] = {
        route: {'numerator': Fraction(value).numerator, 'denominator': Fraction(value).denominator}
        for route, value in assessment['route_scores'].items()
    }
    assessment['headline_score_rational'] = {'numerator': 201, 'denominator': 5}
    assessment['scoring_revision'] = {
        'from_map_version': '1.0.0', 'original_route_scores': previous_scores,
        'original_assessment_path': 'history/map_1_0_0/assessment.json',
        'revised_accounting_baseline_rational': copy.deepcopy(assessment['route_scores_rational']),
        'accounting_change_reason': 'The initial 40.2 is revised accounting for existing finite-regulator proof; new mathematical credit is zero.',
    }
    raw = repin_fixture(project, assessment)
    return project, assessment, tasks, raw


def successive_inputs():
    project, assessment, tasks, _ = refined_inputs()
    previous = copy.deepcopy(assessment['route_scores_rational'])
    assessment['map_version'] = '1.2.0'
    assessment['atomic_gate_count'] = 80
    assessment['assessment_state'] = 'reviewed'
    assessment['route_scores']['wilson_majorana'] = Fraction(403, 10)
    assessment['route_scores_rational']['wilson_majorana'] = {'numerator': 403, 'denominator': 10}
    assessment['headline_score'] = assessment['cross_route_coverage'] = Fraction(403, 10)
    assessment['headline_score_rational'] = {'numerator': 403, 'denominator': 10}
    category = next(c for c in assessment['categories'] if c['id'] == 'B')
    category['atomic_gate_count'] += 1
    category['scores']['wilson_majorana'] = Fraction(83, 10)
    assessment['scoring_revision'].update({
        'original_map_version': '1.0.0', 'from_map_version': '1.1.0',
        'previous_assessment_path': 'history/map_1_1_0/assessment.json',
        'previous_route_scores_rational': previous,
        'no_new_proof_route_scores_rational': copy.deepcopy(previous),
        'new_mathematical_score_increment_rational': {
            route: {'numerator': int(route == 'wilson_majorana'),
                    'denominator': 10 if route == 'wilson_majorana' else 1}
            for route in previous
        },
        'accounting_change_reason': 'Old evidence remains 40.2; the new reviewed theorem earns 1/10.',
    })
    raw = repin_fixture(project, assessment)
    return project, assessment, tasks, raw


class CopiedFractionalAssessment(unittest.TestCase):
    def test_original_pinned_render_is_byte_identical(self):
        project, assessment, tasks, raw = old_inputs()
        manage.validate(project, assessment, tasks, raw, published=True)
        self.assertEqual(manage.render(project, assessment, tasks).encode(),
                         (FIXTURE / 'COORDINATION.md').read_bytes())
        self.assertEqual(manage.git_blob_sha(raw), 'e28fe3f28260cc4fa3f0dbc7969bb96ac854e729')

    def test_exact_decimal_scores_and_retrospective_note(self):
        project, assessment, tasks, raw = refined_inputs()
        manage.validate(project, assessment, tasks, raw, published=True)
        text = manage.render(project, assessment, tasks)
        self.assertIn('40.2/100', text)
        self.assertIn('79 atomic gates', text)
        self.assertIn('Wilson–Majorana 40', text)
        self.assertIn('retrospective accounting', text)
        self.assertIn('not new mathematical credit', text)
        self.assertNotIn('201/5/100', text)
        self.assertNotIn('40.200000', text)
        self.assertEqual(assessment['route_scores']['native_original'], 25)
        self.assertEqual(assessment['route_scores']['native_corners'], 26)

    def test_read_inputs_keeps_decimal_as_fraction(self):
        project, assessment, tasks, raw = refined_inputs()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            folder = root / 'coordination'
            folder.mkdir()
            (folder / 'project.json').write_text(json.dumps(project))
            (folder / 'assessment.json').write_bytes(raw)
            (folder / 'tasks.json').write_text(json.dumps(tasks))
            loaded = manage.read_inputs(root)
            self.assertIsInstance(loaded[1]['route_scores']['wilson_majorana'], Fraction)
            self.assertEqual(loaded[1]['route_scores']['wilson_majorana'], Fraction(201, 5))
            manage.validate(*loaded, published=True)

    def test_float_boolean_and_nonterminating_scores_rejected(self):
        for value in (40.2, True, False, Fraction(1, 3)):
            with self.assertRaises(manage.Invalid):
                manage.score_text(value)
        with self.assertRaises(manage.Invalid):
            manage.score(Fraction(-1, 5), 'negative fixture', 100)
        self.assertEqual(manage.score_text(40), '40')
        self.assertEqual(manage.score_text(Fraction(201, 5)), '40.2')
        self.assertEqual(manage.score_text(Fraction(1, 40)), '0.025')

    def test_mismatched_rational_and_atomic_metadata_rejected(self):
        mutations = [
            lambda a: a['route_scores_rational']['wilson_majorana'].__setitem__('numerator', 202),
            lambda a: a['headline_score_rational'].__setitem__('denominator', 10),
            lambda a: a.__setitem__('atomic_gate_count', 80),
            lambda a: next(c for c in a['categories'] if c['id'] == 'B')['scores'].__setitem__('wilson_majorana', 8),
            lambda a: a['scoring_revision']['revised_accounting_baseline_rational']['wilson_majorana'].__setitem__('denominator', True),
        ]
        for mutate in mutations:
            project, assessment, tasks, _ = refined_inputs()
            mutate(assessment)
            raw = repin_fixture(project, assessment)
            with self.assertRaises(manage.Invalid):
                manage.validate(project, assessment, tasks, raw, published=True)

    def test_copied_blob_and_decoded_object_mismatch_rejected(self):
        project, assessment, tasks, raw = refined_inputs()
        with self.assertRaisesRegex(manage.Invalid, 'pinned source Git blob'):
            manage.validate(project, assessment, tasks, raw + b' ', published=True)
        assessment['route_scores']['wilson_majorana'] = 41
        with self.assertRaisesRegex(manage.Invalid, 'copied source bytes'):
            manage.validate(project, assessment, tasks, raw, published=True)

    def test_successive_map_distinguishes_original_previous_and_new_credit(self):
        project, assessment, tasks, raw = successive_inputs()
        manage.validate(project, assessment, tasks, raw, published=True)
        text = manage.render(project, assessment, tasks)
        self.assertIn('40.3/100', text)
        self.assertIn('80 atomic gates', text)
        self.assertIn('Original map 1.0.0 route scores: Native original 25; Native four-corner 26; Wilson–Majorana 40.', text)
        self.assertIn('Previous map 1.1.0 route scores: Native original 25; Native four-corner 26; Wilson–Majorana 40.2.', text)
        self.assertIn('Applying map 1.2.0 to the old evidence gives Native original 25; Native four-corner 26; Wilson–Majorana 40.2.', text)
        self.assertIn('Historical accounting increase for this revision: Native original 0; Native four-corner 0; Wilson–Majorana 0.', text)
        self.assertIn('Historical mathematical increase accepted with this refinement: Native original 0; Native four-corner 0; Wilson–Majorana 0.1.', text)
        self.assertNotIn('Original map 1.1.0 route scores', text)

    def test_successive_metadata_missing_or_inconsistent_is_rejected(self):
        for mutate in (
            lambda a: a['scoring_revision'].pop('original_map_version'),
            lambda a: a['scoring_revision'].pop('new_mathematical_score_increment_rational'),
            lambda a: a['scoring_revision']['new_mathematical_score_increment_rational']['wilson_majorana'].__setitem__('numerator', 0),
            lambda a: a['scoring_revision']['previous_route_scores_rational'].pop('native_original'),
        ):
            project, assessment, tasks, _ = successive_inputs()
            mutate(assessment)
            raw = repin_fixture(project, assessment)
            with self.assertRaises(manage.Invalid):
                manage.validate(project, assessment, tasks, raw, published=True)


if __name__ == '__main__':
    unittest.main(verbosity=2)
