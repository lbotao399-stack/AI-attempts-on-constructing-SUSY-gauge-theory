"""Exercise November priority and the reviewed fractional assessment together.

These are integration tests of metadata preservation and validation. They do
not certify any scientific theorem or assign a milestone award.
"""
from __future__ import annotations

import copy
from fractions import Fraction
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location('coordination_priority_fractional', HERE / 'manage.py')
manage = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(manage)


class PriorityFractionalIntegration(unittest.TestCase):
    def setUp(self):
        self.project = json.loads((HERE / 'project.json').read_text())
        self.raw = (HERE / 'assessment.json').read_bytes()
        self.assessment = json.loads(self.raw, parse_float=Fraction)
        self.tasks = json.loads((HERE / 'tasks.json').read_text())

    def validate(self):
        manage.validate(self.project, self.assessment, self.tasks, self.raw, published=True)

    def test_priority_and_exact_reviewed_score_coexist_in_generated_hub(self):
        self.validate()
        text = manage.render(self.project, self.assessment, self.tasks)
        self.assertEqual(text, (HERE.parent / 'COORDINATION.md').read_text())
        exact = self.assessment['route_scores_rational']['wilson_majorana']
        score = Fraction(exact['numerator'], exact['denominator'])
        self.assertEqual(self.assessment['route_scores']['wilson_majorana'], score)
        self.assertIn(manage.score_text(score) + '/100', text)
        self.assertEqual(manage.score_text(Fraction(1012, 25)), '40.48')
        self.assertIn(str(self.assessment['atomic_gate_count']) + ' atomic gates', text)
        self.assertLess(text.index('## Current construction priority'), text.index('## Baseline and evidence'))
        for lane in self.project['research_priority']['workstreams']:
            self.assertIn(lane['title'], text)
            self.assertIn(lane['next_result'], text)
        self.assertIn('Native original [ARCHIVED]', text)
        self.assertIn('Native four-corner [ARCHIVED]', text)
        self.assertIn('Wilson–Majorana [ACTIVE CORE]', text)

    def test_priority_validation_rejects_empty_workstream_and_invalid_issue(self):
        original = copy.deepcopy(self.project['research_priority'])
        for replacement in ([], 'six workstreams'):
            with self.subTest(workstreams=replacement):
                self.project['research_priority'] = copy.deepcopy(original)
                self.project['research_priority']['workstreams'] = replacement
                with self.assertRaisesRegex(manage.Invalid, 'research_priority.workstreams'):
                    self.validate()
        for invalid_issue in (0, True, '150'):
            with self.subTest(issue=invalid_issue):
                self.project['research_priority'] = copy.deepcopy(original)
                self.project['research_priority']['workstreams'][0]['issues'] = [invalid_issue]
                with self.assertRaisesRegex(manage.Invalid, 'research workstream issue'):
                    self.validate()

    def test_priority_validation_rejects_malformed_date_and_escaping_note(self):
        original = copy.deepcopy(self.project['research_priority'])
        for field, value, pattern in (
            ('date', '2026-13-02', 'research_priority.date'),
            ('note_path', '../outside.md', 'repository-relative path'),
        ):
            with self.subTest(field=field):
                self.project['research_priority'] = copy.deepcopy(original)
                self.project['research_priority'][field] = value
                with self.assertRaisesRegex(manage.Invalid, pattern):
                    self.validate()

    def test_current_priority_cannot_hide_an_assessment_pin_mismatch(self):
        self.project['milestone_source']['assessment_blob'] = '0' * 40
        with self.assertRaisesRegex(manage.Invalid, 'pinned source Git blob'):
            self.validate()


if __name__ == '__main__':
    unittest.main()
