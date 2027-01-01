"""Map 1.7 regression: immutable historical grades, one delta, independent provider.
Fixtures carry no scientific proof or authority to change a score.
"""
import copy
import json
import runpy
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
M = runpy.run_path(str(HERE / 'manage.py'))
C = runpy.run_path(str(ROOT / 'coordination/manage.py'))


def read(path):
    return json.loads(path.read_bytes(), parse_float=Fraction)


def old_ledger():
    return read(HERE / 'history/map_1_7_0/ledger.json')


def leaf_state(ledger, ident, route):
    return next(leaf['routes'][route] for item in ledger['milestones']
                for leaf, _ in M['atomic_entries'](item) if leaf['id'] == ident)


def with_grade(data, ident, route, value, reviewer='GPT-6', author='Claude Opus'):
    result = copy.deepcopy(data)
    source = next(s for s in data['evidence'] if s['kind'] == 'scope_review')
    leaf_state(result, ident, route).update(
        grade=value, grade_basis='Synthetic fixture; no scientific claim.',
        grade_review=dict(reviewer='Synthetic review fixture',
                          reviewer_family=reviewer, author_family=author,
                          evidence=[dict(source=source['id'], sections='Synthetic',
                                         scope='Test only; no scope assertion.')]))
    return result


class FrozenGradeReview(unittest.TestCase):
    def test_81_exact_reassessments(self):
        data = old_ledger()
        initial = M['assess'](data)
        routes = set(initial['route_scores'])
        C['validate_graded_assessment'](initial, routes)
        count = unchanged = 0
        original = {leaf['id']:leaf for item in read(HERE / 'history/map_1_6_0/ledger.json')['milestones']
                    for leaf, _ in M['atomic_entries'](item)}
        for item in data['milestones']:
            for leaf, weight in M['atomic_entries'](item):
                for route, state in leaf['routes'].items():
                    if route not in ('wilson_majorana', 'adjoint_overlap'):
                        continue
                    grade = M['grade_of'](state) + Fraction(1, 4)
                    if state['status'] == 'complete' or grade not in M['ALLOWED_GRADES'][state['status']]:
                        continue
                    amended = M['assess'](with_grade(data, leaf['id'], route, grade))
                    self.assertEqual(amended['route_scores'][route],
                                     initial['route_scores'][route] + weight / 4)
                    rows = [x for x in amended['graded_status_reassessments']
                            if x['route'] == route and x['atom'] == leaf['id']]
                    self.assertEqual(len(rows), 1)
                    self.assertIn('grade_review', rows[0])
                    C['validate_graded_assessment'](amended, routes)
                    count += 1
                    unchanged += original[leaf['id']]['routes'][route]['status'] == state['status']
        self.assertEqual((count, unchanged), (81, 13))

    def test_provider_aliases_and_incomplete_identity(self):
        for api in (M, C):
            distinct = api['distinct_grade_families']
            for names in [('GPT-5.5','GPT-6'), ('ChatGPT Pro','OpenAI Codex'),
                          ('Claude 4','Claude Opus 5'), ('Gemini 2','Google Gemini 3'),
                          ('GPT Claude','GPT'), ('Unknown new model','Claude')]:
                self.assertFalse(distinct(*names), names)
            self.assertTrue(distinct('GPT-6', 'Anthropic Claude'))
            self.assertTrue(distinct('Google Gemini', 'OpenAI GPT-6'))

    def test_copied_review_mutations_fail(self):
        data = old_ledger()
        amended = M['assess'](with_grade(data, 'C14', 'wilson_majorana', Fraction(3,4)))
        routes = set(amended['route_scores'])
        C['validate_graded_assessment'](amended,routes)
        def row(a):
            return next(x for x in a['graded_status_reassessments']
                        if x['route']=='wilson_majorana' and x['atom']=='C14')
        mutations = [
            lambda a: row(a)['grade_review'].update(author_family='OpenAI GPT-5.5'),
            lambda a: row(a)['grade_review'].update(author_family='unknown'),
            lambda a: row(a).pop('grade_review'),
            lambda a: row(a).update(weight=row(a)['weight']+1),
            lambda a: row(a).update(previous_main_only=not row(a)['previous_main_only']),
            lambda a: row(a)['grade_review'].update(scope_review='bad pin'),
            lambda a: a['graded_status_reassessments'].append(copy.deepcopy(row(a))),
        ]
        for mutate in mutations:
            altered=copy.deepcopy(amended)
            mutate(altered)
            with self.assertRaises(C['Invalid']):
                C['validate_graded_assessment'](altered,routes)
        bad = with_grade(data,'C14','wilson_majorana',Fraction(3,4),'GPT-6','GPT-5.5')
        self.assertTrue(any('different model family' in msg for msg in M['validate_graded'](bad)))

    def test_current_assessment_and_coordination_remain_exact(self):
        current = M['assess'](read(HERE / 'ledger.json'))
        self.assertEqual(M['exact_json'](current)+'\n',(HERE/'assessment.json').read_text())
        view = C['render'](read(ROOT/'coordination/project.json'),
                           read(ROOT/'coordination/assessment.json'),
                           read(ROOT/'coordination/tasks.json'))
        self.assertEqual(view,(ROOT/'COORDINATION.md').read_text())


if __name__ == '__main__':
    unittest.main()
