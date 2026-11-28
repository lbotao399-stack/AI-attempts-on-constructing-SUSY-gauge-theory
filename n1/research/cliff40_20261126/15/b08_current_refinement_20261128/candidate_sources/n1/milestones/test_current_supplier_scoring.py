#!/usr/bin/env python3
"""Map1.5 preservation, exact-rational accounting and replay rejection.

Synthetic status fixtures below assert no mathematics and are never written.
Their immutable identifiers are borrowed from actual prior evidence, rather
than invented as prospective publication pins. Actual closure uses the
separate publication-bound application script and distinct review.
"""
from __future__ import annotations
import copy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module
manager=load_module('supplier_accounting_manager',HERE/'manage.py')
coordination=load_module('supplier_coordination_manager',ROOT/'coordination/manage.py')
application=load_module('supplier_application',HERE/'apply_current_supplier_refinement.py')


def read(relative='ledger.json'):
    return json.loads((HERE/relative).read_text(),parse_float=Fraction)


def group(ledger):
    return next(part for m in ledger['milestones'] if m['id']=='B08'
                for part in m['credit_parts'] if part['id']=='B08.3')


def old():
    return read('history/map_1_4_0/ledger.json')


def synthetic_accepted():
    """Pure in-memory accounting fixture, not new proof or published evidence."""
    data=read();baseline=old()
    data['assessment_updates']=copy.deepcopy(baseline['assessment_updates'])
    used={item['commit'] for item in data['assessment_updates']}
    source=next(item for item in baseline['evidence']
                if item['kind']=='proof_note' and item['commit'] not in used)
    refs=copy.deepcopy(group(baseline)['credit_parts'][0]['routes']['wilson_majorana']['closure_evidence'])
    state=group(data)['credit_parts'][-1]['routes']['wilson_majorana']
    state.update(status='complete',closure_note='Synthetic arithmetic fixture only; no scientific claim.',
                 closure_evidence=refs,hypothesis_checks=['Synthetic accounting fixture.'],
                 remaining_condition='')
    revision=data['scoring_revision']
    revision.pop('accepted_revision_commit',None)
    revision.update(review_status='accepted',accepted_proof_commit=source['commit'],
                    review_evidence=copy.deepcopy(baseline['scoring_revision']['review_evidence']),
                    accepted_proof_route_atoms=['wilson_majorana:B08.3.6'],
                    new_mathematical_score_increment_rational=application.exact_routes(Fraction(1,50)))
    data['assessment_updates'].append({
        'commit':source['commit'],'previous_assessment':application.INPUT_COMMIT,
        'change_type':'synthetic bookkeeping fixture; no new scientific assertion',
        'route_point_deltas_rational':application.exact_routes(Fraction(1,50)),
        'accounting_only_point_deltas_rational':application.exact_routes(),
        'completed_route_atoms':['wilson_majorana:B08.3.6']})
    return data


class CurrentSupplierAccounting(unittest.TestCase):
    def test_complete_map14_snapshot_and_prior_history_bytes_are_preserved(self):
        manifest=read('history/map_1_4_0_manifest.json')
        self.assertEqual(manifest['input_commit'],application.INPUT_COMMIT)
        self.assertEqual(len(manifest['files']),210)
        for item in manifest['files']:
            raw=(HERE/'history/map_1_4_0'/item['path']).read_bytes()
            self.assertEqual(len(raw),item['bytes'],item['path'])
            self.assertEqual(hashlib.sha256(raw).hexdigest(),item['sha256'],item['path'])
            self.assertEqual(application.blob(raw),item['git_blob_sha'],item['path'])
            if item['path'].startswith('history/'):
                self.assertEqual((HERE/item['path']).read_bytes(),raw,item['path'])
        self.assertEqual(manager.validate(old()),[])
        for name,content in manager.products(old()).items():
            self.assertEqual(content,(HERE/'history/map_1_4_0'/name).read_text(),name)

    def test_only_approved_open_weights_native_counts_and_conjunction_change(self):
        previous,current=old(),read()
        for key in ('categories','routes','completion_target','scoring','priority_queue',
                    'assessed_main','assessed_main_tree','main_evidence_commits','unscored_guardrails'):
            self.assertEqual(current[key],previous[key],key)
        self.assertEqual(current['evidence'][:len(previous['evidence'])],previous['evidence'])
        self.assertEqual(current['assessment_updates'][:len(previous['assessment_updates'])],previous['assessment_updates'])
        self.assertEqual(current['scoring_revision_history'][:-1],previous['scoring_revision_history'])
        self.assertEqual(current['scoring_revision_history'][-1],previous['scoring_revision'])
        for before,after in zip(previous['milestones'],current['milestones']):
            restored=copy.deepcopy(after)
            if before['id']=='B08':
                original=next(p for p in before['credit_parts'] if p['id']=='B08.3')
                revised=next(p for p in restored['credit_parts'] if p['id']=='B08.3')
                self.assertEqual(revised['credit_parts'][-1]['id'],'B08.3.6')
                revised['credit_parts'].pop()
                revised['credit_conjunction']=original['credit_conjunction']
                for earlier,later in zip(original['credit_parts'],revised['credit_parts']):
                    if earlier['id'] in {'B08.3.3','B08.3.4'}:
                        self.assertEqual((earlier['credit_units'],later['credit_units']),(5,4))
                        later['credit_units']=earlier['credit_units']
                    for route in ('native_original','native_corners'):
                        self.assertIn('other five budget shares',later['route_acceptance'][route][0])
                        later['route_acceptance'][route][0]=earlier['route_acceptance'][route][0]
            self.assertEqual(restored,before,before['id'])
        self.assertEqual([c['credit_units'] for c in group(current)['credit_parts']],[1,1,4,4,8,2])
        self.assertEqual(group(current)['credit_parts'][4],group(previous)['credit_parts'][4]
                         | {'route_acceptance':group(current)['credit_parts'][4]['route_acceptance']})

    def test_exact_pending_or_bound_accounting_and_native_routes(self):
        data=read();self.assertEqual(manager.validate(data),[])
        complete=group(data)['credit_parts'][-1]['routes']['wilson_majorana']['status']=='complete'
        expected=Fraction(2021,50)+(Fraction(1,50) if complete else 0)
        result=manager.assess(data)
        self.assertEqual(result['route_scores'],{'native_original':25,'native_corners':26,'wilson_majorana':expected})
        self.assertEqual((result['milestone_count'],result['atomic_gate_count'],result['total_points']),(75,86,100))
        self.assertEqual(result['scoring_revision']['previous_route_scores_rational'],old()['scoring_revision']['no_new_proof_route_scores_rational'])
        self.assertEqual(result['scoring_revision']['accounting_only_score_increment_rational'],application.exact_routes())
        self.assertEqual(result['scoring_revision']['new_mathematical_score_increment_rational'],
                         application.exact_routes(Fraction(1,50) if complete else 0))
        self.assertEqual(group(data)['routes'],group(old())['routes'])
        self.assertNotIn('40.439999',manager.exact_json(result))
        if complete:
            self.assertEqual(result['headline_score_rational'],{'numerator':1011,'denominator':25})
            self.assertIn('40.44',manager.exact_json(result))

    def test_all64_leaf_subsets_sum_absolute_weights_without_parent_bonus(self):
        for mask in range(64):
            data=read();revision=data['scoring_revision']
            revision['review_status']='pending'
            revision.pop('accepted_proof_commit',None);revision.pop('accepted_revision_commit',None)
            earned=Fraction(0)
            for index,(child,weight) in enumerate(manager.atomic_entries(group(data))):
                complete=bool(mask&(1<<index))
                child['routes']['wilson_majorana']['status']='complete' if complete else 'partial'
                if complete:earned+=weight
            group(data)['routes']['wilson_majorana']['status']='complete' if mask==63 else 'partial'
            result=manager.assess(data)
            self.assertEqual(result['route_scores']['wilson_majorana'],Fraction(202,5)+earned,mask)
            self.assertEqual(result['route_scores']['native_original'],25)
            self.assertEqual(result['route_scores']['native_corners'],26)
        self.assertEqual(Fraction(202,5)+earned,Fraction(203,5))

    def test_newproof_anchor_and_baseline_credit_are_exact(self):
        data=synthetic_accepted();self.assertEqual(manager.validate(data),[])
        result=manager.assess(data)
        self.assertEqual(result['headline_score_rational'],{'numerator':1011,'denominator':25})
        self.assertEqual(result['assessment_updates'],[])
        self.assertEqual(coordination.post_revision_deltas(result,set(application.ROUTES),
                         {m['id'] for m in data['milestones']}),{route:0 for route in application.ROUTES})
        for mode in ('missing_anchor','dual_anchor','wrong_anchor','wrong_proof_weight','missing_baseline','old_atom','accounting_award','anchor_accounting_award'):
            invalid=copy.deepcopy(data);revision=invalid['scoring_revision']
            if mode=='missing_anchor':revision.pop('accepted_proof_commit')
            elif mode=='dual_anchor':revision['accepted_revision_commit']=revision['accepted_proof_commit']
            elif mode=='wrong_anchor':revision['accepted_revision_commit']=revision.pop('accepted_proof_commit')
            elif mode=='wrong_proof_weight':
                revision['new_mathematical_score_increment_rational']=application.exact_routes(Fraction(1,100))
                invalid['assessment_updates'][-1]['route_point_deltas_rational']=application.exact_routes(Fraction(1,100))
            elif mode=='missing_baseline':revision['baseline_completed_route_atoms'].pop()
            elif mode=='old_atom':
                revision['accepted_proof_route_atoms']=['wilson_majorana:B08.3.1']
                invalid['assessment_updates'][-1]['completed_route_atoms']=['wilson_majorana:B08.3.1']
            elif mode=='accounting_award':revision['accounting_only_score_increment_rational']=application.exact_routes(Fraction(1,100))
            else:invalid['assessment_updates'][-1]['accounting_only_point_deltas_rational']=application.exact_routes(Fraction(1,100))
            self.assertTrue(manager.validate(invalid),mode)

    def test_both_managers_reject_repeat_supplier_and_prior_credit(self):
        for atom,award in (('wilson_majorana:B08.3.6',Fraction(1,50)),
                           ('wilson_majorana:B08.3.1',Fraction(1,100))):
            data=synthetic_accepted()
            used={item['commit'] for item in data['assessment_updates']}
            source=next(s for s in data['evidence'] if s['commit'] not in used)
            update={'commit':source['commit'],'previous_assessment':data['scoring_revision']['accepted_proof_commit'],
                    'change_type':'synthetic invalid replay; no scientific claim',
                    'route_point_deltas_rational':application.exact_routes(award),
                    'accounting_only_point_deltas_rational':application.exact_routes(),
                    'completed_route_atoms':[atom]}
            snapshot=manager.assess(data)
            data['assessment_updates'].append(update)
            self.assertTrue(any('previously counted atomic gate' in e for e in manager.validate(data)),atom)
            snapshot['assessment_updates']=[update]
            with self.assertRaisesRegex(coordination.Invalid,'duplicate completed atomic gate'):
                coordination.post_revision_deltas(snapshot,set(application.ROUTES),{m['id'] for m in data['milestones']})

    def test_reject_unpublished_application_and_unsupported_score_inputs(self):
        for value in ('','pending','0'*40,'a'*40,application.INPUT_COMMIT[:12]):
            with self.assertRaises(ValueError):application.pinned_commit(value)
        with self.assertRaisesRegex(ValueError,'unchanged input assessment'):
            application.bind_proof(read(),application.INPUT_COMMIT,[])
        for value in (40.44,True,Fraction(1,3)):
            with self.assertRaises((TypeError,ValueError)):
                manager.exact_decimal(value)
        invalid=read();group(invalid)['credit_divisor']=20
        self.assertTrue(any('unchanged parent weight' in e for e in manager.validate(invalid)))
        raw=(HERE/'history/map_1_4_0/ledger.json').read_bytes()
        record={'role':'criterion','sha256':hashlib.sha256(raw).hexdigest(),
                'blob_sha':application.blob(raw)}
        with tempfile.TemporaryDirectory() as temporary:
            path=Path(temporary)/'criterion_bytes_fixture.json';path.write_bytes(raw)
            self.assertEqual(application.read_published_proposal(path,[record]),old())
            path.write_bytes(b' '+raw)  # Same decoded JSON must still fail an exact-byte pin.
            with self.assertRaisesRegex(ValueError,'proposal bytes'):
                application.read_published_proposal(path,[record])


if __name__=='__main__':
    unittest.main(verbosity=2)
