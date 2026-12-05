#!/usr/bin/env python3
"""Frozen map1.5 refinement and later unchanged-map proof accounting.

Historical refinement assertions read the exact accepted map1.5 supplier
baseline at input38a. Later map1.5 proofs use its live ledger while that map
is current, or its exact frozen final ledger after the map1.6 registration.
Live map1.6 updates and inherited-credit replay are tested separately in
test_overlap_route_scoring.py; no historical supplier increment is rewritten.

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

SUPPLIER_BASELINE='history/map_1_5_supplier_baseline/ledger.json'
SUPPLIER_BASELINE_COMMIT='38a2fa6955acf2749efdc01bd12a8e0d4ea0123f'
SUPPLIER_BASELINE_BLOB='907edb7ca9bf348b5ca547bb87503470527a657d'
SUPPLIER_BASELINE_SHA256='fd8d4af58a233870fd3957636a801ab80639591d13c56aea4213d31c8b14297e'


def read(relative=SUPPLIER_BASELINE):
    return json.loads((HERE/relative).read_text(),parse_float=Fraction)


def current():
    data=read('ledger.json')
    if data['map_version']=='1.6.0':
        # These assertions compare successive proofs under unchanged map1.5.
        # Its endpoint becomes baseline evidence when a new route is registered.
        raw=(HERE/'history/map_1_5_0/ledger.json').read_bytes()
        expected='054ebaff99a26dfeb422657887209afeaa043915'
        if application.blob(raw)!=expected or data['scoring_revision']['previous_ledger_blob']!=expected:
            raise AssertionError('The map1.5 continuation fixture must retain its exact published blob.')
        return json.loads(raw,parse_float=Fraction)
    return data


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


class HistoricalSupplierAccounting(unittest.TestCase):
    def test_map15_supplier_baseline_is_the_exact_published_input(self):
        raw=(HERE/SUPPLIER_BASELINE).read_bytes()
        self.assertEqual(len(raw),1780354)
        self.assertEqual(hashlib.sha256(raw).hexdigest(),SUPPLIER_BASELINE_SHA256)
        self.assertEqual(application.blob(raw),SUPPLIER_BASELINE_BLOB)
        self.assertEqual(manager.validate(read()),[])
        self.assertEqual(manager.assess(read())['headline_score_rational'],
                         {'numerator':1011,'denominator':25})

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


class LaterProofAccounting(unittest.TestCase):
    """The upper endpoint is one later proof; subsequent proofs remain eligible."""

    @staticmethod
    def nodes(ledger):
        result={}
        def visit(node):
            if node['id'] in result:
                raise AssertionError('Duplicate milestone or part identifier: '+node['id'])
            result[node['id']]=node
            for child in node.get('credit_parts',[]):visit(child)
        for milestone in ledger['milestones']:visit(milestone)
        return result

    @staticmethod
    def complete_atoms(ledger):
        return {route+':'+part['id']
                for milestone in ledger['milestones']
                for part,_ in manager.atomic_entries(milestone)
                for route in application.ROUTES
                if part['routes'][route]['status']=='complete'}

    def upper_endpoint_update(self,ledger):
        updates=manager.post_revision_updates(ledger)
        matches=[update for update in updates
                 if 'wilson_majorana:B08.3.4' in update['completed_route_atoms']]
        self.assertEqual(len(matches),1)
        update=matches[0]
        self.assertEqual(update['completed_route_atoms'],['wilson_majorana:B08.3.4'])
        self.assertEqual(update['route_point_deltas_rational'],
                         application.exact_routes(Fraction(1,25)))
        self.assertEqual(update['accounting_only_point_deltas_rational'],application.exact_routes())
        return update

    def test_current_map_criteria_weights_and_native_routes_are_preserved(self):
        baseline,data=read(),current()
        for key in ('schema_version','map_version','repository','completion_target',
                    'scoring','categories','routes','scoring_revision',
                    'scoring_revision_history'):
            self.assertEqual(data[key],baseline[key],key)
        before,after=self.nodes(baseline),self.nodes(data)
        self.assertEqual(list(after),list(before))
        later_atoms={atom for update in manager.post_revision_updates(data)
                     for atom in update['completed_route_atoms']}
        criterion_fields=('id','category','title','weight','acceptance','scope_boundary',
                          'route_acceptance','dependencies','depends_on_parts','credit_units',
                          'credit_divisor','credit_conjunction','credit_refinement_conjunction',
                          'common_witness_rule')
        for identifier,earlier in before.items():
            later=after[identifier]
            self.assertEqual({key:later[key] for key in criterion_fields if key in later},
                             {key:earlier[key] for key in criterion_fields if key in earlier},
                             identifier)
            self.assertEqual([child['id'] for child in later.get('credit_parts',[])],
                             [child['id'] for child in earlier.get('credit_parts',[])],identifier)
            for route in ('native_original','native_corners'):
                # This candidate declares no native-route proof. A future
                # native proof may change only its leaf and ancestor records.
                covered=any(atom==route+':'+identifier
                            or atom.startswith(route+':'+identifier+'.')
                            for atom in later_atoms)
                if not covered:
                    self.assertEqual(later['routes'][route],earlier['routes'][route],
                                     identifier+'/'+route)
        for earlier,later in zip(baseline['milestones'],data['milestones']):
            self.assertEqual([(part['id'],weight) for part,weight in manager.atomic_entries(later)],
                             [(part['id'],weight) for part,weight in manager.atomic_entries(earlier)],
                             earlier['id'])
        self.assertEqual([child['credit_units'] for child in group(data)['credit_parts']],
                         [1,1,4,4,8,2])

    def test_current_status_changes_are_exactly_the_declared_later_proofs(self):
        baseline,data=read(),current()
        self.assertEqual(data['evidence'][:len(baseline['evidence'])],baseline['evidence'])
        self.assertEqual(data['assessment_updates'][:len(baseline['assessment_updates'])],
                         baseline['assessment_updates'])
        before,after=self.complete_atoms(baseline),self.complete_atoms(data)
        self.assertEqual(before-after,set())
        declared=[atom for update in manager.post_revision_updates(data)
                  for atom in update['completed_route_atoms']]
        self.assertEqual(len(declared),len(set(declared)))
        self.assertFalse(before.intersection(declared))
        self.assertEqual(after-before,set(declared))
        self.upper_endpoint_update(data)
        previous_nodes,current_nodes=self.nodes(baseline),self.nodes(data)
        for identifier,previous in previous_nodes.items():
            later=current_nodes[identifier]
            if 'credit_parts' in previous:
                for route in application.ROUTES:
                    self.assertEqual(later['routes'][route]['status']=='complete',
                                     all(child['routes'][route]['status']=='complete'
                                         for child in later['credit_parts']),identifier+'/'+route)
                continue
            for route in application.ROUTES:
                if route+':'+identifier in declared:
                    self.assertNotEqual(previous['routes'][route]['status'],'complete')
                    self.assertEqual(later['routes'][route]['status'],'complete')
                else:
                    self.assertEqual(later['routes'][route]['status'],
                                     previous['routes'][route]['status'],identifier+'/'+route)
        self.assertEqual(group(data)['credit_parts'][-1]['routes']['wilson_majorana'],
                         group(baseline)['credit_parts'][-1]['routes']['wilson_majorana'])

    def test_current_score_is_frozen_baseline_plus_all_later_proof_increments(self):
        baseline,data=read(),current()
        self.assertEqual(manager.validate(data),[])
        result=manager.assess(data)
        prior=manager.assess(baseline)
        self.assertEqual(prior['route_scores'],
                         {'native_original':25,'native_corners':26,'wilson_majorana':Fraction(1011,25)})
        self.assertEqual((result['milestone_count'],result['atomic_gate_count'],result['total_points']),
                         (75,86,100))
        self.assertEqual(manager.post_revision_updates(baseline),[])
        updates=manager.post_revision_updates(data)
        self.upper_endpoint_update(data)
        later={route:sum((Fraction(update['route_point_deltas_rational'][route]['numerator'],
                                   update['route_point_deltas_rational'][route]['denominator'])
                          for update in updates),Fraction(0)) for route in application.ROUTES}
        expected={route:prior['route_scores'][route]+later[route] for route in application.ROUTES}
        self.assertEqual(result['route_scores'],expected)
        self.assertEqual(result['headline_score_rational'],manager.rational_record(max(expected.values())))
        self.assertGreaterEqual(later['wilson_majorana'],Fraction(1,25))
        # With only the accepted upper-endpoint increment, the exact result
        # is 40.48. Further separately declared proofs add their own weights.
        self.assertEqual(prior['route_scores']['wilson_majorana']+Fraction(1,25),Fraction(1012,25))
        if later=={'native_original':0,'native_corners':0,'wilson_majorana':Fraction(1,25)}:
            self.assertEqual(result['headline_score_rational'],{'numerator':1012,'denominator':25})
        for update in updates:
            self.assertEqual(update['accounting_only_point_deltas_rational'],application.exact_routes())
        self.assertEqual(result['assessment_updates'],updates)
        self.assertEqual(coordination.post_revision_deltas(
            result,set(application.ROUTES),{milestone['id'] for milestone in data['milestones']}),
            later)
        self.assertEqual(result['scoring_revision'],baseline['scoring_revision'])
        exact_roundtrip=json.loads(manager.exact_json(result),parse_float=Fraction)
        self.assertEqual(exact_roundtrip['route_scores'],expected)
        self.assertEqual(exact_roundtrip['headline_score'],max(expected.values()))

    def test_current_later_closure_has_actual_pinned_proof_and_review(self):
        data=current()
        update=self.upper_endpoint_update(data)
        # The published assessment and its later research input are distinct
        # commits. The latter is the exact source of the frozen baseline.
        application.pinned_commit(update['previous_assessment'])
        self.assertNotEqual(update['previous_assessment'],update['commit'])
        self.assertEqual(update['previous_current_pr_evidence']['commit'],SUPPLIER_BASELINE_COMMIT)
        self.assertNotEqual(update['commit'],SUPPLIER_BASELINE_COMMIT)
        self.assertNotEqual(update['commit'],data['scoring_revision']['accepted_proof_commit'])
        sources={source['id']:source for source in data['evidence']}
        state=self.nodes(data)['B08.3.4']['routes']['wilson_majorana']
        self.assertTrue(state['hypothesis_checks'])
        self.assertEqual(state.get('remaining_condition',''),'')
        closure=[sources[reference['source']] for reference in state['closure_evidence']]
        self.assertIn('proof_note',{source['kind'] for source in closure})
        self.assertIn('scope_review',{source['kind'] for source in closure})
        self.assertTrue(any(source['kind']=='proof_note' and source['commit']==update['commit']
                            for source in closure))
        for source in closure:
            application.pinned_commit(source['commit'])
            application.pinned_commit(source['blob_sha'])
            self.assertEqual(source['id'],source['commit']+':'+source['path'])
            self.assertEqual(source['url'],'https://github.com/'+data['repository']
                             +'/blob/'+source['commit']+'/'+source['path'])

    def test_current_and_prior_atoms_cannot_be_awarded_twice_by_either_manager(self):
        for atom in ('wilson_majorana:B08.3.4','wilson_majorana:B08.3.6',
                     'wilson_majorana:B08.3.1'):
            data=current()
            self.assertEqual(manager.validate(data),[])
            accepted=self.upper_endpoint_update(data)
            snapshot=manager.assess(data)
            # Repeat inside an existing real update. No fabricated or
            # prospectively unused publication identifier is needed.
            update=next(update for update in data['assessment_updates']
                        if update['commit']==accepted['commit'])
            update['completed_route_atoms'].append(atom)
            self.assertTrue(any('previously counted atomic gate' in error
                                for error in manager.validate(data)),atom)
            copied=next(update for update in snapshot['assessment_updates']
                        if update['commit']==accepted['commit'])
            copied['completed_route_atoms'].append(atom)
            with self.assertRaisesRegex(coordination.Invalid,'duplicate completed atomic gate'):
                coordination.post_revision_deltas(snapshot,set(application.ROUTES),
                                                  {milestone['id'] for milestone in data['milestones']})

    def test_later_proof_commit_replay_and_wrong_awards_are_rejected(self):
        data=current()
        self.assertEqual(manager.validate(data),[])
        accepted=self.upper_endpoint_update(data)
        snapshot=manager.assess(data)
        duplicate=copy.deepcopy(next(update for update in data['assessment_updates']
                                     if update['commit']==accepted['commit']))
        repeated=copy.deepcopy(data)
        repeated['assessment_updates'].append(duplicate)
        self.assertTrue(any('previously counted proof commit' in error
                            for error in manager.validate(repeated)))
        snapshot['assessment_updates'].append(duplicate)
        with self.assertRaisesRegex(coordination.Invalid,'duplicate or already counted proof commit'):
            coordination.post_revision_deltas(snapshot,set(application.ROUTES),
                                              {milestone['id'] for milestone in data['milestones']})
        for mode in ('wrong_weight','accounting_award','missing_atom','reopened_atom'):
            invalid=copy.deepcopy(data)
            update=next(update for update in invalid['assessment_updates']
                        if update['commit']==accepted['commit'])
            if mode=='wrong_weight':
                update['route_point_deltas_rational']=application.exact_routes(Fraction(1,50))
            elif mode=='accounting_award':
                update['accounting_only_point_deltas_rational']=application.exact_routes(Fraction(1,25))
            elif mode=='missing_atom':update['completed_route_atoms']=[]
            else:
                state=self.nodes(invalid)['B08.3.4']['routes']['wilson_majorana']
                state['status']='partial'
                state['remaining_condition']='Synthetic invalid replay only.'
            self.assertTrue(manager.validate(invalid),mode)


if __name__=='__main__':
    unittest.main(verbosity=2)
