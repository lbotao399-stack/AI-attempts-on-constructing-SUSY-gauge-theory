#!/usr/bin/env python3
"""Independent actual-pin map 1.5 output and preservation review.

Checks accounting and source provenance only; it does not prove physics.
"""
from pathlib import Path
from fractions import Fraction
import argparse
import copy
import hashlib
import importlib.util
import json
import subprocess


def read(path):
    return json.loads(Path(path).read_text(), parse_float=Fraction)


def pin(path):
    raw = Path(path).read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}


def tuning(ledger):
    return next(p for m in ledger['milestones'] if m['id']=='B08'
                for p in m['credit_parts'] if p['id']=='B08.3')


def atoms(parent):
    if 'credit_parts' not in parent:
        return [(parent,Fraction(parent['weight']))]
    return [entry for child in parent['credit_parts']
            for entry in (atoms(child) if 'credit_parts' in child
                          else [(child,Fraction(child['credit_units'],parent['credit_divisor']))])]


def score(ledger):
    return {route['id']:sum((weight for m in ledger['milestones'] for atom,weight in atoms(m)
                            if atom['routes'][route['id']]['status']=='complete'),Fraction(0))
            for route in ledger['routes']}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline-root',type=Path,required=True)
    parser.add_argument('--candidate-root',type=Path,required=True)
    parser.add_argument('--publication-binding',type=Path,required=True)
    parser.add_argument('--output-root',type=Path,required=True)
    args=parser.parse_args();out=args.output_root;out.mkdir(parents=True,exist_ok=True)
    oldroot,newroot=args.baseline_root,args.candidate_root
    binding=read(args.publication_binding)
    assert binding['commit']=='7e9f165bab5eae628409d158ba6c9ec9f38cc2ce'
    assert binding['tree']['sha']=='781e05dd098babcc5599213b15c6576e99eb408c'
    assert binding['tree']['truncated'] is False
    tree={p['path']:p['sha'] for p in binding['tree']['tree'] if p['type']=='blob'}
    evidence=[]
    for item in binding['files']:
        actual=pin(oldroot/item['path'])
        assert actual['git_blob']==tree[item['path']]
        assert actual['sha256']==item['sha256']
        evidence.append({'role':item['role'],'path':item['path'],**actual})
    assert len(evidence)==8
    assert {'proof','analytic_review','scope_review','criterion','criterion_review',
            'implementation_review'} <= {item['role'] for item in evidence}
    manifest=read(newroot/'n1/milestones/history/map_1_4_0_manifest.json')
    assert len(manifest['files'])==210
    for item in manifest['files']:
        oldpath=oldroot/'n1/milestones'/item['path']
        newpath=newroot/'n1/milestones/history/map_1_4_0'/item['path']
        assert oldpath.read_bytes()==newpath.read_bytes()
        actual=pin(newpath)
        assert actual=={'bytes':item['bytes'],'sha256':item['sha256'],
                        'git_blob':item['git_blob_sha']}
        assert actual['git_blob']==tree['n1/milestones/'+item['path']]
    old,new=(read(root/'n1/milestones/ledger.json') for root in (oldroot,newroot))
    assert (old['map_version'],new['map_version'])==('1.4.0','1.5.0')
    allowed={'map_version','assessment_date','milestones','evidence','assessment_updates',
             'scoring_revision','scoring_revision_history'}
    assert set(old)==set(new)
    assert all(old[k]==new[k] for k in set(old)-allowed)
    assert len(old['evidence'])==815 and len(new['evidence'])==823
    assert new['evidence'][:815]==old['evidence']
    assert len(old['assessment_updates'])==39 and len(new['assessment_updates'])==40
    assert new['assessment_updates'][:39]==old['assessment_updates']
    assert new['scoring_revision_history']==old['scoring_revision_history']+[old['scoring_revision']]
    proposalpath=next(oldroot/x['path'] for x in binding['files'] if x['role']=='criterion')
    proposal=read(proposalpath)
    before,after=tuning(old),tuning(new)
    assert len(new['milestones'])==len(old['milestones'])==75
    assert [p['credit_units'] for p in after['credit_parts']]==[1,1,4,4,8,2]
    assert after['credit_conjunction']==proposal['new_parent_credit_conjunction']
    for k,value in proposal['retained_parent_fields'].items():
        assert before[k]==after[k]==value
    restored=copy.deepcopy(new['milestones'])
    restoredparent=tuning({'milestones':restored})
    supplier=restoredparent['credit_parts'].pop()
    restoredparent['credit_conjunction']=before['credit_conjunction']
    for earlier,later in zip(before['credit_parts'],restoredparent['credit_parts']):
        if later['id'] in {'B08.3.3','B08.3.4'}:
            assert (earlier['credit_units'],later['credit_units'])==(5,4)
            later['credit_units']=5
        for route in ['native_original','native_corners']:
            assert later['route_acceptance'][route][0]==proposal['administrative_native_share_text_change']['new']
            later['route_acceptance'][route][0]=earlier['route_acceptance'][route][0]
    assert restored==old['milestones']
    assert all(a['routes']==b['routes'] for a,b in zip(new['milestones'],old['milestones']))
    for key in set(proposal['new_child'])-{'routes'}:
        assert supplier[key]==proposal['new_child'][key]
    for route in ['native_original','native_corners']:
        assert supplier['routes'][route]==proposal['new_child']['routes'][route]
    assert supplier['routes']['wilson_majorana']['status']=='complete'
    assert supplier['routes']['wilson_majorana']['excluded_claims']==proposal['new_child']['routes']['wilson_majorana']['excluded_claims']
    assert all(p['routes']['wilson_majorana']['status']!='complete' for p in after['credit_parts'][2:5])
    assert score(old)=={'native_original':25,'native_corners':26,'wilson_majorana':Fraction(2021,50)}
    assert score(new)=={'native_original':25,'native_corners':26,'wilson_majorana':Fraction(1011,25)}
    no_new_supplier=copy.deepcopy(new)
    tuning(no_new_supplier)['credit_parts'][-1]['routes']['wilson_majorana']['status']='open'
    assert score(no_new_supplier)==score(old)
    assert sum(len(atoms(m)) for m in new['milestones'])==86
    assert sum(weight for m in new['milestones'] for _,weight in atoms(m))==100
    assert sum(Fraction(p['credit_units'],100) for p in after['credit_parts'])==Fraction(1,5)
    update=new['assessment_updates'][-1]
    assert update['commit']==binding['commit']
    assert update['completed_route_atoms']==['wilson_majorana:B08.3.6']
    assert new['scoring_revision']['accepted_proof_commit']==binding['commit']
    for route in score(new):
        for dictionary in [update['accounting_only_point_deltas_rational'],
                           new['scoring_revision']['accounting_only_score_increment_rational']]:
            value=dictionary[route];assert Fraction(value['numerator'],value['denominator'])==0
    spec=importlib.util.spec_from_file_location('independently_reviewed_manager',newroot/'n1/milestones/manage.py')
    manager=importlib.util.module_from_spec(spec);spec.loader.exec_module(manager)
    assert manager.validate(new)==[]
    assert manager.assess(new)['route_scores']==score(new)
    assert manager.assess(new)['main_only_route_scores']=={'native_original':20,'native_corners':21,'wilson_majorana':0}
    generated={}
    for path,contents in manager.products(new).items():
        assert (newroot/'n1/milestones'/path).read_text()==contents
        generated[path]=pin(newroot/'n1/milestones'/path)
    for path in ['coordination/assessment.json','coordination/project.json','coordination/tasks.json','COORDINATION.md']:
        assert (oldroot/path).read_bytes()==(newroot/path).read_bytes()
    changed=[]
    for path,blob in tree.items():
        local=newroot/path
        if local.is_file() and pin(local)['git_blob']!=blob: changed.append(path)
    assert set(changed)=={
        '.github/workflows/coordination.yml','coordination/manage.py',
        'n1/milestones/README.md','n1/milestones/assessment.json',
        'n1/milestones/catalog.md','n1/milestones/ledger.json',
        'n1/milestones/manage.py','n1/milestones/revisions.md',
        'n1/milestones/test_tuning_refinement_scoring.py','n1/milestones/workflow.md'}
    additions=sorted(str(path.relative_to(newroot)) for path in (newroot/'n1/milestones').rglob('*')
                     if path.is_file() and str(path.relative_to(newroot)) not in tree)
    assert len(additions)==214
    assert {p for p in additions if not p.startswith('n1/milestones/history/map_1_4_0/')}=={
        'n1/milestones/B08_refinement_1_5.md','n1/milestones/apply_current_supplier_refinement.py',
        'n1/milestones/test_current_supplier_scoring.py','n1/milestones/history/map_1_4_0_manifest.json'}
    commands=[['python','-I','-B','n1/milestones/manage.py','check'],
              ['python','-I','-B','coordination/manage.py','check'],
              ['python','-I','-B','coordination/test_manage.py'],
              ['python','-I','-B','n1/milestones/test_tuning_refinement_scoring.py'],
              ['python','-I','-B','n1/milestones/test_current_supplier_scoring.py']]
    replays=[]
    for index,argv in enumerate(commands,1):
        result=subprocess.run(argv,cwd=newroot,capture_output=True,text=True)
        path=out/f'actual_adoption_gate_{index}.log'
        path.write_text(result.stdout+result.stderr)
        replays.append({'argv':argv,'exit_code':result.returncode,'log':path.name,**pin(path)})
        assert result.returncode==0,(argv,result.stdout,result.stderr)
    receipt={'reviewer':'ChatGPT, GPT-6 Astra Pro, /root/temporal_mass',
             'human_operator':'Li Botao','input_commit':binding['commit'],
             'actual_git_commit_tree_independently_retrieved':binding['tree']['sha'],
             'scope':'Actual published evidence and rendered ledger implementation; no new scientific proof',
             'verified_published_evidence':evidence,'archive_files_preserved':210,
             'all_75_original_milestones_restored_after_only_approved_edits':True,
             'all_225_original_top_level_route_records_preserved':True,
             'old_evidence_prefix_preserved':815,'old_assessment_updates_preserved':39,
             'prior_revision_history_preserved':True,'route_scores':{k:str(v) for k,v in score(new).items()},
             'score_with_supplier_open':{k:str(v) for k,v in score(old).items()},
             'newly_recognized_previously_published_supplier':'1/50',
             'accounting_only_increment':'0','no_duplicate_supplier_credit':True,
             'new_scientific_work_in_this_review':'0','actual_sign_or_tuning_leaf_completed':False,
             'milestone_count':75,'atomic_count':86,'total_weight':'100',
             'generated_products':generated,'changed_existing_paths':changed,
             'canonical_new_paths':additions,
             'canonical_ledger':pin(newroot/'n1/milestones/ledger.json'),
             'canonical_assessment':pin(newroot/'n1/milestones/assessment.json'),
             'proposal':pin(proposalpath),'verified_binding':pin(args.publication_binding),
             'required_bookkeeping_tests':{'coordination':18,'historical_map14':7,'map15':7,'total':32},
             'required_gate_replays':replays,
             'coordination_remains_on_real_prior_assessment_until_actual_accounting_commit':True,
             'review_checker':pin(Path(__file__)),
             'decision':'accept_actual_pin_ledger_application_pending_publication_and_subsequent_coordination_binding'}
    target=out/'actual_adoption_preservation_receipt.json'
    target.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:receipt[k] for k in ['archive_files_preserved','route_scores','score_with_supplier_open',
               'required_bookkeeping_tests','changed_existing_paths','decision']},indent=2))


if __name__=='__main__':main()
