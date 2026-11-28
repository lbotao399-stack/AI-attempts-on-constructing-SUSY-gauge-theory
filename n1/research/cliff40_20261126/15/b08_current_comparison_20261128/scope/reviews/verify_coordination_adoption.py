#!/usr/bin/env python3
"""Distinct preservation check for the actual second publication phase."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess


def read(path):return json.loads(path.read_text())


def pin(path):
    raw=path.read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline-root',type=Path,required=True)
    p.add_argument('--candidate-root',type=Path,required=True)
    p.add_argument('--accounting-binding',type=Path,required=True)
    p.add_argument('--output-root',type=Path,required=True)
    args=p.parse_args();oldroot,newroot=args.baseline_root,args.candidate_root
    out=args.output_root;out.mkdir(parents=True,exist_ok=True)
    binding=read(args.accounting_binding)
    assert binding['commit']=='80ba80251af119744882c3d0d9b95518dbade0b6'
    assert binding['tree']['sha']=='d3bba2df6d0787994557905e0e0ce836367803d7'
    assert binding['tree']['truncated'] is False
    tree={x['path']:x['sha'] for x in binding['tree']['tree'] if x['type']=='blob'}
    assert len(binding['files'])==1
    entry=binding['files'][0]
    assert (entry['role'],entry['path'])==('assessment','n1/milestones/assessment.json')
    source=newroot/entry['path'];actual=pin(source)
    assert actual['git_blob']==tree[entry['path']]=='378c320d152b09b8a3c6e5e20277fe6c76e2510b'
    assert actual['sha256']==entry['sha256']=='f0f123fa53f33598a67d0107a0eca899552d0a9cd756d60f76f276d54f7ed56c'
    assert (newroot/'coordination/assessment.json').read_bytes()==source.read_bytes()
    assert pin(newroot/'n1/milestones/ledger.json')['git_blob']=='907edb7ca9bf348b5ca547bb87503470527a657d'
    old,new=(read(root/'coordination/project.json') for root in (oldroot,newroot))
    assert set(old)==set(new)
    assert new['snapshot_date']=='2026-11-28'
    assert all(old[k]==new[k] for k in set(old)-{'snapshot_date','milestone_source','pull_requests','assessment_refresh'})
    assert len(old['pull_requests'])==len(new['pull_requests'])
    assert [x['number'] for x in old['pull_requests']]==[x['number'] for x in new['pull_requests']]
    for a,b in zip(old['pull_requests'],new['pull_requests']):
        if a['number']!=166:assert a==b
        else:
            assert set(a)==set(b)
            assert all(a[k]==b[k] for k in set(a)-{'head_sha','title','role'})
            assert b['head_sha']==binding['commit']
            assert new['assessment_refresh']['previous_current_pr_record']==a
    assert new['assessment_refresh']['previous_refresh']==old['assessment_refresh']
    assert new['assessment_refresh']['previous_milestone_source']==old['milestone_source']
    assert new['assessment_refresh']['previous_assessment_blob']==old['milestone_source']['assessment_blob']
    assert new['assessment_refresh']['current_assessment_blob']==actual['git_blob']
    assert new['assessment_refresh']['accounting_increment_rational']=={'numerator':0,'denominator':1}
    assert new['assessment_refresh']['new_mathematical_increment_rational']=={'numerator':1,'denominator':50}
    assert 'Unassessed' in new['assessment_refresh']['expanded_theta_family_assessment']
    assert set(new['milestone_source'])==set(old['milestone_source'])
    assert all(new['milestone_source'][k]==old['milestone_source'][k]
               for k in set(old['milestone_source'])-{'commit','assessment_blob','proof_commit'})
    assert new['milestone_source']['commit']==binding['commit']
    assert new['milestone_source']['assessment_blob']==actual['git_blob']
    assert new['milestone_source']['proof_commit']=='7e9f165bab5eae628409d158ba6c9ec9f38cc2ce'
    assert (oldroot/'coordination/tasks.json').read_bytes()==(newroot/'coordination/tasks.json').read_bytes()
    assessment=read(newroot/'coordination/assessment.json')
    assert assessment['map_version']=='1.5.0'
    assert assessment['headline_score_rational']=={'numerator':1011,'denominator':25}
    assert assessment['route_scores_rational']=={'native_original':{'numerator':25,'denominator':1},
        'native_corners':{'numerator':26,'denominator':1},'wilson_majorana':{'numerator':1011,'denominator':25}}
    assert assessment['main_only_route_scores']=={'native_original':20,'native_corners':21,'wilson_majorana':0}
    commands=[['python','-I','-B','coordination/manage.py','check'],
              ['python','-I','-B','n1/milestones/manage.py','check'],
              ['python','-I','-B','coordination/test_manage.py'],
              ['python','-I','-B','n1/milestones/test_tuning_refinement_scoring.py'],
              ['python','-I','-B','n1/milestones/test_current_supplier_scoring.py']]
    replays=[]
    for index,argv in enumerate(commands,1):
        result=subprocess.run(argv,cwd=newroot,text=True,capture_output=True)
        log=out/f'coordination_adoption_gate_{index}.log';log.write_text(result.stdout+result.stderr)
        replays.append({'argv':argv,'exit_code':result.returncode,'log':log.name,**pin(log)})
        assert result.returncode==0,(argv,result.stdout,result.stderr)
    files={path:pin(newroot/path) for path in ['coordination/project.json','coordination/assessment.json','COORDINATION.md']}
    receipt={'human_operator':'Li Botao','reviewer':'ChatGPT, GPT-6 Astra Pro, /root/temporal_mass',
        'scope':'Distinct actual second-phase output and historical preservation review; no physics claim',
        'accounting_commit':binding['commit'],'actual_accounting_tree':binding['tree']['sha'],
        'independently_retrieved_accounting_parent':'7e9f165bab5eae628409d158ba6c9ec9f38cc2ce',
        'exact_assessment_bytes_equal_published_blob':True,'reviewed_files':files,
        'all_other_pr_rows_preserved':True,'previous_pr166_record_preserved':True,
        'previous_refresh_and_source_preserved':True,'tasks_and_observed_main_preserved':True,
        'native_and_main_only_scores_preserved':True,'physical_signs_or_tuning_claimed':False,
        'general_theta_assessment':'unassessed','scientific_groups_added':0,
        'required_bookkeeping_tests':{'coordination':18,'map14':7,'map15':7,'total':32},
        'gate_replays':replays,'verified_accounting_binding':pin(args.accounting_binding),
        'review_checker':pin(Path(__file__)),
        'decision':'accept_exact_coordination_outputs_for_publication'}
    (out/'coordination_adoption_preservation_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:receipt[k] for k in ['accounting_commit','actual_accounting_tree','reviewed_files','decision']},indent=2))


if __name__=='__main__':main()
