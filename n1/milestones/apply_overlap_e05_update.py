#!/usr/bin/env python3
"""First-lift local current subtraction: one unchanged assessed E05 gate."""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction
from hashlib import sha1, sha256
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('manager', HERE/'manage.py')
manager=importlib.util.module_from_spec(spec)
spec.loader.exec_module(manager)
R='adjoint_overlap'
BEFORE='330a3051a6d91a83b73a7d6bf4409ad7e7a3352c'
MAIN='1b9218c3617f3ee430d083337779a104d99bf9a1'
MAIN_TREE='15f906f5546903ee6b24b951fb98ab1c16b4721c'
PACKET_SHA='9ba41d0ab7e13e524c1f350c9659b685c17612d4ac9a1186cf0545b6b21bbfb0'
EXPECTED={'native_original':25,'native_corners':26,'wilson_majorana':Fraction(1012,25),R:26}
UPDATE='reviewed_overlap_E05_first_lift_current_subtraction'
PREFIX='n1/research/openai_november_reproduction_20261201/overlap/'

def need(c,m):
    if not c: raise ValueError(m)
def git_blob(raw):
    return sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def build(before_raw, packet_raw, source_dir):
    need(git_blob(before_raw)==BEFORE,'Unexpected or already scored baseline bytes.')
    need(sha256(packet_raw).hexdigest()==PACKET_SHA,'Wrong independently approved packet bytes.')
    before=json.loads(before_raw,parse_float=Fraction)
    p=json.loads(packet_raw,parse_float=Fraction)
    need(p['main']==MAIN and p['tree']==MAIN_TREE and p['map_version']=='1.6.0' and p['proof_pr']==268,'Wrong exact provenance.')
    need(p['gate']=='E05' and p['scope_review'] in {s['commit']+':'+s['path'] for s in p['sources'] if s['kind']=='scope_review'},'Missing E05 review.')
    need(not manager.validate(before),'Previously approved baseline is invalid.')
    base=manager.assess(before)
    need(base['route_scores']==EXPECTED and base['assessment_state']=='reviewed','Unexpected frozen grades.')
    after=deepcopy(before)
    new_refs=[]
    seen=set()
    for o in p['sources']:
        path,commit=o['path'],o['commit']
        identifier=commit+':'+path
        need(path.startswith(PREFIX) and Path(path).name==o['filename'] and identifier not in seen,'Wrong source path or replayed source.')
        cached=(source_dir/commit/o['filename']).read_bytes()
        need(git_blob(cached)==o['git_blob'] and sha256(cached).hexdigest()==o['sha256'],'Published byte mismatch: '+path)
        seen.add(identifier)
        after['evidence'].append({'id':identifier,'path':path,'commit':commit,'blob_sha':o['git_blob'],
           'availability':'open_pull_request','pull_request':268,'kind':o['kind'],
           'url':'https://github.com/'+before['repository']+'/blob/'+commit+'/'+path})
        new_refs.append({'source':identifier,'sections':o['sections'],'scope':o['scope']})
    need(not seen.intersection(x['id'] for x in before['evidence']),'Source is already registered.')
    row=next(x for x in after['milestones'] if x['id']=='E05')
    old_entry=deepcopy(row['routes'][R])
    need(row['weight']==1 and old_entry['status'] in {'open','partial','blocked'},'E05 cannot be newly credited.')
    need(row.get('route_acceptance',{}).get(R,row['acceptance'])==row['acceptance'],'Unchanged route acceptance required.')
    row['routes'][R]={'status':'complete','closure_note':p['conclusion'],'closure_evidence':new_refs,
                      'hypothesis_checks':p['hypotheses'],'excluded_claims':p['exclusions'],'next_action':p['next']}
    for e in old_entry.get('closure_evidence',[])+new_refs:
        if e not in row['evidence']: row['evidence'].append(e)
    review_sha=p['scope_review'].split(':',1)[0]
    after['assessment_updates'].append({'commit':review_sha,'previous_assessment':MAIN,'change_type':UPDATE,
        'summary':'Unchanged E05: exact first physical overlap lift, retained AP source and localized current-pair subtraction. Research evidence remains in open PR268.',
        'route_point_deltas_rational':{r:manager.rational_record(int(r==R)) for r in sorted(EXPECTED)},
        'accounting_only_point_deltas_rational':{r:manager.rational_record(0) for r in sorted(EXPECTED)},
        'completed_route_atoms':[R+':E05']})
    after['assessed_main'],after['assessed_main_tree']=MAIN,MAIN_TREE
    after['route_assessment_scopes'][R].update(assessed_main=MAIN,latest_scope_review_commit=review_sha)
    after['review_scope']+=(' The separately reviewed overlap E05 first-lift AP current subtraction contributes one'
                            ' original proof point from draft #268, not any change of criterion or weighting.')
    for l,r in zip(before['milestones'],after['milestones']):
        if l['id']!='E05': need(l==r,'Unreviewed row changed.')
        else:
            need(all(r[k]==v for k,v in l.items() if k not in {'routes','evidence'}),'Acceptance changed.')
            need(all(r['routes'][route]==l['routes'][route] for route in EXPECTED if route!=R),'Old route changed.')
    changed={'evidence','assessed_main','assessed_main_tree','assessment_updates','route_assessment_scopes','review_scope','milestones'}
    need(all(before[k]==after[k] for k in before.keys()-changed),'Original rubric metadata changed.')
    need(after['evidence'][:len(before['evidence'])]==before['evidence'] and after['assessment_updates'][:-1]==before['assessment_updates'],'Old evidence/history changed.')
    errors=manager.validate(after)
    need(not errors,repr(errors))
    out=manager.assess(after)
    need(out['route_scores']==(EXPECTED|{R:27}) and out['main_only_route_scores']==base['main_only_route_scores'],'Wrong exact separate scores.')
    need(out['headline_score']==base['headline_score'] and out['cross_route_coverage']==base['cross_route_coverage'],'Headline or coverage changed.')
    return after

def main():
    parser=ArgumentParser(description=__doc__)
    for a in ('baseline','packet','source-dir','output-dir'): parser.add_argument('--'+a,required=True,type=Path)
    o=parser.parse_args()
    need(not o.output_dir.exists() or not any(o.output_dir.iterdir()),'Choose an empty output directory.')
    result=build(o.baseline.read_bytes(),o.packet.read_bytes(),o.source_dir)
    o.output_dir.mkdir(parents=True,exist_ok=True)
    for name,s in {'ledger.json':manager.exact_json(result)+'\n',**manager.products(result)}.items():
        (o.output_dir/name).write_text(s,encoding='utf-8')
    print(manager.exact_json(manager.assess(result)['route_scores']))

if __name__=='__main__':main()
