#!/usr/bin/env python3
"""Standalone exact invariant and rejection regression for the published six-gate packet."""
from pathlib import Path
from copy import deepcopy
from fractions import Fraction
import importlib.util
import sys

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('assessment',HERE.parents[1]/'apply_overlap_first_block_update.py')
mod=importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
root=Path(sys.argv[1])
baseline=(root/'ledger_baseline.json').read_bytes()
raw=(HERE/'exact_first_overlap_block.json').read_bytes()
packet=mod.exact_load(HERE/'exact_first_overlap_block.json')
N=0
def ok(condition):
    global N
    if not condition: raise AssertionError(N+1)
    N+=1
def bad(label, p=None,b=None,m=None,t=None,s=None):
    global N
    try:
        mod.build(baseline if b is None else b, packet if p is None else p, root/'sources' if s is None else s,
                  mod.MAIN_PIN if m is None else m, mod.MAIN_TREE_PIN if t is None else t)
    except (ValueError, KeyError, OSError): N+=1
    else: raise AssertionError('unexpected acceptance: '+label)
a=mod.build(baseline, packet, root/'sources', mod.MAIN_PIN,mod.MAIN_TREE_PIN)
out=mod.manager.assess(a)
ok(out['route_scores']=={'native_original':25,'native_corners':26,'wilson_majorana':Fraction(1012,25),'adjoint_overlap':26})
ok(out['main_only_route_scores']=={'native_original':20,'native_corners':21,'wilson_majorana':0,'adjoint_overlap':20})
ok(out['headline_score']==out['cross_route_coverage']==Fraction(1012,25))
ok(out['map_version']=='1.6.0' and out['assessment_state']=='reviewed')
ok((out['milestone_count'],out['atomic_gate_count'],out['total_points'])==(75,86,100))
deltas=mod.manager.post_revision_updates(a)
ok([x['route_point_deltas_rational'][mod.R]['numerator'] for x in deltas[-3:]]==[3,2,1])
ok(all(x['accounting_only_point_deltas_rational'][mod.R]['numerator']==0 for x in deltas[-3:]))
prior=mod.exact_load(root/'ledger_baseline.json')
for before,after in zip(prior['milestones'],a['milestones']):
    ok(before['acceptance']==after['acceptance'])
    ok(before['dependencies']==after['dependencies'])
    ok(set(before['routes'])==set(after['routes']))
    ok(all(before['routes'][r]==after['routes'][r] for r in prior['scoring_revision']['previous_route_scores_rational']))
    if before['id'] not in mod.REVIEWS: ok(before==after)
bad('edited input baseline',b=baseline+b' ')
bad('a made-up main commit',m='0'*40)
bad('a made-up main tree',t='0'*40)
bad('missing bytes',s=root/'no-such-source-directory')
for i, src in enumerate(packet['sources']):
    p=deepcopy(packet); p['sources'][i]['blob_sha']='0'*40;bad('changed blob',p=p)
    p=deepcopy(packet); p['sources'][i]['path']+='.alt';bad('changed path',p=p)
    p=deepcopy(packet); p['sources'][i]['kind']='proof_note' if src['kind']=='scope_review' else 'scope_review';bad('changed kind',p=p)
for g in packet['gates']:
    p=deepcopy(packet);p['gates'].pop(g);bad('missing gate',p=p)
    p=deepcopy(packet);p['gates'][g]['result']+=' altered';bad('claims altered',p=p)
p=deepcopy(packet);p['map_version']='1.7.0';bad('changed map',p=p)
p=deepcopy(packet);p['pull_request']=310;bad('different proof repo branch',p=p)
p=deepcopy(packet);p['updates'][0]['gates'].append('E03');bad('double credit',p=p)
p=deepcopy(packet);p['updates'][0]['review']=packet['updates'][1]['review'];bad('substituted reviewer',p=p)
p=deepcopy(packet);p['sources']=list(reversed(p['sources']));bad('moved immutable sources',p=p)
print(f'{N} exact assertions passed (all native/Wilson atoms and unchanged criteria checked).')
