#!/usr/bin/env python3
"""Verify a fixed-map continuation delta and its exact reviewed artifacts.

This is provenance and arithmetic verification, not a physical proof.
"""
from pathlib import Path
import hashlib
import json

root=Path(__file__).resolve().parent
progress=json.loads((root/'progress.json').read_text())
baseline_path=root/progress['baseline_path']
assert hashlib.sha256(baseline_path.read_bytes()).hexdigest()==progress['baseline_sha256']
baseline=json.loads(baseline_path.read_text())
live_path=root/progress['live_map_path']
assert hashlib.sha256(live_path.read_bytes()).hexdigest()==progress['live_map_sha256']
live=json.loads(live_path.read_text())
assert live['map_version']==progress['live_map_version']=='1.1.0'
live_leaves={leaf['id']:leaf for leaf in live['leaves']}
leaves={leaf['id']:leaf for leaf in baseline['leaves']}
assert set(live_leaves)==set(leaves)
changed_acceptance=[]
for key,leaf in leaves.items():
    assert live_leaves[key]['weight']==leaf['weight']
    assert live_leaves[key]['credited_operational_units']==leaf['credited_operational_units']
    if live_leaves[key]['acceptance']!=leaf['acceptance']:
        changed_acceptance.append(key)
assert changed_acceptance==progress['method_revisions']==['B03c','B03d']
assert live['frozen_criterion']==baseline['frozen_criterion']
credits={key:leaf['credited_operational_units'] for key,leaf in leaves.items()}
assert sum(leaf['weight'] for leaf in leaves.values())==100
assert sum(credits.values())==36
assert len(progress['updates'])==1
for update in progress['updates']:
    leaf=leaves[update['leaf_id']]
    assert update['leaf_id']=='B03a'
    assert credits[update['leaf_id']]==update['old_credit']==0
    assert leaf['weight']==update['new_credit']==1
    for item in update['evidence']:
        actual=hashlib.sha256((root/item['path']).read_bytes()).hexdigest()
        assert actual==item['sha256'],item['path']
    credits[update['leaf_id']]=update['new_credit']
groups=[]
for group in baseline['groups']:
    groups.append({'title':group['title'],'weight':group['weight'],
                   'credited':sum(credits[leaf['id']] for leaf in leaves.values()
                                  if leaf['group']==group['id'])})
assert sum(credits.values())==progress['current_coverage']==37
assert progress['remaining_coverage']==100-sum(credits.values())==63
assert progress['official_wilson_score']==baseline['frozen_criterion']['wilson_total']==40
assert progress['official_B08_credit']==baseline['frozen_criterion']['official_earned']==0
receipt={'scope':'fixed-map arithmetic and exact reviewed file provenance only',
         'live_map_version':'1.1.0','equivalent_supplier_methods':changed_acceptance,
         'baseline':36,'new_bounded_supplier':1,'current':37,'remaining':63,
         'official_wilson_score':40,'official_B08_credit':0,
         'groups':groups,'passed':True}
print(json.dumps(receipt,indent=2))
