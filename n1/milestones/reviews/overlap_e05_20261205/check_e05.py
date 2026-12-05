from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('target',HERE.parents[1]/'apply_overlap_e05_update.py')
b=importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
dir=Path(sys.argv[1])
packet=(HERE/'e05_exact.json').read_bytes()
base=(dir/'overlap26_baseline.json').read_bytes()
candidate=b.build(base,packet,dir/'sources')
old=json.loads(base,parse_float=Fraction)
assert b.PACKET_SHA==sha256(packet).hexdigest()
assert b.manager.assess(candidate)['route_scores']==b.EXPECTED|{b.R:27}
assert b.manager.assess(candidate)['main_only_route_scores']==b.manager.assess(old)['main_only_route_scores']
N=3
for x,y in zip(old['milestones'],candidate['milestones']):
    assert all(x['routes'][r]==y['routes'][r] for r in b.EXPECTED if r!=b.R)
    assert x['acceptance']==y['acceptance'] and x['dependencies']==y['dependencies']
    if x['id']!='E05': assert x==y
    N+=3
assert b.manager.products(candidate)['assessment.json']==(dir/'e05_candidate/assessment.json').read_text()
N+=1
for label,bb,pp,ss in [('baseline whitespace',base+b' ',packet,dir/'sources'),
                       ('packet whitespace',base,packet+b' ',dir/'sources'),
                       ('no exact source cache',base,packet,dir/'missing-directory'),
                       ('replay candidate',b.manager.exact_json(candidate).encode()+b'\n',packet,dir/'sources')]:
    try:b.build(bb,pp,ss)
    except (ValueError,OSError):N+=1
    else:raise AssertionError(label)
print(f'{N} exact change-set/immutability assertions passed.')
