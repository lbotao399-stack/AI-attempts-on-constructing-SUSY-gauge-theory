"""Exact weighted same-b tier. Not a complete b or q sign."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
def sha(p):
 return sha256(Path(p).read_bytes()).hexdigest()
p='fifth-spin2-outer-q28.json'
assert sha(p)=='80420acf16276574bf2e1cb99d625bd16876dd32709eb3b486af62cd0581fdff'
j=json.loads(Path(p).read_text());deck=j['groups'][0]['rows']
def mul(x,y):
 z=[a*b for a in x for b in y];return [min(z),max(z)]
def enc(r):return dict(exact=list(map(str,r)),display=list(map(float,r)))
record=[]
for i,row in enumerate(deck):
 f=f'fifth-spin2-outer-q28-tier0-q{i}-final.json';x=json.loads(Path(f).read_text())
 assert x['rows']==112 and x['actual_geometries']==104832 and x['independent_direct60_comparisons']==36
 s=list(x['shards'].items());assert len(s)==1 and s[0][0]==f'fifth-spin2-outer-q28-tier0-q{i}-native.jsonl'
 assert s[0][1]['sha']==sha(s[0][0])
 w=list(map(F,row['weight_exact']));assert w[0]>0
 y={k:mul(w,list(map(F,x[k]['exact'])))for k in ['M0','M1','cut_weighted_low','cut_remaining','complete_degree60']}
 record.append(dict(node=i,weight=enc(w),conditionals={k:x[k]['display']for k in y},weighted={k:enc(z)for k,z in y.items()},final_sha=sha(f),cells=x['actual_geometries'],seconds=s[0][1]['sec']))
M={}
for k in record[0]['weighted']:
 z=[list(map(F,r['weighted'][k]['exact']))for r in record];M[k]=enc(list(map(sum,zip(*z))))
kernel=Path('fifth-spin2-full-kernel.json')
assert sha(kernel)=='855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7'
wmax=F(j['groups'][0]['positive_weight_exact'][1])
err=wmax*F(json.loads(kernel.read_text())['exact_degree60_raw_error_upper'])
lo,hi=map(F,M['complete_degree60']['exact'])
print(json.dumps(dict(status='TRUE_OUTER_Q_TIER0_WEIGHTED_E07_PARTIAL_ONLY',b0=j['b0'],complete_rh_and_w_each_q=True,
 total_q_rows=7,total_native_cells=sum(r['cells']for r in record),total_independent_direct60_comparisons=252,
 weight_display=j['groups'][0]['positive_weight_display'],not_q_probability_region=True,results=M,
 tier_true_kernel_bound=enc([lo-err,hi+err]),remaining_q_tiers=[1, 2, 3],no_outer_sign_claim=True,records=record)))
