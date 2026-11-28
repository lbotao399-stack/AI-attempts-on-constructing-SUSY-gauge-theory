"""Strict original E07 merger for full native k=1 and known weighted k=0+1."""
import json,sys
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
def sha(p):return sha256(p.read_bytes()).hexdigest()
def js(p,h):
 assert sha(p)==h, p
 return json.loads(p.read_bytes())
rows={};shards={}
for p in map(Path,sys.argv[1:]):
 zs=[json.loads(z) for z in p.read_text().splitlines()]
 s=zs.pop();a,b=s['first'],s['last']
 assert s['status']=='NATIVE_K1_DIRECTED_SHARD' and 0<=a<b<=1536
 assert s['shared_rh_bases']==936 and s['geometries']==(b-a)*936
 assert [z['row'] for z in zs]==list(range(a,b)) and not (set(rows)&set(range(a,b)))
 lo,hi=map(F,s['exact']);acc=[F(0),F(0)]
 for z in zs:
  l,h=map(F,z['exact'])
  assert l<=h and 0<=z['inv_defect']<1/20 and 0<=z['det_defect']<2**-18
  acc[0]+=l;acc[1]+=h;rows[z['row']]=l,h,z['inv_defect'],z['det_defect']
 assert lo<=acc[0]<=acc[1]<=hi
 shards[p.name]={'sha256':sha(p),'seconds':s['seconds'],'range':[a,b]}
assert sorted(rows)==list(range(1536))
l1,h1=[sum(z[j] for z in rows.values()) for j in (0,1)]
old=js(Path('fifth-spin2-unit-k0-final.json'),'7069c34148e2c4dd805889e463b59b6d296d42e8d5f6778b7a63ef21c42a2a18')
l0,h0=map(F,old['exact'])
ker=js(Path('fifth-spin2-full-kernel.json'),'855754df0fc6fa8c3c02171d573d4e632562c28f123d8c1600f53765d8a55dd7')
c0,c1=map(F,ker['exact_degree60_coefficients_in_order'][:2]);assert c0>0 and c1>0
vl,vh=c0*l0+c1*l1,c0*h0+c1*h1
trunc=F(ker['exact_degree60_raw_error_upper']); required=max(F(0),-vh-trunc)
print(json.dumps(dict(status='ACTUAL_COMPLETE_ORIGINAL_K1_NOT_FULL_SHARED_FACE',rows=len(rows),cells=len(rows)*936,
 exact=list(map(str,(l1,h1))),display=list(map(float,(l1,h1))),width=float(h1-l1),sign='negative' if h1<0 else 'positive' if l1>0 else 'unknown',
 original_degree60_c0c1_display=list(map(float,(c0,c1))),known_c0_M0_plus_c1_M1_exact=list(map(str,(vl,vh))),
 known_c0_M0_plus_c1_M1_display=list(map(float,(vl,vh))),first_missing_k=2,
 truncation_raw_error_upper=float(trunc),remaining_positive_needed_for_nonnegative_full_display=float(required),remaining_positive_needed_for_nonnegative_full_exact=str(required),
 max_inverse_defect=max(z[2] for z in rows.values()),max_det_defect=max(z[3] for z in rows.values()),shards=shards)))
