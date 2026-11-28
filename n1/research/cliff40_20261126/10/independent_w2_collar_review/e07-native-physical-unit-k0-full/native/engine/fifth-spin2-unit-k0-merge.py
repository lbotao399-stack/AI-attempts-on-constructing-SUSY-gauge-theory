"""Merge frozen native unit k=0 checkpoint shards. Fails for incomplete coverage."""
import json, sys
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
assert len(sys.argv)>1
out={};checks={};times=[]
for path in map(Path,sys.argv[1:]):
 records=[json.loads(z) for z in path.read_text().splitlines()]
 s=records.pop()
 assert s['status']=='NATIVE_K0_DIRECTED_SHARD'
 i,j=s['first'],s['last']
 assert s['shared_rh_bases']==936 and s['geometries']==936*(j-i)
 assert [z['row'] for z in records]==list(range(i,j))
 assert not (set(out)&set(range(i,j)))
 part=[F(0),F(0)]
 for z in records:
  lo,hi=map(F,z['exact'])
  assert lo<=hi and 0<=z['inv_defect']<1/20 and 0<=z['det_defect']<2**-18
  out[z['row']]=(lo,hi)
  part[0]+=lo;part[1]+=hi
 zlo,zhi=map(F,s['exact']);assert zlo<=part[0]<=part[1]<=zhi
 checks[path.name]=sha256(path.read_bytes()).hexdigest();times.append(s['seconds'])
assert sorted(out)==list(range(896))
a,b=map(sum,zip(*(out[i] for i in range(896))))
prior=Path('fifth-spin2-cubic-total.json')
assert sha256(prior.read_bytes()).hexdigest()=='52fce943f77abd5ce975f3da9735b226e595d72963ebcf1127c9de739ccf40bd'
u,v=map(F,json.loads(prior.read_text())['native_spatial_all_degrees_le3_plus_pure_quartic_exact'])
rem=(a-v,b-u)
print(json.dumps(dict(higher_mixed_exact=list(map(str,rem)),higher_mixed_display=list(map(float,rem)),status='CERTIFIED_ACTUAL_DOMINANT_H_FULL_UNSCALED_K0_ONLY',rows=len(out),cells=896*936,
 exact=[str(a),str(b)],display=[float(a),float(b)],width=float(b-a),sign='negative' if b<0 else 'positive' if a>0 else 'unknown',
 shard_seconds=times,shard_hashes=checks,not_full_shared_face_kernel=True)))
