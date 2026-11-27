import gzip,json,hashlib,zlib,sys
from pathlib import Path
from collections import Counter,defaultdict
from math import comb
import numpy as np
p=Path(sys.argv[1])
sys.path.insert(0,str(p))
from wilson_gauge import geometry,curvature
a=(p/'ward-a8-first.rows.gz').read_bytes()
assert hashlib.sha256(a).hexdigest()=='d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806'
r=defaultdict(dict)
for l in gzip.decompress(a).splitlines():
 x,k=l.rsplit(b' ',1);assert zlib.crc32(x)==int(k)
 n=json.loads(x)
 assert n['step'] not in r[n['seed']]
 r[n['seed']][n['step']]=n
cursor={s:0 for s in r}
anc=json.loads((p/'bounded_checkpoint_receipt.json').read_text())
for e in anc['leading_checkpoints']+[anc['ambiguity']]:
 cursor[e['seed']]=max(cursor[e['seed']],e['step'])
j=(p/'one_reject_frontier_receipt.json').read_bytes()
d=json.loads(j); assert len(d)==27 and len({(x['seed'],x['step']) for x in d})==27
elig={(s,c+32) for s,c in cursor.items() if c+32 in r[s] and r[s][c+32]['accepted']==31}
assert set((x['seed'],x['step']) for x in d)==elig
geo=geometry(6); mismatch=0; vector=[]
for x in d:
 s,t=x['seed'],x['step']
 assert x['hypotheses']==32 and x['selected_rejections']==[x['best'][1]]
 assert x['status']=='UNIQUE_NUMERICAL' and x['best'][0]<1e-12<x['second'][0]
 u=np.load(p/f'frontier-{s}-{t}.npy',allow_pickle=False)
 assert u.shape==(1296,4,4) and np.isfinite(u).all()
 assert hashlib.sha256(np.ascontiguousarray(u,dtype='<f8').tobytes()).hexdigest()==x['best'][2]
 dp=abs(curvature(u,geo)[1]/(6*len(u))-r[s][t]['base']['plaquette_price'])
 assert dp==x['best'][0],(s,t,dp,x['best'][0])
 mismatch=max(mismatch,dp)
 vector.append((x['second'][0],s,t,x['best'][0],x['best'][1],x['second'][1]))
 cursor[s]=t
def next_cost(skip_forced):
 z=[]
 for s,t in sorted(cursor.items()):
  t+=32
  if skip_forced:
   while t in r[s] and r[s][t]['accepted'] in (0,32):t+=32
  if t not in r[s]:continue
  a=r[s][t]['accepted']
  z.append((min(a,32-a),s,t))
 return z
f=next_cost(False);g=next_cost(True)
print(json.dumps(dict(primary_receipt_sha=hashlib.sha256(j).hexdigest(),checked=len(d),max_error=mismatch,nearest_rejected_guesses=sorted(vector)[:4],exact_zero_matches=sum(x['best'][0]==0 for x in d),sweeps_recorded=sum(x['proposal_sweeps'] for x in d),now=dict(Counter(x[0] for x in f)),after_traversing_forced=dict(Counter(x[0] for x in g)),next_one=[x for x in f if x[0]==1],lookahead_one=[x for x in g if x[0]==1]),indent=2))

