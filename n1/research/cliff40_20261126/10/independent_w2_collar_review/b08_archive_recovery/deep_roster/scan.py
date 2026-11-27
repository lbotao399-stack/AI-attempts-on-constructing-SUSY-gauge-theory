import argparse,gzip,hashlib,json,zlib
from collections import defaultdict
from decimal import Decimal as R,getcontext
from itertools import permutations
from pathlib import Path
from statistics import mean
getcontext().prec=70
p=argparse.ArgumentParser();p.add_argument('raw',type=Path);a=p.parse_args()
data=a.raw.read_bytes(); sha=hashlib.sha256(data).hexdigest()
assert sha=='29857f3a0def7148401516dab5439ac4c73aec3174626d64c1bacaf11deb9ee0'
rows=defaultdict(list)
for l in gzip.decompress(data).splitlines():
 b,c=l.rsplit(b' ',1);assert zlib.crc32(b)==int(c)
 r=json.loads(b,parse_float=R)
 assert r['step']==32*len(rows[r['seed']]) and r['N']==6 and r['t']==2 and r['source_sites']==[0,21,111,126] and r['beta']==8
 rows[r['seed']].append(r)
assert len(rows)==12 and all(len(r)==65 for r in rows.values())
def wedge(x,y):return x[0]*y[1]-x[1]*y[0]
def analyze(seeds,a,b):
 mu={}
 for i in seeds:
  vals=[]
  for r in rows[i]:
   if not a<r['step']<=b:continue
   x=[]
   for e in (r['endpoints'][0],r['base'],r['endpoints'][1]):
    w=e['sign']*(e['log_abs_pf']-r['base']['log_abs_pf']).exp()
    x.append((w,[[w*z for z in y] for y in e['channels'][2]]))
   vals.append(x)
  mu[i]=[(mean([r[m][0] for r in vals]),[[mean([r[m][1][k][j] for r in vals]) for j in range(2)] for k in range(3)]) for m in range(3)]
 out={}
 for typ in ('cold','hot','balanced'):
  q=[]
  for i in range(3):
   z={k:v[i][0] for k,v in mu.items()}
   x={k:v[i][1] for k,v in mu.items()}
   pair=defaultdict(list)
   for u,v in permutations(seeds,2):
    pair[u%2,v%2].append((wedge(x[u][0],x[v][1]),wedge(x[v][1],x[u][2])))
   strata={'cold':[(0,0)],'hot':[(1,1)],'balanced':[(0,0),(0,1),(1,0),(1,1)]}[typ]
   raw=[mean([mean([p[k] for p in pair[s]]) for s in strata]) for k in range(2)]
   Z=mean([z[s] for s in seeds if typ=='balanced' or s%2==int(typ=='hot')])
   q.append(dict(D=raw[0]/Z**2 if Z else None,B=raw[1]/Z**2 if Z else None,Z=Z))
  out[typ]=dict(nodes=q,secant_B_x=(q[2]['B']-q[0]['B'])*324 if q[2]['B'] is not None and q[0]['B'] is not None else None)
 return out
out=[]
for s in ('-0.625','-0.75','-0.875'):
 seeds=[i for i,r in sorted(rows.items()) if r[0]['base']['m']==R(s)]
 assert len(seeds)==4 and sum(i%2 for i in seeds)==2
 for a,b in ((0,1024),(1024,2048)):
  out.append(dict(center=s,seeds=seeds,window=[a+1,b],strata=analyze(seeds,a,b)))
print(json.dumps(dict(raw_sha256=sha,rows=out),indent=2,default=float))

