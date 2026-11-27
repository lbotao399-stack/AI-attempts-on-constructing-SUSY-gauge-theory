import gzip,hashlib,zlib,json,sys
from decimal import Decimal as D,getcontext
from pathlib import Path
from collections import defaultdict
from statistics import mean
getcontext().prec=70
a=Path(sys.argv[1]).read_bytes();assert hashlib.sha256(a).hexdigest()=='d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806'
g=defaultdict(list)
for x in gzip.decompress(a).splitlines():
 b,crc=x.rsplit(b' ',1);assert zlib.crc32(b)==int(crc)
 r=json.loads(b,parse_float=D)
 if 224<r['step']<=448:
  ys=[]
  for w in [r['endpoints'][0],r['base'],r['endpoints'][1]]:
   weight=w['sign']*(w['log_abs_pf']-r['base']['log_abs_pf']).exp()
   ys.append(([[weight*x for x in row] for row in w['channels'][2]],weight))
  g[r['beta'],r['seed']].append(ys)
def wedge(t,s):return t[0]*s[1]-t[1]*s[0]
def variance(x):
 mu=mean(x);return mean([(v-mu)**2 for v in x])

# Split the two ordered wedge terms on each fixed disjoint (even,odd)
# lane pair, over all cross-window checkpoint combinations.
ans={}
for beta in (4,8):
 seeds=sorted(s for b,s in g if b==beta)
 assert len(seeds)==32 and all(len(g[beta,s])==7 for s in seeds)
 arr=[[] for m in range(3)]
 norm=[[] for m in range(3)]
 det=[[] for m in range(3)]
 d=[[] for m in range(3)]
 for a,b in zip(seeds[::2],seeds[1::2]):
  assert a%2==0 and b==a+1
  for A in g[beta,a]:
   for B in g[beta,b]:
    for m in range(3):
     v,wa=A[m];w,wb=B[m]
     arr[m].extend((wedge(v[1],w[2]),wedge(w[1],v[2])))
     det[m].extend((wedge(v[0],w[1]),wedge(w[0],v[1])))
     norm[m].extend((wa,wb))
     d[m].append(wa*wb)
 rows=[]
 sign_stable=sum(all((a>0)==(b>0) and (a<0)==(b<0) for b in (b,c)) for a,b,c in zip(*arr))
 for m,(ys,ds,norms) in enumerate(zip(arr,d,norm)):
  assert len(ys)==1568 and len(ds)==784 and len(norms)==1568
  p=mean([max(D(0),y) for y in ys]);n=mean([max(D(0),-y) for y in ys]);b=mean(ys)
  assert abs(p-n-b)<D('1e-68')
  z=mean(norms)
  rows.append(dict(node=m,positive_count=sum(y>0 for y in ys),negative_count=sum(y<0 for y in ys),positive=p,negative=n,raw_b=b,common_cadence_z=z,normalized_b=b/(z*z),paired_z_squared=mean(ds),relative_margin=abs(b)/(p+n),stable_ordered_summand_signs=sign_stable,raw_d=mean(det[m]),normalized_d=mean(det[m])/(z*z),positive_to_negative=p/n))
 ans[beta]=rows
print(json.dumps(ans,indent=2,default=lambda q:float(q)))
