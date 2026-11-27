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
   ys.append(([[weight*x for x in row] for row in w['channels'][2][1:]],weight))
  g[r['beta'],r['seed']].append(ys)
def wedge(t,s):return t[0]*s[1]-t[1]*s[0]
def variance(x):
 mu=mean(x);return mean([(v-mu)**2 for v in x])
ans={}
for beta in (4,8):
 seeds=sorted(s for b,s in g if b==beta)
 assert len(seeds)==32
 assert all(len(g[beta,s])==7 for s in seeds)
 mu={s:[[[mean([r[m][0][k][j] for r in g[beta,s]]) for j in range(2)] for k in range(2)] for m in range(3)] for s in seeds}
 rows=[]
 # Disjoint pairs are adjacent seeds modulo the actual beta strata: one cold, one hot each.
 for a,b in zip(seeds[::2],seeds[1::2]):
  assert a%2==0 and b==a+1
  l,r=mu[a],mu[b]
  rows.append([(wedge(l[m][0],r[m][1])+wedge(r[m][0],l[m][1]))/2 for m in range(3)])
 L,M,R=map(list,zip(*rows))
 dL,dM,dR=map(mean,(L,M,R))
 u=[y-x for x,y in zip(L,R)]
 vL,vR,vP=variance(L),variance(R),variance(u)
 cov=(vL+vR-vP)/2
 h=D(beta)/5184
 lin=(dR-dL)/2;quad=(dR+dL)/2-dM
 points=[dL,dR]
 if quad and abs(-lin/(2*quad))<1:points.append(dM-lin**2/(4*quad))
 wmean=[mean([r[m][1] for s in seeds for r in g[beta,s]]) for m in range(3)]
 normal=[q/w**2 for q,w in zip((dL,dM,dR),wmean)]
 ans[beta]=dict(wmean=wmean, normalized_numerator=normal, normalized_secant_x=(normal[-1]-normal[0])/(2*h), cubic_threshold_x=abs(max(points))*9*D(3).sqrt()/h**3,pairs=16,B=[dL,dM,dR],secant_x=(dR-dL)/(2*h),quadratic_second_x=2*quad/h**2, interpolant_max=max(points),mean_Cov=cov, paired_vs_naive=vP/(vL+vR),naive_var=vL+vR,paired_var=vP, both_slopes=[(dM-dL)/h,(dR-dM)/h],vertex=-lin/(2*quad))
print(json.dumps(ans,indent=2,default=lambda q:float(q)))

