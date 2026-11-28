from fractions import Fraction as F
from itertools import product
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse,json,time
p=argparse.ArgumentParser();p.add_argument('native_bulk',type=Path);p.add_argument('--couplings-json',type=Path);a=p.parse_args()
d=a.native_bulk.read_bytes()
assert sha256(d).hexdigest()=='c7b60af1d6a77a521299102cf0076a5622c4b547474a06b906689e083caa7f8c'
assert json.loads(d)['exact_geometry']['seam_Ising_edges']==648
Tbits=192; scale=1<<Tbits
def lo(x):x=F(x);return F(x.numerator*scale//x.denominator,scale)
def hi(x):return -lo(-F(x))
def add(a,b):return lo(a[0]+b[0]),hi(a[1]+b[1])
def mul(a,b):
 assert min(a+b)>=0
 return lo(a[0]*b[0]),hi(a[1]*b[1])
def expbox(v):
 v=F(v)
 if v<0:
  a,b=expbox(-v);return lo(1/b),hi(1/a)
 k=0
 while v>F(1,2):v/=2;k+=1
 f=F(1); s=f
 for j in range(1,100):
  f*=v/j;s+=f
 x=lo(s);y=hi(s+2*f*v/100)
 for _ in range(k):x,y=lo(x*x),hi(y*y)
 return x,y
def rootup(x,n):
 assert x>=0
 w=(x.numerator*scale**n+x.denominator-1)//x.denominator
 if n==2:return F(isqrt(w)+1,scale)
 l,h=0,1<<((w.bit_length()+n-1)//n)
 while h-l>1:
  z=(h+l)//2
  if z**n>=w:h=z
  else:l=z
 return F(h,scale)
N=6; X=list(product(range(N),repeat=3)); NS=len(X); IDs={x:i for i,x in enumerate(X)}
mv=lambda p,d:tuple((v+(i==d))%N for i,v in enumerate(p))
E=[(IDs[x],IDs[mv(x,d)]) for x in X for d in range(3)]
assert NS==216 and len(E)==648
order=sorted(range(648),key=lambda i:sha256(f'E07:0:{i}'.encode()).digest())
def tree(order):
 p=list(range(NS))
 def find(x):
  while x!=p[x]:p[x]=p[p[x]];x=p[x]
  return x
 out=[]
 for i in order:
  x,y=map(find,E[i])
  if x!=y:p[x]=y;out.append(i)
 return out
def sitesign(J):
 T=tree(order); g={0:1}
 while len(g)<NS:
  for i in T:
   u,v=E[i];s=1 if J[i]>=0 else -1
   if u in g:g[v]=g[u]*s
   elif v in g:g[u]=g[v]*s
 return [J[i]*g[u]*g[v] for i,(u,v) in enumerate(E)]
def getpath(ad,u,v):
 p={u:(None,None)}; stack=[u]
 while v not in p:
  x=stack.pop()
  for y,e in ad[x]:
   if y not in p:p[y]=(x,e); stack.append(y)
 out=[]
 while v!=u:
  v,e=p[v];out.append(e)
 return out
def mult_upper(series):
 s=F(1)
 for x in series:s=hi(s*x)
 return s
def tree_bound(J):
 P=[e for e in order if J[e]>0]
 T1=tree(P);T2=tree([i for i in P if i not in set(T1)])
 T=[x for x in [T1,T2] if len(x)==NS-1]
 if not T:return None
 r=len(T); bad=[i for i in range(648) if J[i]<0]
 B=sum(-J[i] for i in bad)
 eplus=expbox(2*B)[1]
 vals=[];maxp=F(0)
 for tr in T:
  adj=[[] for u in X]
  for i in tr:
   u,v=E[i];adj[u].append((v,i));adj[v].append((u,i))
  w={e:expbox(-2*r*J[e])[1] for e in tr}
  ps={e:hi(z/(1+z)) for e,z in w.items()}
  assert max(ps.values())<=F(1,2)
  psum=F(0)
  for i in bad:
   q=F(0)
   for e in getpath(adj,*E[i]):q=min(F(1,2),hi(q+ps[e]-2*q*ps[e]))
   psum+=q
  psum=min(1,psum);maxp=max(maxp,psum)
  vals.append(hi(mult_upper(1+w[e] for e in tr)*(1+(eplus-1)*psum)))
 bound=vals[0] if r==1 else rootup(vals[0]*vals[1],2)
 return r,bound,maxp
def cycle_partition(J):
 assert len(J)==6
 a=(((F(1),F(1)),(F(0),F(0))),((F(0),F(0)),(F(1),F(1))))
 for j in J:
  e,f=expbox(j),expbox(-j)
  a=tuple(tuple(add(mul(row[0],col[0]),mul(row[1],col[1])) for col in ((e,f),(f,e))) for row in a)
 v=add(a[0][0],a[1][1])
 return lo(v[0]/64),hi(v[1]/64)
def axis_upper(J):
 Z=(F(1),F(1))
 for k in range(3):
  for x in X:
   if x[k]:continue
   y=x; R=[]
   for t in range(6):
    R.append(3*J[3*IDs[y]+k]);y=mv(y,k)
   Z=mul(Z,cycle_partition(R))
 return rootup(Z[1],3)
def interval(J,reference=None):
 J=list(map(F,J))
 if reference is None:J=sitesign(J)
 else:J=[J[i]*reference[u]*reference[v] for i,(u,v) in enumerate(E)]
 val=sum(J); tr=tree_bound(J)
 base=F(1,2**(NS-1))
 if tr is None:
  eb=expbox(val)[0]
  return {'kind':'axis','E_ref':val,'R_lo':F(1),'R_hi':axis_upper(J)/(base*eb)}
 return {'kind':'tree','E_ref':val,'R_lo':F(1),'R_hi':tr[1],'trees':tr[0],'max_bad_cut_prob':tr[2]}
def interval_signed_product(x,y):
 v=[a*b for a in x for b in y];return lo(min(v)),hi(max(v))
assert interval_signed_product((F(-3),F(-2)),(F(1),F(2)))==(F(-6),F(-2))
if a.couplings_json:
 dat=json.loads(a.couplings_json.read_text()); J=dat['couplings']; ref=dat.get('reference')
 assert len(J)==648 and (ref is None or (len(ref)==216 and all(q in [-1,1] for q in ref)))
 box=[tuple(map(F,x)) if isinstance(x,list) else (F(x),F(x)) for x in J]
 assert all(-8<=l<=u<=8 for l,u in box)
 r=sum((u-l)/2 for l,u in box)
 out=interval([(l+u)/2 for l,u in box],ref)
 low=lo(out['R_lo']*expbox(-r)[0]); high=hi(out['R_hi']*expbox(r)[1])
 print(json.dumps(dict(kind=out['kind'],factor='exp(E_ref)*2^-215',E_ref=str(out['E_ref']),R_lo=str(low),R_hi=str(high),coupling_l1_radius=str(r))))
 raise SystemExit
start=time.monotonic()
flat=[8]*648; un=interval(flat)
assert (un['kind'],un['trees'])==('tree',2) and un['R_hi']-1<F(3,10**12)
# Native lift-gradient with arbitrary deterministic site reference (no randomness).
gs=[(-1 if (i*7)%13<6 else 1) for i in range(NS)]
tw=[8*gs[u]*gs[v] for u,v in E]
bal=interval(tw);assert bal==un
de=list(flat);de[0]=-8
# Actual one closing Wilson bond sign defect (z5 sign only); physical reference all plus.
dd=interval(de,[1]*NS)
assert dd['trees']==2 and dd['R_hi']-1<F(1,10**5)
# Brute positive 6-spin reference exactly encloses native one-cycle support.
seq=list(map(F,[8,-1,3,-2,5,-8]));cy=cycle_partition(seq)
br=(F(0),F(0))
for s in product([-1,1],repeat=6):br=add(br,expbox(sum(seq[j]*s[j]*s[(j+1)%6] for j in range(6))))
br=(lo(br[0]/64),hi(br[1]/64))
assert max(cy[0],br[0])<=min(cy[1],br[1])
sparse=[0]*648
for t in range(6):sparse[IDs[(t,0,0)]*3]=seq[t]
assert axis_upper(sparse)>=cy[0]
print(json.dumps(dict(beta8_full_uniform=dict(E_ref=int(un['E_ref']),relative_width=float(un['R_hi']-1),trees=un['trees']),native_balanced_gradient_identical=True,beta8_single_defect=dict(E_ref=int(dd['E_ref']),relative_width=float(dd['R_hi']-1),max_bad_path_disagreement=float(dd['max_bad_cut_prob']),trees=dd['trees']),native_6_cycle_positive_replay=[float(cy[0]),float(cy[1])],native_big_general_bound='safe if wide',elapsed_seconds=time.monotonic()-start)))
