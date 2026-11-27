from decimal import Decimal as D, localcontext, ROUND_FLOOR,ROUND_CEILING
from collections import Counter,defaultdict
from functools import cache
from math import factorial,comb
from fractions import Fraction as Q
from pathlib import Path
import json
packet=json.loads(Path(__file__).with_name('native48_overlap_contract.json').read_text())
a,b=map(tuple,packet['benchmark_block']);x=tuple(packet['benchmark_boundary_changed'])
N=15
import sys
fixture=sys.argv[1] if len(sys.argv)>1 else 'balanced'
cut={star:[(tuple(e),v) for e,v in es] for star,es in packet['benchmark_native_cut'].items()}
fields={}
for k,es in cut.items():
 inc=sum(e in (a,b) for e,sg in es)
 changed=any(e==x for e,sg in es)
 fields[k]=(1 if changed else 0) if inc==2 else (2 if changed else 1)
if fixture=='aligned':
 assignment={e:1 for es in cut.values() for e,sg in es if e not in (a,b,x)}
else:
 todo=sorted({e for es in cut.values() for e,sg in es if e not in (a,b,x)})
 I={e:[(k,sg) for k,es in cut.items() for f,sg in es if e==f] for e in todo}
 todo.sort(key=lambda e:(-len(I[e]),e))
 left=Counter(k for e in todo for k,sg in I[e]); want=fields.copy(); assignment={}
 def find(i):
  if i==len(todo):return True
  e=todo[i]; js=I[e]
  for k,sg in js:left[k]-=1
  for v in (-1,1):
   for k,sg in js:want[k]-=sg*v
   if all(abs(want[k])<=left[k] and (want[k]-left[k])%2==0 for k,sg in js) and find(i+1):
    assignment[e]=v;return True
   for k,sg in js:want[k]+=sg*v
  for k,sg in js:left[k]+=1
  return False
 assert find(0)
def terms(flip):
 out=[]
 for star,edges in packet['benchmark_native_cut'].items():
  ed=[(tuple(e),s) for e,s in edges]
  inc=tuple(v for v in (a,b) if any(z==v for z,s in ed))
  assert all(s==1 for e,s in ed if e in inc)
  h=sum(s*(flip if e==x else assignment[e]) for e,s in ed if e not in inc)
  assert h>=0
  out.append((inc,h))
 assert Counter(map(lambda x:len(x[0]),out))=={1:12,2:2}
 return out
def mono(A,B):
 out=[D(0)]*(len(A)+len(B)-1)
 for i,v in enumerate(A):
  for j,w in enumerate(B):out[i+j]+=v*w
 return out
def single(h):
 K=[D(0)]*(N+1)
 for n in range(N+1):
  den=D(4**n*factorial(n)*factorial(n+1))
  for j in range(n+1):
   K[j]+=D(comb(n,j)*(h*h+1)**(n-j)*(2*h)**j)/den
 return K
def shared(h):
 P=defaultdict(D)
 for n in range(N+1):
  den=D(4**n*factorial(n)*factorial(n+1))
  for j in range(n+1):
   for l in range(n-j+1):
    P[j,l]+=D(comb(n,j)*comb(n-j,l)*(h*h+2)**(n-j-l)*(2*h)**j*2**l)/den
 return P
def calc(flip,rounding):
 with localcontext() as ctx:
  ctx.prec=70;ctx.rounding=rounding
  A=[D(1)];B=[D(1)];C={(0,0):D(1)}
  for nodes,h in terms(flip):
   if nodes==(a,):A=mono(A,single(h))
   elif nodes==(b,):B=mono(B,single(h))
   else:
    T=shared(h);O=defaultdict(D)
    for (j,l),v in C.items():
     for (k,m),w in T.items():O[j+k,l+m]+=v*w
    C=O
  @cache
  def base(n,h):
   if n%2:return D(0)
   if n:return base(n-2,h)*D(n-1)/D(n+2*h+2)
   if h:return base(0,h-1)*D(2*h+1)/D(2*h+2)
   return D(1)
  @cache
  def mom(site,n,h):
   T=A if site==0 else B
   return sum(v*base(n+j,h) for j,v in enumerate(T) if (n+j)%2==0)
  val=[D(0)]*3
  for (j,l),v in C.items():
   for h in range(l//2+1):
    f=v*D(comb(l,2*h))/D(2*h+1)
    r=l-2*h
    for i in range(j+1):
     g=f*D(comb(j,i))
     x,y=i+r,j-i+r
     u,v0=mom(0,x,h),mom(1,y,h)
     val[0]+=g*u*v0
     val[1]+=g*mom(0,x+1,h)*v0
     val[2]+=g*u*mom(1,y+1,h)
  return tuple(val)
def tail(n):
 t=Q(16**(n+1),factorial(n+1)*factorial(n+2))
 return t/(1-Q(16,(n+2)*(n+3)))
eps=tail(N)
rel=(1+eps)**14-1
assert rel<Q(4,10**8)
def calc_box(s):
 a=tuple(map(Q,calc(s,ROUND_FLOOR))); b=tuple(map(Q,calc(s,ROUND_CEILING)))
 assert all(0<x<=y for x,y in zip(a,b))
 return ((a[0],b[0]*(1+rel)),(a[1]/b[0]-rel,b[1]/a[0]+rel),(a[2]/b[0]-rel,b[2]/a[0]+rel))
az,bz=calc_box(1),calc_box(-1)
dif=[(u[0]-v[1],u[1]-v[0]) for u,v in zip(az[1:],bz[1:])]
w1=Q(1,2)*sum(max(x,-y,Q()) for x,y in dif)
tv=Q(1,2)*max(max(x,-y,Q()) for x,y in dif)
if fixture=='balanced':
 assert w1>Q(65611,10**6) and tv>Q(56979,10**6)
def enc(x):
 T=10**14
 return [str(Q(T*x[0]//1,T)),str(Q(-(-T*x[1]//1),T))]
print(json.dumps(dict(degree=N,ratio_score_rel_error=str(rel),
 plus=dict(Z=enc(az[0]),q0=enc(az[1]),r0=enc(az[2])),
 minus=dict(Z=enc(bz[0]),q0=enc(bz[1]),r0=enc(bz[2])),
 coordinate_differences=[enc(i) for i in dif],TV_strict_lower=str(tv),hamming_W1_strict_lower=str(w1),
 full_m4_cut=True,fixture=fixture,exterior_signed_scalars=sorted(assignment.items()),factor_fields_plus=[(nodes,h) for nodes,h in terms(1)],factor_fields_minus=[(nodes,h) for nodes,h in terms(-1)]),indent=2))
