from fractions import Fraction as Q
from collections import defaultdict
from functools import cache
from decimal import Decimal as D, localcontext, ROUND_FLOOR,ROUND_CEILING
from math import factorial,comb
import json,sys,subprocess
h,h0,N=(int(x) for x in sys.argv[1:]) if len(sys.argv)>1 else (6,5,24)
d=json.loads(subprocess.check_output([sys.executable,'native48_plaquette_anti_fixture.py',str(h),str(h0)]).decode().splitlines()[-1])
def fields(s,order,dk): # g=h²+2+2h(u+v)+2s c, marked alpha beta +.
 poly=defaultdict(Q)
 for n in range(order,N+1):
  m=n-order
  b=Q((2*n if dk else 1)*factorial(n),4**n*factorial(n)*factorial(n+1)*factorial(m))
  for j in range(m+1):
   for l in range(m-j+1):
    z=b*comb(m,j)*comb(m-j,l)*(h*h+2)**(m-j-l)*(2*h)**j*(2*s)**l
    for i in range(j+1):poly[(i,j-i,l)]+=z*comb(j,i)
 return poly
def simple(dk):
 z={}
 for l in range(N+1):
  z[0,0,l]=sum(Q((2*n if dk else 1)*comb(n,l)*2**(n-l)*(-2)**l,4**n*factorial(n)*factorial(n+1)) for n in range(l,N+1))
 return z
def prod(A,B):
 C=defaultdict(Q)
 for (i,j,k),u in A.items():
  if u:
   for (x,y,z),v in B.items():
    if v:C[i+x,j+y,k+z]+=u*v
 return C
def add(A,B):
 C=defaultdict(Q,A)
 for k,v in B.items():C[k]+=v
 return C
def pd(A,B):
 return prod(A[0],B[0]),add(prod(A[1],B[0]),prod(A[0],B[1]))
mk=lambda order:tuple(fields(1,order,i) for i in range(2))
rot1={(1,0,0):-2*h,(0,0,1):-2}
rot2={k:Q(4*v,3) for k,v in {(0,0,0):h*h+1,(2,0,0):-h*h,(0,1,0):2*h,(1,0,1):-2*h,(0,0,2):-1}.items() if v}
Z=tuple(simple(i) for i in range(2)); main=pd(mk(0),Z)
T1=pd(mk(1),(rot1,{}));T2=pd(mk(2),(rot2,{}))
rot=pd(tuple(add(a,b) for a,b in zip(T1,T2)),Z)
def integrate(mode):
 with localcontext() as c:
  c.prec=75;c.rounding=mode
  q=lambda r:D(r.numerator)/D(r.denominator)
  def unary(dk):
   return [sum(D((2*n if dk else 1)*comb(n,j)*(h0*h0+1)**(n-j)*(2*h0)**j)/D(4**n*factorial(n)*factorial(n+1)) for n in range(j,N+1)) for j in range(N+1)]
  def mul(a,b):
   x=[D(0)]*(len(a)+len(b)-1)
   for i,v in enumerate(a):
    for j,w in enumerate(b):x[i+j]+=v*w
   return x
  g=unary(0);u=[D(1)]
  for _ in range(5):u=mul(u,g)
  uk=[6*x for x in mul(u,unary(1))];u=mul(u,g)
  @cache
  def beta(p,h):
   if p%2:return D(0)
   if p:return beta(p-2,h)*D(p-1)/D(p+2*h+2)
   if h:return beta(0,h-1)*D(2*h+1)/D(2*h+2)
   return D(1)
  @cache
  def m(k,p,h):
   return sum(v*beta(p+j,h) for j,v in enumerate((u,uk)[k]) if (p+j)%2==0)
  @cache
  def joint(i,j,l,k):
   return sum(D(comb(l,2*s))*m(k,i+l-2*s,s)*m(0,j+l-2*s,s)/D(2*s+1) for s in range(l//2+1))
  def ev(poly,k):
   vals=[D(0),D(0)]
   for ijl,v in poly.items():
    if v:vals[v<0]+=q(abs(v))*joint(*ijl,k)
   return vals
  # symmetry q,r baseline: for the asymmetric s-Hessian insertion, derivative from
  # the two sites cannot be doubled unless sum symmetrized, so do both terms.
  def four(pair):
   b0=ev(pair[0],0);b1=ev(pair[1],0)
   a=ev(pair[0],1)
   b=ev({(j,i,l):v for (i,j,l),v in pair[0].items()},1)
   return b0,[x+y+z for x,y,z in zip(a,b,b1)]
  return four(main)+four(rot)
L=integrate(ROUND_FLOOR);H=integrate(ROUND_CEILING)
M,Mk,S,Sk=[(Q(a[0])-Q(b[1]),Q(b[0])-Q(a[1])) for a,b in zip(L,H)]
from native48_rational_gram_api import div,times,plus,neg
f=div(plus(Sk,neg(times(div(S,M),Mk))),M)
def enc(z):
 D0=10**14
 return [str(Q(z[0]*D0//1,D0)),str(Q(-(-z[1]*D0//1),D0))]
n=N+1
# max |A|≤8, raw unit directional derivative and its k-mixed bound.
tail=Q(8*n**3*16**n,factorial(n)*factorial(n+1))/(1-Q(16,(n+1)*(n+2))*Q(n+1,n)**3)
E=10**7*tail
true=(f[0]-E,f[1]+E)
from native48_polymer import edge,neighbors
V={tuple(q) for q,v in d['fixed']}
K={edge(q,z)[0] for q in V for z in neighbors(q)}
eta=Q(96,10**6); radius=Q(1,10**6)
robust=true[1]+eta*(5+4*(112+eta))+4*eta*eta*(113+eta)
mass=Q(1,3**(2*len(K)))*(radius**3/10)**len(V)
if (h,h0,N)==(6,5,24):
 assert robust<-Q(67,100) and mass>Q(1,10**1340)
print(json.dumps(dict(fixture=d,degree=N,raw_trunc=[enc(z) for z in (M,Mk,S,Sk)],
 mixed_truncated=enc(f),mixed_with_bound=enc(true),response_tail=str(E),true_negative=(true[1]<0),
 restored_exterior_count=len(V),unique_spokes_incident_to_exterior=len(K),open_cell_upper_flow=str(robust),actual_cell_probability_lower_descriptive='>1e-1340',sign_only_native_single_channel=True),indent=2))
