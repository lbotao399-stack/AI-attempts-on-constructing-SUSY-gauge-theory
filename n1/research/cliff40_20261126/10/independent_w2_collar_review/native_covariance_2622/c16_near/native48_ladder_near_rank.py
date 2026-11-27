from fractions import Fraction as Q
from math import comb,factorial
from collections import Counter
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
import json
base=(4,6,5,3)
T=[((base[0]+i)%16,(base[1]-i)%16,*base[2:]) for i in range(16)]
S=[(x,y,z+2,t) for x,y,z,t in T]
ALL=set(T+S)
def mark(o,z):
 e=edge(o,z)[0]
 return (1 if e[:4]==o else -1)*int(R[0].get(e,0))
def sig(o,z):
 e=edge(o,z)[0]
 return qsign(e[:4],e[4],0,1)
records=[]; near={}; Ns=[15,0,1,2]
for rail,X in enumerate((T,S)):
 for i,j in zip(Ns,Ns[1:]):
  u,v=X[i],X[j]
  O=set(neighbors(u))&set(neighbors(v))
  assert len(O)==2
  upper=0;rec=[]
  for o in sorted(O):
   Z=set(neighbors(o));assert Z&ALL=={u,v}
   h=sum(sig(o,z) for z in Z-{u,v})
   assert abs(h)<=6
   mk=[(z,mark(o,z),sig(o,z)) for z in Z if mark(o,z)]
   upper+=len(mk)
   rec.append(dict(odd=o,h=h,alpha=sig(o,u),beta=sig(o,v),marked_links=sorted(mk),
                   raw_frozen_links=sorted([(z,sig(o,z),mark(o,z)) for z in Z-{u,v}]),
                   effective_angles=[mark(o,u),mark(o,v)]))
  assert upper<=2 and bool(upper)==(rail==0)
  records.append(dict(rail=rail,link=[i,j],pair=[u,v],stars=rec))
# The near segment odd-factor count from complete ladder topology.
for o in {oo for x in ALL for oo in neighbors(x)}:
 Z=set(neighbors(o))&ALL
 i=sorted({(T.index(z) if z in T else S.index(z)) for z in Z})
 if not i:continue
 if set(i)<=set(Ns):
  near[o]=len(Z)
assert len(near)==40
def unit(n):return Q(7,2)**n*comb(2*n+2,n+1)/(factorial(n)*factorial(n+2))
weights={
 'v':[], 'k':[(16,2,1)],
 's':[(14,2,1)],'ss':[(20,3,2)],
 'sk':[(14,2,1),(24,2,1)],'ssk':[(20,3,2),(24,2,1)]}
def tail(N,key):
 n=N+1; w=Q(1); ratio=Q(14,(n+1)*(n+3))
 for a,b,p in weights[key]:
  w*=(a+b*n)**p
  ratio*=Q(a+b*(n+1),a+b*n)**p
 return 81*w*unit(n)/(1-ratio)
W=Q(1840);Tbound=Q(42);Tkbound=78+42*W
def report(A,B):
 ta={k:tail(A,k) for k in weights};tb={k:tail(B,k) for k in ['v','k']}
 f=lambda j,m:(ta[j]+m*ta['v'])/(1-ta['v'])
 p,s,q,sk,ssk=[f(*x) for x in [('s',2),('ss',6),('k',16),('sk',34),('ssk',106)]]
 s1=p;s2=s+(4+p)*p;s1k=sk+p*(16+q)+2*q
 s2k=ssk+s*(16+q)+6*q+2*(p*(34+sk)+2*sk)+2*((4+p)*p*(16+q)+4*q)
 a,b,c,d=[3*x for x in [s1,s2,s1k,s2k]]
 e=3*q+3*(tb['k']+16*tb['v'])/(1-tb['v'])
 dt=b+(12+a)*a
 dtk=d+2*((6+a)*c+54*a)
 TV=(((1+ta['v'])/(1-ta['v']))**3*((1+tb['v'])/(1-tb['v']))**3-1)/4
 err=dtk+2*TV*Tkbound+dt*(W+e)+Tbound*e+6*TV*Tbound*W
 rank=lambda L:sum((A-l+1)*(B-m+1) for l in range(A+1) for m in range(B+1) if abs(l-m)<=L<=l+m)
 return err,rank(0),rank(1),ta,tb
opts={}
for eps in [Q('1e-3'),Q('1e-4'),Q('1e-6')]:
 Y=[]
 for A in range(14,27):
  for B in range(13,23):
   e,r0,r1,ta,tb=report(A,B)
   if e<eps:Y.append((r1+r0,A,B,e,r0,r1,ta,tb))
 _,a,b,e,r,s,ta,tb=min(Y)
 opts[str(eps)]=dict(target_degree=a,source_degree=b,spin0_rank=r,spin1_M0_rank=s,
                       added_response_error=float(e),marked_pair_uniform_raw_jet=float(ta['ssk']),
                       source_pair_uniform_k_error=float(tb['k']))
print(json.dumps(dict(native_near_actual_stars=len(near),near_window_indices=Ns,
 verified_native_horizontal_cut_factors=records,actual_six_near_rail_groupings=True,rank_error_tradeoffs=opts,
 retains_actual_unary_and_rung_multipliers=True,full_near_contraction_not_run=True),indent=2))
