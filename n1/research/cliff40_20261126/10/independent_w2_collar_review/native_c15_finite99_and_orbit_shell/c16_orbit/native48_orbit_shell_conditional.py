from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import factorial
import json
from native48_pilot import R
from native48_polymer import neighbors,edge
from native48_nonflat import qsign
N=16
A={((4+i)%N,(6-i)%N,j,3) for i in range(N) for j in (5,7)}
O={x for q in A for x in neighbors(q)}
B={x for y in O for x in neighbors(y)}-A
V={x for y in B for x in neighbors(y)}-O
C1={x for y in V for x in neighbors(y)}-A-B
assert len(C1)==1504
row=R[0]
g=Counter();b=Counter();M=Counter()
for y in C1:
 a=s=ss=0
 for o in neighbors(y):
  assert o not in O
  e,d=edge(y,o);p=qsign(e[:4],e[4],0,1);m=int(d*row.get(e,0))
  a+=p;s+=p*m;ss-=p*m*m
  if m:M['integrated_C1_incidence']+=1
 gg=a*a;g[gg]+=1;b[gg]+=2*(s*s+a*ss)
L0=Lss=0;rest=0
for o in product(range(N),repeat=4):
 if sum(o)%2==0 or o in O:continue
 for y in neighbors(o):
  if y in C1:continue
  e,d=edge(o,y);p=qsign(e[:4],e[4],0,1);m=int(d*row.get(e,0))
  L0+=p;Lss-=p*m*m;rest+=1
  if m:M['explicit_outer_source']+=1
assert rest==248704 and sum(M.values())==79

def Fg(w):
 N=30;x=Q(1);A=x;B=C=D=Q()
 for n in range(1,N+1):
  y=x/(4*n*(n+1));x=y*w
  A+=x;B+=n*y;C+=2*n*x;D+=2*n*n*y
 c=Q(16**(N+1),factorial(N+1)*factorial(N+2));assert c*4*(N+1)**2<Q('1e-16')
 return tuple((z,z+Q('1e-16')) for z in (A,B,C,D))
def pl(x,y):return x[0]+y[0],x[1]+y[1]
def mi(x,y):return x[0]-y[1],x[1]-y[0]
def mu(x,y):
 v=[z*t for z in x for t in y];return min(v),max(v)
def dv(x,y):assert y[0]>0;return mu(x,(1/y[1],1/y[0]))
def pr(x,n=10):
 b=10**n;return [float(Q((x[0]*b)//1,b)),float(Q(-(-x[1]*b//1),b))]
t=(Q(L0),)*2;ss=mix=(Q(Lss),)*2
for a,n in g.items():
 A,B,C,D=Fg(a)
 F1=dv(B,A);K=dv(C,A)
 t=pl(t,mu((n,n),K))
 ss=pl(ss,mu((b[a],)*2,F1))
 mix=pl(mix,mu((b[a],)*2,mi(dv(D,A),mu(F1,K))))
h=(Q(1,2),)*2;z=(Q(0),)*2
six=[(Q(1),)*2,z,mu(h,ss),t,z,mu(h,pl(mix,mu(ss,t)))]
print(json.dumps(dict(staged_actual_C1_even_elimination_with_all_exterior_odd_explicit=True,
 representative_covariates='B and all remaining C, all exterior odd fixed +e0; all C1=1504 Haar integrated with original couplings',
 source_marks=M,explicit_outer_edge_count=rest,log_base_normalizer_exact={'constant_exponential':L0,'F_groups_squared_fields':g},
 per_group_gss_sum=b,explicit_log_s2_and_s2k=Lss,conditional_six_normalized=[pr(x) for x in six],
 physical_log_jets=dict(k=pr(t),ss=pr(ss),mixed=pr(mix)),does_not_integrate_odd_or_beyond_C1=True),indent=2))
