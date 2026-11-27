from fractions import Fraction as Q
from itertools import product
from math import factorial, comb
from collections import defaultdict,Counter
from functools import cache
from pathlib import Path
import json,sys
CORE="--core" in sys.argv
J=30
ND=16
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
DESIGN="--design-crosscheck" in sys.argv
N=3 if DESIGN else 18
UN=2 if DESIGN else N
L=6
T=[((4+i)%16,(6-i)%16,5,3) for i in range(16)]
S=[(q[0],q[1],7,q[3]) for q in T]
owner={q:(j,i) for j,V in enumerate([T,S]) for i,q in enumerate(V)}
i=8; target={T[i],S[i]}; sites=Counter(); sources=[]
for o in sorted({o for q in target for o in neighbors(q)}):
 ns=set(neighbors(o)); free=ns & owner.keys()
 if not free<=target:continue
 signs={q:(lambda e:qsign(e[:4],e[4],0,1))(edge(o,q)[0]) for q in ns}
 assert all(v==1 for v in signs.values()) and all(edge(o,q)[0] not in R[0] for q in ns)
 if len(free)==2:sites['rung']+=1
 else:sites['unary'+str(owner[next(iter(free))][0])]+=1
 sources.append([o,sorted(free),sorted(ns-free)])
assert sites=={'unary0':3,'unary1':3,'rung':1}
def rising(a,n):
 y=Q(1)
 for j in range(n):y*=a+j
 return y
@cache
def rmoment(power,ar):
 if power%2:return Q()
 a=power//2
 return rising(Q(1,2),a)*rising(Q(3,2),ar)/rising(Q(2),a+ar)
def f(n):return Q(1,4**n*factorial(n)*factorial(n+1))
F={p:sum(f(n)*comb(n,p)*50**(n-p)*14**p for n in range(p,UN+1)) for p in range(UN+1)}
Fk={p:sum(2*n*f(n)*comb(n,p)*50**(n-p)*14**p for n in range(p,UN+1)) for p in range(UN+1)}
def mul(A,B):
 Z=defaultdict(Q)
 for a,v in A.items():
  for b,w in B.items():Z[a+b]+=v*w
 return dict(Z)
F2=mul(F,F); Ua=mul(F2,F); Ub={p:3*v for p,v in mul(F2,Fk).items()}
@cache
def H(j):return Q(comb(2*j+2,j+1),4**j*factorial(j)*factorial(j+2))
if CORE:
 # For l=m=0, radial coefficient index n-p'+2a=0 forces n=p' even, a=0.
 V=defaultdict(Q);Vk=defaultdict(Q)
 for j in range(J+1):
  for n in range(0,min(j,ND)+1,2):
   A0={p:comb(j-n,p)*38**(j-n-p)*12**p for p in range(j-n+1)}
   B0={2*p:4**(n//2)*(-1)**p*comb(n//2,p) for p in range(n//2+1)}
   scl=H(j)*comb(j,n)/Q(n+1)
   for p,v in mul(A0,B0).items():V[p]+=scl*v;Vk[p]+=2*j*scl*v
 U1,U2=mul(Ua,Vk),mul(Ub,V)
 Ua,Ub=mul(Ua,V),{p:U1.get(p,Q())+U2.get(p,Q()) for p in range(3*N+J+1)}

def moment_table(U):
 return {(i,a):sum(v*rmoment(i+p,a) for p,v in U.items()) for i in range(N+1) for a in range(N//2+L+1)}
M,Mk=moment_table(Ua),moment_table(Ub)
A=[{(0,0):1}]
for _ in range(N):
 Z=defaultdict(int)
 for (i,j),w in A[-1].items():
  for h,t,x in [(0,0,38),(1,0,12),(0,1,12),(1,1,2)]:Z[i+h,j+t]+=w*x
 A.append(dict(Z))
@cache
def leg(l):
 return {l-2*j:Q((-1)**j*factorial(2*l-2*j),2**l*factorial(j)*factorial(l-j)*factorial(l-2*j)) for j in range(l//2+1)}
@cache
def at(l,j,p):
 return sum(v/Q(d+p+1) for d,v in mul(leg(l),leg(j)).items() if (d+p)%2==0)
@cache
def contraction(p,r,a):
 fv=fk=Q()
 for (i,j),w in A[r].items():
  x,y=M[i,a],M[j,a]
  fv+=w*x*y
  fk+=w*(Mk[i,a]*y+x*Mk[j,a])
 return fv,fk
C={}
for l in range(1 if CORE else 2 if DESIGN else L+1):
 for j in range(l+1):
  v=k=Q()
  for p in range(N+1):
   t=at(l,j,p)
   if t==0:continue
   assert (l+j+p)%2==0
   a=(l+j+p)//2
   for r in range(N-p+1):
    m,mk=contraction(p,r,a)
    s=t*2**p*comb(r+p,p)*f(r+p)
    v+=s*m;k+=s*(mk+2*(r+p)*m)
  C[l,j]=(v,k)
Z,Zk=C[0,0]
if DESIGN:
 print(json.dumps({"value_00":str(Z),"k_00":str(Zk),"value_10":str(C[1,0][0]),"k_10":str(C[1,0][1]),
                   "value_11":str(C[1,1][0]),"k_11":str(C[1,1][1]),"per_spin_degree_at_most":11}))
 sys.exit()
# Uniform relative f_N tail: ratio monotonic in g on [0,64] and next term geometric.
p=N+1
u=f(p)*64**p
F64=sum(f(j)*64**j for j in range(N+1))
r=Q(16,(p+1)*(p+2))
delta=u/(1-r)/F64
deltak=2*p*u/(1-r*Q(p+1,p))/F64
assert delta<Q('3e-15') and deltak<Q('1.2e-13')
if CORE:
 D=J+1
 # A+|C|≤52, so positive H-series omission bounds even alternating polynomial expansion.
 g=H(D)*52**D
 q=Q(53,(D+1)*(D+3)) # H_(j+1)/H_j *52 < 52/((j+1)(j+3)).
 pv=g/(1-q); pk=2*D*g/(1-q*Q(D+1,D))
 assert pv<Q('9.2e-19') and pk<Q('5.8e-17')
 e=(1+delta)**7*(1+pv)**2-1
 ek=7*deltak*(1+delta)**6*(1+pv)**2+2*pk*(1+delta)**7*(1+pv)+176*e
 assert e<Q('2e-14') and ek<Q('5e-12')
# f_{N,k}/f_N <= f_k/f <= 8 when g<=64, via F integral and |x0|<=1.
eps=(1+delta)**7-1
epsk=7*(deltak*(1+delta)**6+8*((1+delta)**6-1))
# Common normalized true outputs C/Z, C_k/Z and derivative of C/Z.
# |P_l|<=1 and radial prefactor <=1. All absolute envelopes in units of truncated Z.
bound_v=2*eps
bound_k=epsk+56*eps
bound_cov=bound_k+56*bound_v+bound_k # |z_k|≤56, |v|≤1
assert bound_cov<Q('1e-11')
def box(x,e,d=14):
 b=10**d
 lo=(x-e)*b;hi=(x+e)*b
 def render(a):return ('-' if a<0 else '')+str(abs(a)//b)+'.'+str(abs(a)%b).zfill(d)
 return [render(lo.numerator//lo.denominator),render(-((-hi.numerator)//hi.denominator))]
if CORE:
 print(json.dumps(dict(
   slot=(0,0), l=0, u_degree=0, v_degree=0, rwl0=box(Z,Z*e,3), rwl0_k=box(Zk,Z*ek,3),
   rwl0_k_score=box(Zk/Z,ek+176*e,14), value_rel=float(e), k_abs_in_value_units=float(ek),
   offsets=[T[8],S[8]], native_odd_stars=sources, as_defined_approximate_far_operator=True, rank_N=ND,
   all_other_core_entries_uncomputed=True),indent=2))
 sys.exit()
rec=[]
for (l,j),(v,k) in C.items():
 assert abs(v)<=Z and abs(k)<=56*Z
 cv=v/Z;ck=k/Z;cc=ck-cv*Zk/Z
 rec.append(dict(l=l,j=j,value=box(cv,bound_v),k_raw=box(ck,bound_k),k_norm=box(cc,bound_cov)))
print(json.dumps(dict(site=T[8],mate=S[8],native_odd_stars=sources,taylor_cutoff=N,unnormalized_anchor=box(Z,Z*eps,6),anchor_k=box(Zk/Z,bound_k),blocks=rec,error_bounds=[float(bound_v),float(bound_k),float(bound_cov)],later_full_contraction_not_claimed=True),indent=2))
