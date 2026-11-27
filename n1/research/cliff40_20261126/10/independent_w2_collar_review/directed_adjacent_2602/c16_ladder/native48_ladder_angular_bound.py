from fractions import Fraction as Q
from math import factorial,comb
from collections import Counter
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
import json
a=(4,6,5,3); T=[((a[0]+i)%16,(a[1]-i)%16,*a[2:]) for i in range(16)]
S=[(q[0],q[1],q[2]+2,q[3]) for q in T]
O={o for q in T+S for o in neighbors(q)}
sig=lambda o,q:(lambda k:qsign(k[:4],k[4],0,1))(edge(o,q)[0])
hist=Counter();marks=set();arc=Counter()
for o in O:
 N=set(neighbors(o));i=sorted(x for x,p in enumerate(T) if p in N);j=sorted(x for x,p in enumerate(S) if p in N)
 h=sum(sig(o,q) for q in N-set(T+S))
 lst=[edge(o,q)[0] for q in N if edge(o,q)[0] in R[0]]
 marks.update(lst)
 hist[len(i),len(j)]+=1
 if len(i)==len(j)==1:
  assert i==j and all(sig(o,q)==1 for q in [T[i[0]],S[j[0]]])
  if i[0] in range(3,15):assert h==6 and not lst;arc['rung']+=1
 elif len(i)+len(j)==2:
  v=i or j;l=T if i else S
  assert (v[1]-v[0])%16 in (1,15)
  if v[0]>=2 and v[1]<=15 and v[1]-v[0]==1:
   assert h==6 and all(sig(o,l[k])==1 for k in v) and not lst
   arc['horizontal']+=1
 elif (i or j)[0] in range(3,15):
  assert h==7 and not lst;arc['unary']+=1
assert arc=={'horizontal':52,'rung':12,'unary':72} and len(O)==176 and len(marks)==6
c=lambda j:Q(1,2**j*factorial(j))
g=lambda j:Q(1) if not j else Q(1,6) if j==1 else c(j)
dk=lambda j:Q(16) if not j else (16+2*j)*c(j)
def tail(f,start=0):return sum(f(j) for j in range(start,13))+2*f(13)
hh=tail(lambda j:(2*j+1)*g(j)**2)
H=tail(lambda j:(2*j+1)*dk(j)**2)
I=tail(lambda j:(2*j+1)*g(j)*dk(j))
Bs=hh*hh-1
Bds=2*hh*H+2*I*I-1024
assert Bds<10000*Bs
assert all(dk(j)+16*g(j)<=Q(70,6) for j in range(1,14))
C=tail(lambda j:(2*j+1)*g(j)**13,1)
# e^(12/2)<(11/4)^6. Non-singlet difference endpoints costs row L2 twice.
tau=Q(11,4)**6*Bs*Q(1,6)**11/(1-C)**2
zeta=tau*(672+11*70+200)
def flow(E0,E1): # compare raw quotient with reference same-law normalized radial trace
 h=Q(42);WP=Q(320);W=Q(1408);qk=78+h*W
 dr=(WP*E0+E1+W*E0)/(1-E0)
 dq=2*h*E0/(1-E0)
 dQk=((78+h*WP)*E0+h*E1+qk*E0)/(1-E0)
 return dQk+dq*(W+dr)+h*dr
A=flow(tau,zeta)
assert tau<Q(4247,10**10) and zeta<Q(6973,10**7) and A<Q(1705,10**4)
# Finite matched-singlet rank: exact relative kernel truncated only on 13 link arc.
M={}
for L in (4,5,6,7):
 v=tail(lambda j:(2*j+1)*c(j)**2,L+1)/(2-hh)
 dv=tail(lambda j:(2*j+1)*(32+4*j)*c(j)**2,L+1)/(2-hh)
 a0=(1+v)**13-1
 a1=1088*a0+13*(dv+32*v)*(1+v)**12
 err=flow(a0,a1)
 if L==6:assert err<Q(205,10**6)
 if L==7:assert err<Q(905,10**9)
 M[L]=dict(labels=L+1,value_error=float(a0),k_error=float(a1),flow_error=float(err))
# Exact native h=6 rung at u=v=0: its nonzero matched-sector mixing.
P=[sum(Q(comb(n,j)*38**(n-j)*2**j,4**n*factorial(n)*factorial(n+1)) for n in range(j,23)) for j in range(23)]
X=sum(v/(j+1) for j,v in enumerate(P) if j%2==0)
Y=sum(v/(j+2) for j,v in enumerate(P) if j%2==1)
Z=Q(16**23,factorial(23)*factorial(24))/(1-Q(16,24*25))
assert Q('0.04151214444')<(Y-Z)/(X+Z)<(Y+Z)/X<Q('0.04151214446')
print(json.dumps(dict(real_coupled_ladder_sites=32,odd_stars=len(O),original_mark_roster=sorted(marks),
 factor_hist={str(k):v for k,v in hist.items()},unmarked_arc=arc,nonconstant_boundary_row_sq_bound=float(Bs),
 derivative_row_sq_bound=float(Bds),relative_non_singlet_value_tail=float(tau),
 relative_non_singlet_k_tail=float(zeta),mixed_response_angular_budget=float(A),
 matched_singlet_far_arc_rank_gates=M,one_true_rung_matched_l1_mix_bounds=[float((Y-Z)/(X+Z)),float((Y+Z)/X)],
 other_rings_collinear=True,no_projected_contraction_yet=True,no_global_sign=True),indent=2))
