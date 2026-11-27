from fractions import Fraction as Q
from math import factorial,comb
from collections import Counter
from native48_polymer import edge,neighbors
from native48_nonflat import qsign
from native48_pilot import R
import json
n0=(4,6,5,3);T=[((n0[0]+i)%16,(n0[1]-i)%16,*n0[2:]) for i in range(16)]
S=[(a,b,c+2,d) for a,b,c,d in T]
cut=8; kept=set(T+S)
def sig(o,v):
 e=edge(o,v)[0];return qsign(e[:4],e[4],0,1)
stars=[]
for rail in (T,S):
 a,b=rail[cut],rail[cut+1]
 O=set(neighbors(a))&set(neighbors(b))
 assert len(O)==2
 for o in sorted(O):
  assert set(neighbors(o))&kept=={a,b}
  assert sig(o,a)==sig(o,b)==1
  h=sum(sig(o,z) for z in set(neighbors(o))-kept)
  assert h==6 and all(edge(o,z)[0] not in R[0] for z in neighbors(o))
  stars.append([a,b,o,h])
def c(l):return Q(1,2**l*factorial(l))
def g(l):return Q(1,6) if l==1 else c(l)
def d(l):return (16+2*l)*c(l)
def bound(f):
 return sum(f(l) for l in range(13))+2*f(13)
h=bound(lambda l:(2*l+1)*g(l)**2)
assert 2-h>Q(4,5)
# All 13 reference matched-l<=6 pair transfers have relative k-score <=64.
ref=2*sum((2*l+1)*g(l)*d(l) for l in range(7))/(2-h)
assert ref<Q(64)
W=Q(1408)+13*(64-32);mark=Q(42);K=78+mark*W
def fac(n):
 return Q(7,2)**n*comb(2*n+2,n+1)/(factorial(n)*factorial(n+2))
def estimate(N):
 n=N+1
 r=Q(14,(n+1)*(n+3))
 er=81*fac(n)/(1-r)
 ek=81*(16+2*n)*fac(n)/(1-r*Q(9+n,8+n))
 # relative errors against actual matched transfer lower (2-h)*lambda0A*lambda0B.
 delta=sum((2*l+1)*(2*g(l)*er+er*er) for l in range(7))/(2-h)
 delta_k=sum((2*l+1)*(2*g(l)*ek+2*d(l)*er+2*er*ek) for l in range(7))/(2-h)
 dr=(2*W*delta+delta_k)/(1-delta)
 dq=2*mark*delta/(1-delta)
 dk=(2*K*delta+mark*delta_k)/(1-delta)
 E=dk+dq*(W+dr)+mark*dr
 return er,ek,delta,delta_k,E
def all_arc(N):
 _,_,delta,dk,E=estimate(N)
 x=(1+delta)**13-1
 xk=13*(dk+64*delta)*(1+delta)**12
 dr=(2*W*x+xk)/(1-x);dq=2*mark*x/(1-x)
 dqk=(2*K*x+mark*xk)/(1-x)
 return dqk+dq*(W+dr)+mark*dr
opts={}
for budget in [Q('0.01'),Q('0.001'),Q('0.0001'),Q('0.000001'),Q('1e-8')]:
 N=next(j for j in range(8,45) if estimate(j)[-1]<budget)
 er,ek,de,dk,E=estimate(N)
 opts[str(budget)]=dict(N=N,radial_ranks=[N-l+1 for l in range(7)],
 effective_cut_rank=sum((N-l+1)**2 for l in range(7)),rail_value_error=float(er), rail_k_error=float(ek),
 coupled_value_error=float(de),coupled_k_error=float(dk),mixed_response_error=float(E),all_13_links_mixed_error=float(all_arc(N)))
assert estimate(16)[-1]<Q("8.044e-5") and all_arc(18)<Q("1.4e-6")
print(json.dumps(dict(actual_cut_offset=cut,native_horizontal_star_geometry=stars,state_count=7*89**2,
 actual_conditional_other_rings_plus=True,preserves_native_rungs=True,
 strict_projected_reference_k_score_per_link_bound=64,reference_whole_score_bound=str(W),
 rank_error_tradeoffs=opts,not_contracted=True,no_physical_sign=True),indent=2))
