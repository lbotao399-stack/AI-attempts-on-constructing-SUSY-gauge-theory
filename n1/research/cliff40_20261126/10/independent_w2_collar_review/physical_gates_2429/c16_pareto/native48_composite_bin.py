from fractions import Fraction as Q
from pathlib import Path
from native48_shared_gauge import *
import json
p=json.loads(Path(__file__).with_name('native48_shared_gauge_pareto.json').read_text())
def by_potential(data):
 P={tuple(x):tuple(v) for x,v in data}
 out=M0.copy()
 for x,v in P.items():
  for e,s in star(x).items():
   q=add(out.get(e,Z),v,s)
   if q==Z:out.pop(e,None)
   else:out[e]=q
 assert vols(out)==C
 return out,P
def replay(case):return by_potential(p['workload_pareto'][case]['potential'])
def count(m):
 coeff=[j for u in m.values() for j in u if j]
 cv=[sum(w[j]*k*k for j,k in zip(ids,u)) for u in m.values()]
 u=len(m);i=len(coeff);z=sum(bool(x) for x in cv);c=sum(abs(j)>1 for j in coeff)
 # 7 arithmetic operations for one four-dot or four-skew dot;
 # scalar signed add for a unit U coefficient; nonunit adds one multiply.
 # V coefficient fused across rows; use 2 operations per nonzero term.
 # Final U_j^2 and weighted combining common across candidates (60 ops).
 return dict(edges=u,incidences=i,nonunit_U=c,projected_V_nonzero=z,
   cached_dot_work=7*u+i+c+2*z+60,
   uncached_dot_work=14*u+i+c+2*z+60)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
J=lambda a:(-a[1],a[0],-a[3],a[2])
S=lambda v,c,d:tuple(c*x+d*y for x,y in zip(v,J(v)))
def zz(a,b):
 return dot(a,b)**2+dot(a,J(b))**2
cfg,ph=replay('(1, 1)');u,v=sorted(ph)[:2];assert all(u in ph and v in ph for u,v in [(u,v)])
a=(Q(1),Q(0),Q(0),Q(0));b=(Q(3,5),Q(4,5),Q(0),Q(0))
ar=S(a,Q(3,5),Q(4,5));br=S(b,Q(5,13),Q(12,13))
c0,c1=dot(a,b),dot(ar,br)
assert c0>Q(1,2)>c1 and zz(a,b)==zz(ar,br)==1
assert (dot(a,b)**2+dot(a,J(b))**2)/2==Q(1,2)
# Exact noninvariance of +/- finite phase antithetic threshold:
f=lambda a,b:int(dot(a,b)>Q(1,2))
orig=f(a,b)+f(a,tuple(-z for z in b))
rot=f(ar,br)+f(ar,tuple(-z for z in br))
assert (orig,rot)==(1,0)
# Fixed linear partition of unity; exact even after arbitrary site phases.
soft=lambda a,b:(zz(a,b)/2,1-zz(a,b)/2)
assert soft(a,b)==soft(ar,br) and sum(soft(a,b))==1
out={key:count(m) for key,m in [('original',M0),('shared324',cfg),('shared322',by_potential(json.loads(Path(__file__).with_name('native48_shared_twosite.json').read_text())['potential'])[0]),('shared311',replay('(10, 1)')[0]),('shared309',M)]}
print(json.dumps(dict(cost_counts=out,modified_sites=[u,v],original_dot=str(c0),rotated_dot=str(c1),
 invariant_z=str(zz(a,b)),original_antithetic_indicator_sum=[orig,rot],exact_composite_weights=list(map(str,soft(a,b))),
 alternatives_are_proxy_not_measured_time=True),indent=2))
