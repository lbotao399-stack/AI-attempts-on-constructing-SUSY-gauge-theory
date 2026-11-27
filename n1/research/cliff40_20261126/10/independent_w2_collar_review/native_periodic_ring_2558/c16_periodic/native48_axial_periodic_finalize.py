from fractions import Fraction as Q
from decimal import Decimal
from math import factorial
from pathlib import Path
import json
P=Path(__file__).parent
def read(s):return json.loads((P/s).read_text(),parse_float=Decimal)
g=lambda j:Q(1,6) if j==1 else Q(1,2**j*factorial(j))
def theta(n):
 return sum((2*j+1)*g(j)**n for j in range(1,9))+2*19*g(9)**n
tau=theta(13); z=384*tau+208*theta(12)
a=Q(42);A=Q(176);W=Q(768);b=Q(78)
dr=(A*tau+z+W*tau)/(1-tau)
dq=2*a*tau/(1-tau)
dqk=((b+a*A)*tau+a*z+(b+a*W)*tau)/(1-tau)
ang=dqk+dq*(W+dr)+a*dr
assert tau<Q(24,10**11) and ang<Q(7,10**5)
n=23;t=Q(16**n,factorial(n)*factorial(n+1))
def tail(p,c=1):
 return c*n**p*t/(1-Q(16*(n+1)**p,(n+1)*(n+2)*n**p))
e0=tail(0)
s=tail(1)+2*e0;ss=tail(2)+6*e0;k=tail(1,2)+8*e0
sk=tail(2,2)+18*e0;ssk=tail(3,2)+58*e0
ls=s; lss=ss+(4+s)*s;lsk=sk+s*(8+k)+2*k
lssk=ssk+ss*(8+k)+6*k+2*(s*(18+sk)+2*sk)+2*((4+s)*s*(8+k)+4*k)
ds,dss,dsk,dssk=[5*x for x in (ls,lss,lsk,lssk)]
R=96*k;dt=dss+(12+ds)*ds;dtk=dssk+2*((6+ds)*dsk+54*ds)
tv=((1+e0)**96-1)/4
rad=dtk+2*tv*(b+a*W)+dt*(W+R)+a*R+6*tv*a*W
d=read('native48_axial_periodic_raw.json')
p=read('native48_axial_periodic_topology.json')
assert p['native_odd_factors']==96 and len(p['mark_roster'])==6 and len(p['arc'])==13
E=ang+rad
full=(Q(d['mixed'][0])-E,Q(d['mixed'][1])+E)
assert full[1]<Q(-2558,1000) # can loosen only after seeing verified result
def enc(v):
 v=tuple(map(Q,v))
 D=10**13
 return [str(Q(D*v[0]//1,D)),str(Q(-(-D*v[1]//1),D))]
print(json.dumps(dict(periodic_ring_16=True,full_frozen_native_96_odd_stars=True,six_actual_marks=True,
 pruned_curved_arc_length=13,angular_value_relative_tail_upper=float(tau),angular_k_relative_tail_upper=float(z),
 angular_mixed_bound=float(ang),radial_mixed_bound=float(rad),projected_directed=enc(d['mixed']),
 unprojected_certified_mixed=enc(full),strict_lt_minus_2_558=True,
 scoped_frozen_other_rings=True,no_global_full_orbit=True),indent=2))
