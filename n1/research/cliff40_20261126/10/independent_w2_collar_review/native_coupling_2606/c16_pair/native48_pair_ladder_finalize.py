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
a=Q(43);A=Q(272);W=Q(864);b=Q(79)
dr=(A*tau+z+W*tau)/(1-tau)
dq=2*a*tau/(1-tau)
dqk=((b+a*A)*tau+a*z+(b+a*W)*tau)/(1-tau)
ang=dqk+dq*(W+dr)+a*dr
assert tau<Q(24,10**11) and ang<Q(8,10**5)
n=23;t=Q(16**n,factorial(n)*factorial(n+1))
def tail(p,c=1):
 return c*n**p*t/(1-Q(16*(n+1)**p,(n+1)*(n+2)*n**p))
e0=tail(0)
s=tail(1)+2*e0;ss=tail(2)+6*e0;k=tail(1,2)+8*e0
sk=tail(2,2)+18*e0;ssk=tail(3,2)+58*e0
ls=s; lss=ss+(4+s)*s;lsk=sk+s*(8+k)+2*k
lssk=ssk+ss*(8+k)+6*k+2*(s*(18+sk)+2*sk)+2*((4+s)*s*(8+k)+4*k)
ds,dss,dsk,dssk=[5*x for x in (ls,lss,lsk,lssk)]
R=108*k;dt=dss+(12+ds)*ds;dtk=dssk+2*((6+ds)*dsk+54*ds)
tv=((1+e0)**108-1)/4
rad=dtk+2*tv*(b+a*W)+dt*(W+R)+a*R+6*tv*a*W
d=read('native48_pair_ladder_raw.json')
p=read('native48_pair_ladder_topology.json')
assert p['native_odd_factors']==108 and len(p['mark_roster'])==6 and len(p['arc'])==13

from math import factorial
def c(l):return Q(1,2**l*factorial(l))
def r(l):return Q(1,4**l*factorial(l))
def weight(l):return (2*l+1)*r(l)**2*c(l)
def sumf(fun,lo):return sum(fun(l) for l in range(lo,13))+2*fun(13)
inner=1-sumf(weight,1)
assert inner>Q(9,10)
t0=sumf(weight,5)/inner;t1=sumf(lambda l:(112+6*l)*weight(l),5)/inner
dr=(W*t0+t1+W*t0)/(1-t0);dq=2*a*t0/(1-t0)
dmix=((b+a*W)*t0+a*t1+(b+a*W)*t0)/(1-t0)+dq*(W+dr)+a*dr
E=ang+rad+dmix
full=(Q(d['mixed'][0])-E,Q(d['mixed'][1])+E)
old=tuple(map(Q,read('native48_axial_periodic_certified.json')['unprojected_certified_mixed']))
diff=(full[0]-old[1],full[1]-old[0])
assert full[1]<Q('-2.561') and diff[1]<Q('-.0026')
def enc(v):
 v=tuple(map(Q,v));D=10**13
 return [str(Q(D*v[0]//1,D)),str(Q(-(-D*v[1]//1),D))]
print(json.dumps(dict(free_sites=18,actual_odd_stars=108,source_rungs=2,source_shared_factors=2,
 degree22_angular_arc_mixed_bound=float(ang),source_label4_mixed_bound=float(dmix),radial_error_bound=float(rad),
 projected_raw_mixed=enc(d['mixed']),true_18_retained_mixed=enc(full),difference_vs_original_16_periodic=enc(diff),
 actual_change_negative=True,not_full_32_site_ladder=True,no_global_sign=True),indent=2))
