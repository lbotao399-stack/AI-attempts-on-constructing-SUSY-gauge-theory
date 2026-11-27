from fractions import Fraction as F
from itertools import product
from math import factorial
import json
a=F(1,4)
d=F(1)
for v in product((2,1,-1,-2,-1,1),repeat=3): d*= (1-F(sum(v),8))**6
assert F(1,10**31)<d<F(1,10**30)
assert F(1,10**298)/(216*486*49*d**4)<F(1,10**180)
assert 216*486 >300**2
def series(t,m,K=64):
    w=F(t,2)
    z=w**m/factorial(m);s=z
    for k in range(1,K+1): z*=w*w/(k*(m+k));s+=z
    r=w*w/((K+1)*(m+K+1))
    return s,s+z*r/(1-r)
def exp(t,K=64):
    z=F(t)**K/factorial(K);s=sum(F(t)**j/factorial(j) for j in range(K+1));r=F(t,K+1)
    return s,s+z*r/(1-r)
b0,b1=series(8,1); e0,e1=exp(8)
l,u=b0/(4*e1), b1/(4*e0)
assert F(33535,10**6)<l<u<F(33536,10**6)
assert a**7776 > 10**1050*F(33536,10**6)**3888
assert a**7776 < 10**1052*F(33535,10**6)**3888
print(json.dumps(dict(status='PASS',m=0,raw_pf_scaling_exponent=7776,normalized_temporal_plaquettes=3888,
    trace_over_native_partition_factor=['1e1050','1e1052'],
    current_source_floor_certificate_ceiling='1e-180',
    exact_one_particle_dual_route='J11^4/M^2',actual_thermal_ratio_certified=False),indent=2))
