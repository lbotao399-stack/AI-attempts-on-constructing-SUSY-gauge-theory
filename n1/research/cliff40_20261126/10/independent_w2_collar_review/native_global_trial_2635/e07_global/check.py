from fractions import Fraction as F
from math import factorial
import json
def I(n,a,K=128):
 z=F(a,2)**n/factorial(n); S=z
 for j in range(1,K+1):
  z*=F(a*a,4*j*(j+n));S+=z
 q=F(a*a,4*(K+1)*(K+n+1))
 return S,S+z*q/(1-q)
def exp_bounds(x,K=128):
 s=sum(x**j/factorial(j) for j in range(K+1));  q=x/(K+1)
 return s,s+x**K/factorial(K)*q/(1-q)
b=20
L=F(87,10000);lo=F(925,1000);hi=F(927,1000)
assert 2*I(1,b)[0]/(b*exp_bounds(F(b))[1])>L
assert I(2,b)[0]/I(1,b)[1]>lo and I(2,b)[1]/I(1,b)[0]<hi
qmins=F(81,100)
assert I(2,8)[0]/I(1,8)[1]>qmins
assert 2*I(1,8)[0]/(8*exp_bounds(F(8))[1])>F(335,10000)
pitch=F(23,10);assert exp_bounds(pitch)[1]<10
credit=30*sum(lo**(4*t+1) for t in range(1,6))
cost=8*(258-credit)-(b-8)*390*(1-hi)
assert cost<541*pitch and L**390>F(1,10**804)
assert 28*pitch>64
assert qmins**4*F(7,16)**108/28>F(1,10**41)
assert F(5,4)**3888/F(335,10000)**3<10**382
p=6*(804+541+69)+382
assert p==8866
# Static tube single-slice analytic carrier tradeoff.
s=F(1,2**198);low8=F(335,10000)
assert low8>F(1,30) and 2*(30*F(213,1000)*s**3)**648<F(1,10**115000)
# Sharp moment gate exact two-point witness, not physical data.
for m1,m2 in [(F(1,2),F(1,3)),(F(1,10),F(1,100)),(F(1,4),F(1,4))]:
 x=m2/m1;w=m1/x
 assert 0<x<=1 and 0<w<=1 and w*x==m1 and w*x*x==m2
 assert w*x**6==m2**5/m1**4
print(json.dumps(dict(status='PASS',actual_global_spatial_Wilson_Zs_lower='1e-1345',actual_full_Fock_analytic_trial_first_moment_over_Zs_lower='1e-69',actual_normalized_thermal_magnetic_trial_overlap_lower='1e-8866',true_global_native_G1_row_lower='1e-8866',required_G1_row='1e-187',sharp_same_law_variance_lower='m6 >= m2^5/m1^4',legal_rank_one_K_carrier_half_localized_in_static_spatial_cap_weight_upper='1e-115000',target_closed=False),indent=2))
