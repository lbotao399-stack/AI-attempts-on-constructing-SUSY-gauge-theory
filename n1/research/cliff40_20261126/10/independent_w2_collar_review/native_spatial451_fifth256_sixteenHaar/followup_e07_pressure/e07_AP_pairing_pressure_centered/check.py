from fractions import Fraction as F
from math import factorial,log
import itertools,json
# Exact link band and reciprocal relation under bipartite spectral involution proven in note.
assert F(1,2)*F(1944,16)/F(3,2)==F(81,2)
assert (F(5,2)**243)/F(127,100)>F(316,100)*10**70
c=[F(1),F(1,2),-F(1,2),-F(1),-F(1,2),F(1,2)]
m=sum(1/(4-sum(x)) for x in itertools.product(c,repeat=3))/216
mnear=F(4,3)*(m-F(1,4))
assert m==F(30479,108108) and m+mnear==F(15035,46332)<F(1,3)
# exp1<3, exp3<21, Gamma(3/2)<1 are sufficient.
def exp(n):
 t=F(1);s=t
 for k in range(1,66):t=t*n/k;s+=t
 return s,s+t*n/F(66)/(1-F(n,67))
assert exp(1)[1]<3 and exp(3)[1]<21
assert (F(2,3))**3>F(1,4)
assert F(1,64*32*33**2)>F(4,10**7)
assert F(1,32*3*66)>F(4,10**7)
assert 1/(4*exp(4)[1])>F(4,10**7)
rho=F(45,100)*F(7,85)*F(4,10**7)*F(3,5)**12
assert rho>F(32,10**12)
assert F(32,10**12)**-6<10**63
print(json.dumps({'old_pair_pressure_strict_lower_nats_approx':243*log(2.5)-log(1.27),'old_remaining_budget_nats_approx':70*log(10)+log(3.16),'new_F00_local_relative_cap':'(5/3)^12','new_native_spatial_source_covariance_lower':'4e-7','paired_common_amplitude_m0_over_S1_strict_lower':float(rho),'budget_relative_pair_residual_plus_temporal_nats_approx':97*log(10)+log(3.16)}))

