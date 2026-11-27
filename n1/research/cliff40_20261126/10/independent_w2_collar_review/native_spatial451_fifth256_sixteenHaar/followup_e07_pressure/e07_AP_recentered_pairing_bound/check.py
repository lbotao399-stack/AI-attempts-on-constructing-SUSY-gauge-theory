from fractions import Fraction as F
from math import log
import itertools,json
c=[F(1),F(1,2),-F(1,2),-F(1),-F(1,2),F(1,2)]
r=lambda k:sum((1/(4-sum(p)))**k for p in itertools.product(c,repeat=3))/216
m2,m4=r(2),r(4)
Q=1296
cap=Q*(F(3,4)*m2+F(3,2)*m4)
assert cap<128
budget=(97*log(10)+log(3.16))-128
print(json.dumps({'original_free_return_m2':str(m2),'original_free_return_m4':str(m4),'exact_uniform_recentered_pairing_nats_upper':str(cap),'display_nats':float(cap),'conservative_full_temporal_remaining_nats':budget,'max_temporal_plaquette_coupling_excess_per_plaquette':budget/3888,'total_AP_base_bound_scope':'same S1 E_vW F00 actual unquenched paired Hamiltonian, no temporal heat'}))

