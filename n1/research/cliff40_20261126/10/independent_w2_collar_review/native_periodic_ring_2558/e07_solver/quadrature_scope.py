from math import factorial
from fractions import Fraction as F
import json
def err_bound(a,K):
 n=K+1;c=F(a,2)
 w=F(a)-c*c/(n+1)
 assert w>0 and c<n+1
 e_low=sum(w**k/factorial(k) for k in range(128))
 return 2*c**n/factorial(n)/(1-c/(n+1))/e_low
degrees=(57,71,38)
for a,k in zip((24,40,8),degrees):
 assert err_bound(a,k)<F(1,10**24)
delta=F(1,10**24)
assert (1+delta)**3-1<F(4,10**24)
orders=(55,62,26)
d=(13+degrees[0]+degrees[2],13+degrees[1]+degrees[2],13+degrees[2])
assert all(2*n-1>=p for n,p in zip(orders,d))
assert 102**2>16*3*216
assert F(7,4)**2>3
relative_P_cap=5**8
relative_M_cap=relative_P_cap*816
e_P=F(8,10**24)*relative_P_cap
e_M=F(8,10**24)*relative_M_cap
assert e_P<F(4,10**18) and e_M<F(3,10**15)
print(json.dumps(dict(status='PASS',chebyshev_degree=degrees,exact_real_Gauss_orders=orders,poly_coordinate_degree_bounds=d,uniform_relative_P_cap=relative_P_cap,uniform_relative_M_cap=relative_M_cap,quadrature_error_for_exact_node_evaluation_P='4e-18',quadrature_error_for_exact_node_evaluation_raw_BB='3e-15',binary64_ordinate_roundoff_certified=False),indent=2))
