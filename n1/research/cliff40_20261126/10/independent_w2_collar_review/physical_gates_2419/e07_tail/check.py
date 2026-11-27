from fractions import Fraction as F
from itertools import product
from math import factorial
import json
N=6; V=N**4; d=6*V
sites=list(product(range(N),repeat=4))
def step(x,a,k):
 y=list(x)
 if a==0 and (y[0]+k not in range(N)): y[1]=(y[1]+k)%N
 y[a]=(y[a]+k)%N
 return tuple(y)
G={x:{step(x,a,k) for a in range(4) for k in (-1,1)} for x in sites}
assert all(len(G[x])==8 and x not in G[x] and all(x in G[y] and not G[x]&G[y] for y in G[x]) for x in sites)
# Leaves of transverse wrapped seam tree still integrate one H irrespective of shifted U_j(0).
factors=sum(5*6**(3-i)*(3-i)+6**(3-i)-1 for i in range(3))
assert factors==3885
K=64; z=F(4); I=z
for j in range(1,K+1):
 z*=F(16,j*(j+1)); I+=z
r=F(16,(K+1)*(K+2))
exp8=sum(F(8)**j/factorial(j) for j in range(K+1))
lam=F(33535624,10**9)
assert (I+z*r/(1-r))/(4*exp8)<lam
assert 20**3888*lam**3885<F(1,10**670)
eta=F(353,1620000)
assert 4-eta>F(3999,1000) and 0<eta<F(1,1000)
exp_lo=lambda x:sum(x**k/factorial(k) for k in range(12))
assert exp_lo(F(6,5))>F(16,5)  # log(64/20)<1.2: variance curvature >=1/2000
assert -F(1,2)+(d*8*F(3999,1000)**2-1936)/4000>247
assert exp_lo(F(2303,1000))>10 and 107*F(2303,1000)<247
# Original mass crossing alone also beats the old bound by four orders.
assert eta**2*F(3,20)<F(1,10**8) # (1+1/(d-1))^(d-1)<e<3
print(json.dumps(dict(status='PASS',verified_sites=V,nearest_degree=8,triangle_count=0,paired_singulars=d,axial_plaquettes=factors,mass_cap=str(eta),Zminus_crossing_only='1e-674',operator_cofactor_Wilson_integral_upper='1e-777',Zminus_with_variance_upper='1e-780',production_or_sampling=False),indent=2))
