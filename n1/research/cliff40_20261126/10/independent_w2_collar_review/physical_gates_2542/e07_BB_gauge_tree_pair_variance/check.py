from fractions import Fraction as F
from itertools import product
from math import factorial
import json
X=list(product(range(6),repeat=3));seen=set();sizes=[]
for x in X:
 if x in seen:continue
 y=x;s=0
 while y not in seen:seen.add(y);s+=1;y=((y[0]+1)%6,y[1],y[2])
 assert y==x;sizes.append(s)
assert sizes==[6]*36 and sum(s-1 for s in sizes)==180
n=1296;E=5184;c=E-(n-1)
assert c==3889
assert 2*10**4955*(F(213,1000)*F(3,8)**3)**c<F(1,10**2626)
assert 10**1278*F(1,10**2626)<F(706,10**1350)
# λ_SU2(16) = exp(-16) I1(16)/8.
z=F(8);I=z; K=72
for j in range(1,K+1):
 z*=F(64,j*(j+1));I+=z
ratio=F(64,(K+1)*(K+2))
exp16=sum(F(16)**i/factorial(i) for i in range(K+1))
ell=F(12169,10**6)
assert (I+z*ratio/(1-ratio))/(8*exp16)<ell
assert ell**3885<F(1,10**7438)
assert 4*F(10)**(9910-7438)<10**2473
print(json.dumps(dict(status='PASS',shared_gauge_tree_links=1295,cotree_links=c,screw_seam_cycle_count=36,conditional_Haar_drifts=180,plaintext_Haar_absolute_pair_variance_upper='1e2473',single_quotient_box_absolute_pair_moment_upper='1e-2626',optimistic_boxes_1e1278_still_insufficient=True,true_common_law_phase_bound_found=False),indent=2))
