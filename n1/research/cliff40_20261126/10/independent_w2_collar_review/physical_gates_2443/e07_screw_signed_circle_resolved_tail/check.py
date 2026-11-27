from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import isqrt,factorial,ceil
import json
eta=F(353,1620000);V=6**4;cotree=3889
p=F(3141592653,10**9)
def atan(s,n):return sum((-1)**i*s**(2*i+1)/(2*i+1) for i in range(n))
assert 16*atan(F(1,5),12)-4*atan(F(1,239),13)>p
cs=[1,F(1,2),-F(1,2),-1,-F(1,2),F(1,2)]
W=2**20
def cu(j):
 x=p*abs((j+18)%36-18)/18
 return min(F(1),sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(13)))
floors=Counter()
for t,x,y,z in product(range(6),repeat=4):
 A=4-cs[x]-cs[y]-cs[z]
 value=A*A-2*A*cu(6*t+3-x)+1+sum(1-cs[k]**2 for k in (x,y,z))
 value*=W*W; floors[F(isqrt(value.numerator//value.denominator),W)]+=1
assert sum(floors.values())==V and min(floors)>F(1,2)
V=1296; E=5184
G=F(0)
for t,x,y,z in product(range(6),repeat=4):
 if t==x==y==z==0: continue
 w=4-cu(6*t-x)-cs[x]-cs[y]-cs[z]
 assert w>F(499,1000)
 G+=1/w/V
assert G<F(30231,100000)
a=F(1965,100000); b=F(27771,1000000)
assert b*b < (1-2*eta)/V
assert (b-a)**2>eta*F(30231,100000)
A=F(1063,1000)
assert (a*A)**2>2*eta
delta=F(1,407); Q=(A+144*delta)**2
net=4/delta**2
assert net**V*(Q/4)**E*10**11015<factorial(E)
K=64
z=F(1); I=z
for j in range(1,K+1):
 z*=F(16,j*j); I+=z
ratio=F(16,(K+1)**2)
exp8=sum(F(8)**j/factorial(j) for j in range(K+1))
l=F(143432,1000000)
assert (I+z*ratio/(1-ratio))/exp8<l
assert l**3885<F(1,10**3276)
x=F(23,10)
assert sum(x**j/factorial(j) for j in range(41))+x**41/factorial(41)/(1-x/42)<10
assert 8*6*F(11,4)*Q/4 < 29*x
assert 20**3888<10**5059
assert -F(1,2)+(7776*8*F(3999,1000)**2-1936)/4000>247
assert sum(F(2303,1000)**j/factorial(j) for j in range(12))>10 and 107*F(2303,1000)<247
assert eta<F(1,1000)
cof=11015+3276-29-5059+107
assert cof==9310
assert F(1,10**8731)-F(1,10**(cof+3))>F(1,10**8732)
print(json.dumps(dict(status='PASS',chart='beta8 N6 original δ=e1 AP same bare mass',mass_cap=str(eta),site_norm_floor=str(a),weighted_low_W_event_upper='1e-14262',negative_operator_cofactor_upper='1e-9310',Zminus_upper='1e-9313',linked_prior_Zplus_lower='1e-8731',consequent_Zsigned_lower='1e-8732',Zminus_over_Zsigned_upper='1e-581',Ward_ratio_certificate=False),indent=2))
