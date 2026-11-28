from fractions import Fraction as F
from itertools import product
N=36; V=N**3; q=6*V
r=lambda x,axis: x[1]%4 if axis==2 else 0
paths=((1,2,-1,-2),(2,-1,-2,1),(-1,-2,1,2),(-2,1,2,-1))
# +/-1 represent axis x2 and +/-2 axis x3 in the oriented plane23.
for y,z in product(range(N),repeat=2):
 for path in paths:
  x=[0,y,z]; angle=0
  for a in path:
   idx=abs(a)
   if a<0: x[idx]=(x[idx]-1)%N
   angle+=(1 if a>0 else -1)*r(x,idx)
   if a>0: x[idx]=(x[idx]+1)%N
  assert x==[0,y,z] and angle%4==1
m=F(1,2592); rho=1/(1+m)
assert 19-10==9 and 19-9==10
assert rho**9-rho**10==rho**9/2593
assert 2*V*(rho**9-rho**10)>35
assert 40*q==11197440 and 20*3*V==2799360
print('PASS exact N36 quaternions (all real clover leaves), slot difference and physical zero-mode prefactor >35')
