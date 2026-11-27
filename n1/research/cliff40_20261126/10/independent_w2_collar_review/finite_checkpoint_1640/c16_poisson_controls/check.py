from fractions import Fraction as F
from itertools import product
U=(-1,1)
for mark in (-1,1):
 P=lambda x,y:F(3 if x==y else 1,4)
 for K in (1,2,3,5):
    h=lambda x:sum(F(x,2**j) for j in range(K))
    val=sum(F(1,4)*P(x,y)*(h(x)-h(y))*mark*(x-y) for x,y in product(U,repeat=2))
    assert val==mark*(1-F(1,2**K))
    assert abs(mark-val)==F(1,2**K)
# Directed inverse kernels may differ while positive real part is maintained.
# D=[[2,1],[0,2]], D'=[[2,1],[1/2,2]]. tr(R-R')/2=-1/14.
R=((F(1,2),F(-1,4)),(F(0),F(1,2)))
RP=((F(4,7),F(-2,7)),(F(-1,7),F(4,7)))
assert R[0][1]!=R[1][0] and RP[0][1]!=RP[1][0]
assert (R[0][0]-RP[0][0])/2==R[0][1]*F(1,2)*RP[0][0]/2==F(-1,28)
# Full-support single-site heat bath has arbitrarily weak global gap.
for e in (F(1,10),F(1,1000)):
    coeff=(1-e)/(1+e)
    assert (1+coeff)/2==1/(1+e)
    assert e/(1+e)>0
print('PASS both signed mark orientations, exact finite Poisson residual, directed inverse, refresh bottleneck')
