from fractions import Fraction as F
from itertools import product
E=[(1,0),(0,1),(-1,0),(0,-1)]
assert sum(x[0] for x in E)==sum(x[1] for x in E)==0
for z in (-1,1):
    Y=[(-z*y,z*x) for x,y in E]
    A=[[F(sum(x[i]*y[j] for x,y in zip(E,Y)),4) for j in range(2)] for i in range(2)]
    assert A==[[0,F(z,2)],[-F(z,2),0]]
assert sum(F(z)*F(z,2) for z in (-1,1))/2==F(1,2)
shifts=[(0,*a) for a in product((0,8),repeat=3) if any(a)]
for dx in shifts:
    assert all((2*z)%16==0 for z in dx)
    assert dx[0]==0 and dx[1]%2==0
assert len(shifts)==7 and (16**4//2)*len(shifts)//2==114688
print('PASS rational axial skew/covariance, 7 order-two spatial partners per edge, 114688 unordered pairs')
