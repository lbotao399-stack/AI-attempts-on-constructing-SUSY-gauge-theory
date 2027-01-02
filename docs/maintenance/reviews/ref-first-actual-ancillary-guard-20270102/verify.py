from fractions import Fraction as F
from itertools import product
import math
nc=nl=nr=ns=0
for L,B0,x in product((3,5,7,11), (1,3,5,9),(1,2,7,13)):
    for b in range(int(B0*x*x)+1):
        ff=4*(2*b+1)**4*(2*L)**4*4
        tt=4*(2*b+1)**4*6
        assert ff <= 4*(2*B0+1)**4*(2*L)**4*4*x**8
        assert tt <= 24*(2*B0+1)**4*x**8
        nc+=1
# Every failed-site eligible subset, including empty. The sum can
# be zero only in the failed/empty branch; no normalization then.
for n in range(1,8):
    for eligible in product((False,True),repeat=n):
        for chosen in range(n):
            for ok in (False,True):
                weights=[F(i+1,2*n) if t else F(0) for i,t in enumerate(eligible)]
                w=F(1) if ok and chosen==0 else F(0) if ok or not any(eligible) else weights[chosen]/sum(weights)
                assert 0<=w<=1
                if not ok and not any(eligible): assert w==0
                nl+=1
# Scalar integrand envelope exact, full 3-color diagonal example.
for m,M in product((F(1,3),F(1),F(2)),(F(3),F(6),F(11))):
    for a,b,u in product((m,(m+M)/2,M),(m,(m+M)/2,M),(F(0),F(1,5),F(1),F(19))):
        assert abs(1/(a+u)-1/(b+u)) <= (M-m)/(m+u)**2
        assert abs(math.log(float(a/b)))/2 <= float(M/(2*m))
        nr+=1
# In logarithmic units: the actual scale S dominates x^9 by the
# explicit delay, without floating overflow at astrophysical y.
for C,c in product((1,17,1000),(F(1,16),F(1,320))):
    for logx in (20,22,28,50,100):
        assert logx >= math.log(float(4*C/c))
        assert math.log(C)+9*logx <= math.log(float(c)/4)+logx**2/2
        assert (math.log(2)+logx)**2 >= logx**2/4
        ns+=1
print(f'first count exact={nc}, likelihood branch exact={nl}, resolvent envelope exact / log diagnostic={nr}, actual scale log diagnostic={ns}')
