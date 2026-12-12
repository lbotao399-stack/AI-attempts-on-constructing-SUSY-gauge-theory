from fractions import Fraction as Q
from itertools import product

n=0
for a,b in product(range(1,8),range(1,8)):
    r=Q(a,a+b)
    k=r*r/(1-r*r)
    assert k/(1+k)==r*r
    # Standard (s,b) Gaussian with correlation r; for Hermite order j, its
    # conditional mean norm-squared and conditional-variance mean are these.
    for j in range(1,5):
        retained=r**(2*j)
        assert retained <= k*(1-retained)
        n+=1
    # Exact centered linear test, s and b refreshed in their true conditional.
    for x,y in product(range(-2,3),repeat=2):
        f=Q(x*x+y*y)+2*r*x*y
        s=(1-r*r)*x*x
        bb=(1-r*r)*y*y
        assert (1-r)*f <= s+bb
        # Good branch projects to constants; bad freezes b and refreshes s.
        for gate in (False,True):
            lifted=f if gate else s
            assert s<=lifted<=(s+bb)/(1-r)
            n+=1
assert n==2646
print("R168 joint retained angle: 2646 exact Gaussian Hermite, two-block form and gated checks PASS")
