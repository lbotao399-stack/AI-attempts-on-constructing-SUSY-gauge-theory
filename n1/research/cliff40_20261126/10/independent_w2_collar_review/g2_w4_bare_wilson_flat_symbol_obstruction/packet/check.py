from fractions import Fraction as F
from itertools import product
for L in range(12,513):
    # 2+2*cos(pi/L)-m >= 4-pi²/L²-m > 4-10/L²-m.
    assert F(4)-F(10,L**2)-F(1,2592)>F(39,10)
for a,b in product(range(-12,13),range(1,9)):
    s=F(a,b)
    assert F(1)/(F(1,4)+s*s)<=4
for r in product(range(-4,5),repeat=4):
    v=tuple(map(abs,r))
    pairs=sum(v[i]*v[j] for i in range(4) for j in range(i+1,4))
    assert pairs<=F(3,8)*sum(v)**2
print("PASS exact AP momentum gap bounds, anti-Hermitian inverse controls and 6561 path-swap budgets")
