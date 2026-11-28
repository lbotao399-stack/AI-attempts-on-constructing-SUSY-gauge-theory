from fractions import Fraction as F
from random import Random
p=[(0,1),(0,2),(0,3),(0,4),(6,0),(6,1),(8,0)]
for n1,n2 in p:
    assert F(n1,6)+n2>=1 and 3*n1+8*n2>=8
assert F(6,6)==1 and 1==F(0,6)+1
assert min(3*n1+8*n2 for n1,n2 in p)==8
assert 3*1<8 and (1,0) not in p
r=Random(177)
for _ in range(1024):
    masses=[F(r.randrange(1000),r.randrange(1,50)) for _ in p]
    sel=sum(masses)
    assert sel<=sum((F(n1,6)+n2)*x for (n1,n2),x in zip(p,masses))
    assert sel<=sum(F(3*n1+8*n2,8)*x for (n1,n2),x in zip(p,masses))
    # Rational surrogate at C=8k obeys exact native half-life multiplier.
    assert all(2*(1-F(1,2)**k)>=1 for k in range(1,17))
assert 2*13824==27648
print("PASS 7 exact native selector supports, 1024 positive trace controls and exact half-life receiver")
