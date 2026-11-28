from fractions import Fraction as F
from itertools import product
def scalar(p,x):return sum(a*b for a,b in zip(p,x))
ref=(F(1,5),F(2,5),F(2,5)); pos=(F(0),F(1),F(2))
assert scalar(ref,pos)>=1
n=0
for tilt in product(range(1,6),repeat=3):
    U=scalar(ref,tilt)
    p=tuple(a*b/U for a,b in zip(ref,tilt))
    a=F(min(tilt),max(tilt))
    assert all(b>=a*c for b,c in zip(p,ref))
    b=F(max(tilt),min(tilt))
    for r in product((-1,0,1),repeat=3):
        actual=tuple(x+F(y,16) for x,y in zip(pos,r))
        error=scalar(p,[abs(x-y) for x,y in zip(actual,pos)])
        assert scalar(p,actual)>=a-error
        c=F(min(tilt))
        assert U*scalar(p,actual)>=c-U*error
        n+=1
        neg=tuple(F(x) for x in r)
        assert scalar(p,neg)>=a*scalar(ref,neg)-(b-a)*scalar(ref,tuple(max(0,-x) for x in neg))
print(f"PASS {n} exact minorization, signed comparison and unnormalized receiver cases")
