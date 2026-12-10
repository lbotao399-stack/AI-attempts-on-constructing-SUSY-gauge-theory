from fractions import Fraction as F
from itertools import product
a=F(199,200);q=F(99,100);d=F(43,100);kap=F(22,100);L=F(187,1000);tm=F(9,40);c=2*F(101,100)**3
rmax=2*kap*tm*q/a
assert a*a/(4*kap)-c*tm>F(65,100)
assert a*q-L*a/(2*kap*q)-c*rmax>F(35,100)
assert a*q-L*tm/d-c*d>F(1,1000)
assert 0<rmax<d
n=0
# variable positive mark shares; normalized exact rational endpoints and selected interval guards
for i in range(1,226):
    t=F(i,1000);rstar=2*kap*t*q/a
    assert a*a/(4*kap*t)-c>F(65,100)/t
    for k in range(101):
        r=rstar+(d-rstar)*F(k,100)
        assert a*q-L*t/r-c*r>=F(1,1000)
        n+=1
# Cumulative chord deterministic inequality for rational exact unit quaternion left products.
def mul(a,b):
    x,y,z,w=a;p,q,r,s=b
    return(x*p-y*q-z*r-w*s,x*q+y*p+z*s-w*r,x*r-y*s+z*p+w*q,x*s+y*r-z*q+w*p)
I=(F(1),F(0),F(0),F(0))
G=[(F(3,5),F(4,5),F(0),F(0)),(F(5,13),F(0),F(12,13),F(0)),(F(8,17),F(0),F(0),F(15,17))]
def norm2(x):return sum(t*t for t in x)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
m=0
for seq in product(G,repeat=4):
    Q=I
    for g in seq:
        R=mul(g,Q)
        assert norm2(sub(R,Q))==norm2(sub(g,I))
        assert norm2(R)==1
        Q=R;m+=1
print(f"PASS {n} exact variable-share tail guards, {m} exact group increment chord isometries; positive uniform linear endpoint surplus.")
