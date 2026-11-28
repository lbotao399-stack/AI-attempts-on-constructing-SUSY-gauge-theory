from fractions import Fraction as F
from random import Random
r=Random(24)
def inner(x,y):return sum(a*b for a,b in zip(x,y))
rows=[(F(1),F(1,7)),(F(2),F(2,5)),(F(3,2),F(6,11)),(F(3),F(4,9))]
for k in range(257):
    h=r.randrange(1,6)
    E=[[tuple(F(r.randrange(-3,4),3) for _ in range(2)) for s in range(2)] for j in rows]
    B=[[tuple(F(r.randrange(-5,6),7) for _ in range(2)) for s in range(2)] for j in rows]
    X=[[tuple(a+b for a,b in zip(e,f)) for e,f in zip(es,fs)] for es,fs in zip(E,B)]
    def p(z,V,W):
        return sum(w*ex**(sg*z)*inner(a,b)/2 for (ex,w),av,bv in zip(rows,V,W) for sg,a,b in zip((-1,1),av,bv))
    def gc(z,V,W):return p(z,V,W)+p(-z,V,W),p(-z,V,W)-p(z,V,W)
    g,u=gc(h,X,X)
    dp,dm=p(h+1,X,E)-p(h-1,X,E),p(-h+1,X,E)-p(-h-1,X,E)
    direct=((g+u)*dp+(u-g)*dm)/2
    z1,z2=[(a-b)/2 for a,b in zip(gc(h-1,X,E),gc(h+1,X,E))]
    assert direct==u*z2-g*z1
    for z in (h-1,h+1,-h-1,-h+1):
        assert 2*p(z,X,E)==p(z,X,X)+p(z,E,E)-p(z,B,B)
print("PASS 257 exact coherent signs, equal-energy rows and self-source polarization controls")
