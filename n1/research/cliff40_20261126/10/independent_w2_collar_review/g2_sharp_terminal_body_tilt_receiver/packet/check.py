from fractions import Fraction as F
from itertools import product
def mass(p,x):return sum(a*b for a,b in zip(p,x))
def tv(p,r):return sum(a*abs(b-1) for a,b in zip(p,r))/2
for k in range(2,33):
    a,b=F(1,k),F(k)
    p=[(b-1)/(b-a),(1-a)/(b-a)]
    assert mass(p,[a,b])==1 and tv(p,[a,b])==F(k-1,k+1)
    for mid in range(1,k):
        r=[a,F(mid),b]
        for t in (F(0),F(1,7),F(1,19)):
            hi=(1-a-t*(r[1]-a))/(b-a)
            ps=[1-t-hi,t,hi]
            if min(ps)<0:continue
            assert mass(ps,r)==1
            v=tv(ps,r)
            assert v<=F(k-1,k+1)
            for x in [(-2,1,3),(3,-1,-2),(2,2,2)]:
                assert abs(mass(ps,[z*(y-1) for z,y in zip(x,r)]))<=(max(x)-min(x))*v
print("PASS 31 sharp rational extremizers and signed reference expectation bounds")
p=[F(2,3),F(1,3)]
q=[F(1,3),F(2,3)]
P=[F(-1),F(2)]
Q=[F(-2),F(3)]
X=[F(-3),F(3)]
error=lambda u,v:mass(p,[abs(a-b) for a,b in zip(u,v)])
drift=F(1,2)*sum(abs(a-b) for a,b in zip(p,q))
assert mass(p,X)>=mass(q,P)-error(X,Q)-error(Q,P)-(max(P)-min(P))*drift
for k in range(1,10): assert mass(q,P)*F(2)**-k>0
print("PASS signed three-term telescope and independent absolute scaling examples")
