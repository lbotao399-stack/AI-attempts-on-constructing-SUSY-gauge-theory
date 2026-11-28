from fractions import Fraction as F
from itertools import product
from random import Random
r=Random(15)
def mean(a):return sum(a,F(0))/len(a)
h=F(1,8)
for _ in range(384):
    # S and R are orthogonal finite analogues of two actual centered scores.
    S,R=zip(*product((-1,1),repeat=2))
    ff=[F(r.randrange(-8,9),4) for x in S]
    meanf=mean(ff); proj=mean([a*b for a,b in zip(ff,S)])
    H=[a-meanf-proj*b for a,b in zip(ff,S)]
    assert mean(H)==0 and mean([a*b for a,b in zip(H,S)])==0
    assert mean([a*b for a,b in zip(H,R)])==mean([a*b for a,b in zip(ff,R)])
    wplus=[1+h*b+h*h*F(r.randrange(-4,5),4) for b in R]
    wminus=[1-h*b+h*h*F(r.randrange(-4,5),4) for b in R]
    u=[(a+b)/2 for a,b in zip(wplus,wminus)]; v=[(a-b)/(2*h) for a,b in zip(wplus,wminus)]
    q=max(abs(a-1) for a in wplus+wminus)
    D=mean(u)**2-h*h*mean(v)**2
    assert D==mean(wplus)*mean(wminus)>=(1-q)**2
    lhs=(mean([a*b for a,b in zip(H,wplus)])/mean(wplus)-mean([a*b for a,b in zip(H,wminus)])/mean(wminus))/(2*h)
    rhs=(mean([a*b for a,b in zip(H,v)])*mean(u)-mean([a*b for a,b in zip(H,u)])*mean(v))/D
    assert lhs==rhs
print("PASS 384 exact frozen-projection and same-base ratio pairing controls")
