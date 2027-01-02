from fractions import Fraction as F
from random import Random
r=Random(12)
for _ in range(180):
    L=2*r.randint(1,12)+1
    rr=F(r.randint(1,400),r.randint(1,12))
    R=(L*rr/10).__floor__()
    for d in [R+1,R+2,R+4]:
        assert F(d,2*L)>rr/20
for _ in range(100):
    y=F(r.randint(1,100),r.randint(1,15))
    c=y*F(r.randint(3,6),4)
    rad=y*F(r.randint(0,4),16)
    beta=c+rad*F(r.randint(-10,10),10)
    assert y/2<=beta<=7*y/4
# Selected Rows dependence diagnostic: Q fallback changed only on
# unselected noise reads; actual fine offset and all linear rows kept.
for _ in range(120):
    n=7
    sel=[r.randrange(2) for i in range(n)]
    Q1=[F(r.randrange(9),7) for i in range(n)]
    Q2=[x if sel[i] else F(r.randrange(8),9) for i,x in enumerate(Q1)]
    V=[F(r.randrange(5),3) for i in range(n)]
    pull=[F(r.randrange(9),5) for i in range(n)]
    fine=[F(r.randrange(5),3) for i in range(n)]
    # Illustrative scalar toy residual uses same noise read and coarse pull.
    def rows(Q):
        return ([a-b for a,b in zip(fine,pull)],
                [(V[i]*Q[i]-pull[i]) if sel[i] else F(0) for i in range(n)])
    assert rows(Q1)==rows(Q2)
print('PASS 180 exact native midpoint radius checks, 100 exact real trial bands, 120 selected-row local dependence diagnostics')
