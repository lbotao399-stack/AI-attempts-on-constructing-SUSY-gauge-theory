"""Independent finite rational checks, not a Wilson measure or asymptotic proof."""
from fractions import Fraction as F
from itertools import product
N=0
# Hidden sea with signed vacuum p, and two conditionally independent non-Haar pivots.
for delta,x,a,b in product([F(1,10000),F(1,20000)],[F(-1),F(0),F(1,3)],[F(1,3),F(2,3)],[F(1,4),F(3,4)]):
    cases=[]
    for bad,w,p in [(0,1-delta,F(1)),(1,delta,x)]:
        probs=[a, b] if not bad else [1-a,1-b]
        for i,j in product(range(2),repeat=2):
            mass=w*(probs[0] if i else 1-probs[0])*(probs[1] if j else 1-probs[1])
            # integrated marked source n=p+t h, choose bounded nonfactorized h.
            h=F((1 if i!=j else -1)*(1 if bad else 2),32)
            cases.append((i,j,mass,p,h))
    dp=sum(w*(1-p) for i,j,w,p,h in cases); assert dp<=F(1,5000)
    for bits in product(range(2),repeat=2):
        sub=[e for e in cases if e[:2]==bits]
        q=sum(w for i,j,w,p,h in sub); vac=sum(w*p for i,j,w,p,h in sub)
        h=sum(w*h for i,j,w,p,h in sub)
        lower=F(1,4)**2
        assert q>=lower and vac>=q*(1-dp/lower)>0
        assert abs(h/vac)<=F(8,7)*F(1,16)
        N+=1
# Exact bivariate first flagged/marked log coefficient, from product or direct ratio.
def mixed(p0,p1,h0,h1):
    den=p0+p1
    return h1/den-(h0+h1)*p1/den**2
for p1,h1 in product([F(0),F(-1,10000),F(1,10000)], [F(0),F(1,10000)]):
    p0=1; h0=F(-1,32); den=p0+p1
    assert mixed(p0,p1,h0,h1)==(p0*h1-h0*p1)/den**2
    assert (h0+h1)/den-h0/p0==(p0*h1-h0*p1)/(p0*den)
print(f'PASS {N} actual-mixed-sector finite signed budgets; 6 exact mixed log/cut derivative identities')
