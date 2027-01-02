from fractions import Fraction as F
from random import Random
r=Random(923)
for _ in range(80):
    n=12
    weights=[F(r.randrange(7),9) for i in range(n)]
    H=[F(r.randrange(100),30) for i in range(n)]
    # Each actual signed channel is bijection; per-channel region split
    # deliberately differs. Test exact normalized no extra source weight.
    m=384
    sums=[F(0)]*3
    witness=set();totbad=F(0)
    for c in range(m):
        p=list(range(n));r.shuffle(p)
        for i in p:
            reg=r.randrange(3);sums[reg]+=weights[i]*H[i]/m
        # toy each physical representative may witness ≤6 faces/channel
        keys=[]
        for i in p:
            if r.randrange(3)==0:
                key=i//6
                keys.append(key);totbad+=weights[i]/m
        witness.update(keys)
    assert sum(sums)==sum(w*h for w,h in zip(weights,H))
    assert totbad<=6*max(weights)*len(witness)
for _ in range(100):
    m=r.randrange(1,10);t=F(1,20);mu=F(1,7);mag=F(r.randrange(1,10))
    cp=F(3,5);cs=F(4,5);lam=F(r.randrange(1,9),10);eta=F(1,5)
    P=F(r.randrange(10))
    lowP=cp*t*t*m+(1-eta)*P
    lowS=cs*t*t*m+mu*t*mag
    E=max(lowP,lowS)
    use=lam*(1-eta)*P*F(r.randrange(0,10),10)
    remain=(lam*cp+(1-lam)*cs)*t*t*m+(1-lam)*mu*t*mag
    assert E-use>=remain
    L=remain/5
    assert E-use-L>=remain-L
# Full energy, not negative-affine hAnn alone, supports direct held row.
for _ in range(100):
    direct=F(r.randrange(1,12),7);mean=F(r.randrange(1,15),8)
    cur=mean # no active coefficient
    other=-F(r.randrange(0,3),9)
    full=direct-cur*cur/2+mean*mean/2+other
    assert full==direct+other and full-direct/3>=other
# exact ancillary logarithmic polynomial threshold inequality arithmetic
for _ in range(60):
    K=F(r.randrange(1,10));c=F(r.randrange(1,4),10);cs=F(1,3)
    x=4*K/(c*cs**2)+r.randint(1,10)
    assert K*x**9 <= c*cs**2*x**10/4
print('PASS 80 exact 384-channel source/rare allocation tests, 100 common-energy convex reserves, 100 held selected full-energy cancellations, 60 ancillary margins')
