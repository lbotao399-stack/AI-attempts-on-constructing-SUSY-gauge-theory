from fractions import Fraction as F
from random import Random
r=Random(851)
checks=0
for seed in range(500):
    nF,nB,nC=5,4,7
    t=F(1,100); tc=F(1,90); W=F(2); delta=F(1,2); k=F(1,3)
    fine=[F(r.randrange(0,121),60) for _ in range(nF)]
    noise=[F(r.randrange(0,121),60) for _ in range(nB)]
    boxes=[set(r.sample(range(nF),r.randrange(1,4))) for _ in range(nC)]
    bd=[set(r.sample(range(nB),r.randrange(0,3))) for _ in range(nC)]
    cap=[k*sum(fine[p] for p in boxes[q])+sum(noise[b] for b in bd[q]) for q in range(nC)]
    coarse=[min(F(2),c*F(r.randrange(0,11),10)) for c in cap]
    flagged=[q for q in range(nC) if tc<coarse[q]]
    med=[q for q in flagged if coarse[q]<=delta]
    large=[q for q in flagged if delta<coarse[q]]
    Lfr=k*max(map(len,boxes)); Lnr=F(max(map(len,bd)))
    Lfc=k*max(sum(p in a for a in boxes) for p in range(nF))
    Lnc=F(max(sum(b in a for a in bd) for b in range(nB)))
    if t*Lfr+2*W*t*Lnr>delta/2: continue
    fineLin=t*sum(x for x in fine if x>t)
    noiseSq=sum(x*x for x in noise if x>=W*t)
    assert t*sum(coarse[q] for q in large)<=2*Lfc*fineLin+Lnc/W*noiseSq
    mu=F(1,10); bf=F(2); kap=F(4); cdc=F(2)
    if mu*2*Lfc>bf/4 or mu*Lnc/W>kap/4: continue
    assert mu*t<=cdc*tc/4
    P=bf/4*fineLin+kap/4*noiseSq+cdc*tc/4*sum(coarse[q] for q in med)
    M=mu*t*sum(coarse[q] for q in flagged)
    assert M<=P
    Eseed=P*F(r.randrange(0,11),10)
    loss=P/2+Eseed/4
    raw=P-loss
    assert Eseed/8+M/8<=raw
    checks+=1
print('PASS', checks, 'exact positive-owner magnitude and joint seed split cases')
assert checks>300
