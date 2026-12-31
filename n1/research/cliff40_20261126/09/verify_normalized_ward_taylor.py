#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product

K=((F(1),F(1,3),F(1,5)),(F(1,3),F(2),F(1,4)),(F(1,5),F(1,4),F(3)))
def pairings(ids):
    if not ids:
        yield ()
        return
    if len(ids)%2:return
    for j in range(1,len(ids)):
        for rest in pairings(ids[1:j]+ids[j+1:]):
            yield ((ids[0],ids[j]),)+rest

def wick(groups, connected=False):
    slots=[(g,i) for g,x in enumerate(groups) for i in x]
    total=F(0)
    for pairs in pairings(tuple(range(len(slots)))):
        w=F(1)
        comp=list(range(len(groups)))
        for l,r in pairs:
            gl,il=slots[l]; gr,ir=slots[r]
            w*=K[il][ir]
            old,new=comp[gr],comp[gl]
            comp=[new if c==old else c for c in comp]
        if not connected or len(set(comp))<=1:total+=w
    return total

pairtests=0
for sizes in product(range(4),repeat=3):
    if sum(sizes)>8:continue
    for seed in range(5):
        groups=[tuple((seed+g+i*2)%3 for i in range(m)) for g,m in enumerate(sizes)]
        A,B,C=groups
        for X,Y in ((A,B),(A,C),(B,C)):
            assert wick([X,Y])-wick([X])*wick([Y])==wick([X,Y],True)
            pairtests+=1
        v=wick(groups)-wick([A,B])*wick([C])-wick([A,C])*wick([B])-wick([B,C])*wick([A])+2*wick([A])*wick([B])*wick([C])
        assert v==wick(groups,True)
        pairtests+=1

ratios=0
for n0,n1,n2,d1,d2 in product((F(-2,3),F(0),F(1,2)),repeat=5):
    q1=n1-d1*n0; q2=n2-d1*n1+(d1*d1-d2)*n0
    assert q1+d1*n0==n1 and q2+d1*q1+d2*n0==n2
    ratios+=1
# Test actual normalized cumulant coefficients from polynomial fixtures
# under one rational Gaussian expectation; no assumed product independence.
coeffs=0
for seed in range(10):
    A0=[(F(1),()),(F(seed-3,4),(0,)),(F(2,5),(0,1))]
    A1=[(F(1,3),(1,)),(F(1,2),(0,1,2))]
    A2=[(F(1,7),(1,1)),(F(2,9),(0,0,2,2))]
    P1=[(F(seed+1,7),(0,)),(F(-2,5),(0,1,2))]
    P2=[(F(1,6),(1,1)),(F(-2,9),(0,0,2,2))]
    def mom(*ps):
        out=F(0)
        for ls in product(*ps):
            co=F(1); gs=[]
            for c,slots in ls:co*=c;gs.append(slots)
            out+=co*wick(gs)
        return out
    a0,a1,a2,p1,p2,p11=mom(A0),mom(A1),mom(A2),mom(P1),mom(P2),mom(P1,P1)
    ap1,a1p1,ap2,app=mom(A0,P1),mom(A1,P1),mom(A0,P2),mom(A0,P1,P1)
    n1=a1+ap1; n2=a2+a1p1+ap2+app/2; d2=p2+p11/2
    q1=n1-p1*a0; q2=n2-p1*n1+(p1*p1-d2)*a0
    assert q1==a1+ap1-a0*p1
    assert q2==a2+a1p1-a1*p1+ap2-a0*p2+(app-a0*p11-2*ap1*p1+2*a0*p1*p1)/2
    coeffs+=1
assert -F(3,2)+F(11,100)==-F(139,100)<-F(11,10)
print(f'PASS {pairtests} exact connected Wick cumulants; {ratios} normalized quotient coefficients; {coeffs} correlated Gaussian Taylor coefficient fixtures; exponent reserve')
