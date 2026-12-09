"""Exact R103 collar/EOM checks. Toy Gibbs is a check of projection logic only."""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import defaultdict

def filter_check():
    n=0
    for c0 in (F(12,13),F(220,221),F(60,61)):
        T=[F(1),c0]
        for _ in range(12): T.append(2*c0*T[-1]-T[-2])
        q=2*(1-c0)
        for L in range(2,9):
            zeta=[(2-2*T[j])/q for j in range(1,L+1)]
            assert len(set(zeta))==L
            for r in range(1,L):
                K=L-r
                c=[(-t)**(r-1)/prod(s-t for s in zeta if s!=t) for t in zeta]
                for k in range(K):
                    assert sum(a*t**k for a,t in zip(c,zeta))==0; n+=1
                for t in (F(1,4),F(2),F(4)):
                    s=sum(a*t/(t+z) for a,z in zip(c,zeta))
                    assert s==t**r/prod(t+z for z in zeta) and s>0; n+=1
                if K>=2:
                    # centered nearest-neighbour contact along axial direction;
                    # other neighbors appear as an arbitrary fixed constant.
                    assert sum(a*(13+17*(1-q*t/2)) for a,t in zip(c,zeta))==0;n+=1
    return n

def collar_check():
    # Strictly positive translation-invariant nearest-neighbour Gibbs on cycle.
    # Project marks inside {-1,0,1} on outside; scalar and bond-like source.
    N=10; states=list(product((-1,1),repeat=N)); tr=lambda s,i:s[i:]+s[:i]
    W=[prod(2+int(s[j]==s[(j+1)%N])+2*int(s[j]==1) for j in range(N)) for s in states]
    E=lambda s:s[2:N-1]; shell=lambda s:(s[-2],s[2])
    marks=(lambda s: 2+s[0]-s[-1]*s[1],lambda s: s[0]*(s[-1]+s[1])+s[1]*s[-1])
    def condition(f):
        num,den=defaultdict(int),defaultdict(int)
        for s,w in zip(states,W):
            num[E(s)]+=w*f(s); den[E(s)]+=w
        g={ec:F(v,den[ec]) for ec,v in num.items()}
        sh={}
        for s in states:
            key=shell(s)
            if key not in sh: sh[key]=g[E(s)]
            assert g[E(s)]==sh[key]
        return lambda s:g[E(s)]
    n=0
    for f in marks:
        g=condition(f)
        for h in marks:
            z=condition(h)
            for d in range(N):
                diff=sum(w*(f(s)*h(tr(s,d))-g(s)*z(tr(s,d))) for s,w in zip(states,W))
                if min(d,N-d)>3:
                    assert diff==0;n+=1
                elif d==0 and h is f:
                    assert diff>0;n+=1
    return n
if __name__=='__main__':
    print(f'PASS: {filter_check()} exact coefficient/contact tests; {collar_check()} exact mixed-separation or nonzero-overlap tests, each over 1024 full Gibbs histories, including individual-collar sufficiency.')
