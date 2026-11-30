#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product

# Exact conditional cut identity and telescope on correlated finite fixtures.
# These do not model the continuous Gaussian density; its analytic proof
# is separate.
cut=0
pts=list(product((0,1),repeat=3))
for seed in range(1,25):
    weights=[F(1+((seed*(j+3))%11)) for j in range(8)]
    values=[F((seed+j*j)%9-4,3) for j in range(8)]
    active=list(range(8))
    def mean(active):return sum(weights[j]*values[j] for j in active)/sum(weights[j] for j in active)
    start=mean(active); total=F(0)
    for i in range(3):
        Z=sum(weights[j] for j in active)
        bad=[j for j in active if pts[j][i]==1]
        p=sum(weights[j] for j in bad)/Z
        b=sum(weights[j]*values[j] for j in bad)/Z
        a=mean(active)
        keep=[j for j in active if pts[j][i]==0]
        shift=-(b-a*p)/(1-p)
        assert mean(keep)-a==shift
        total+=shift; active=keep; cut+=1
    assert mean(active)-start==total
anchors=0
for n in range(3,9):
    dist=lambda x,y:min((x-y)%n,(y-x)%n)
    for x0,x1,x2 in product(range(n),repeat=3):
        for a,b,c in product((0,1),repeat=3):
            sets=[{x0,(x0+a)%n},{x1,(x1+b)%n},{x2,(x2+c)%n}]
            ell=[max(dist(i,j) for i in S for j in S) for S in sets]
            D=max(min(dist(i,j) for i in sets[g] for j in sets[h]) for g,h in ((0,1),(0,2),(1,2)))
            M=max(dist(x0,x1),dist(x0,x2))
            assert M<=D+sum(ell)
            # fixed connected group path 0-1-2; endpoints may use
            # different slots within the middle mark
            for i,j,k,l in product(sets[0],sets[1],sets[1],sets[2]):
                assert dist(x0,x2)<=dist(i,j)+dist(k,l)+2*sum(ell)
            anchors+=1
# Exact finite normalized exponential series through third order;
# check each covariance/cumulant coefficient with actual correlated data.
from math import factorial
coeff=0
for seed in range(1,50):
    p=[F(1+(seed*j)%7) for j in range(4)]; p=[x/sum(p) for x in p]
    A=[F((seed+j*3)%13-6,3) for j in range(4)]
    t=[F((seed*2+j*j)%9-4,5) for j in range(4)]
    m=[sum(pj*tj**k for pj,tj in zip(p,t)) for k in range(4)]
    am=[sum(pj*aj*tj**k for pj,aj,tj in zip(p,A,t)) for k in range(4)]
    den=[m[k]/factorial(k) for k in range(4)]
    num=[am[k]/factorial(k) for k in range(4)]
    q=[]
    for k in range(4):
        q.append(num[k]-sum(den[j]*q[k-j] for j in range(1,k+1)))
    kap1=am[1]-am[0]*m[1]
    kap2=am[2]-am[0]*m[2]-2*am[1]*m[1]+2*am[0]*m[1]**2
    kap3=am[3]-am[0]*m[3]-3*am[2]*m[1]-3*am[1]*m[2]+6*am[1]*m[1]**2+6*am[0]*m[1]*m[2]-6*am[0]*m[1]**3
    assert q[1]==kap1 and q[2]==kap2/2 and q[3]==kap3/6
    coeff+=1
assert -F(3,2)+F(11,100)<-F(11,10)
print(f'PASS {cut} exact hard-cut denominator/telescope cases; {anchors} metric anchor/connected-path reserves; {coeff} normalized third derivative cumulant series; exponent reserve')
