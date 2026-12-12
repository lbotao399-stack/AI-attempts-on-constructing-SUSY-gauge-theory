#!/usr/bin/env python3
"""R165 exact co-adapted terminal martingale tests; not an SYM simulation."""
from fractions import Fraction as Q
from itertools import product

S = tuple(product((-1,1),repeat=2))
checks=0
for pw,pg in [(Q(1,8),Q(1,4)),(Q(1,16),Q(3,8)),(Q(1,4),Q(1,8))]:
    a,b=1-2*pw,1-2*pg
    for rr in (Q(-1),Q(-3,8),Q(0),Q(5,8),Q(1)):
        pi=[{s:(1+rr*s[0]*s[1])/4 for s in S}]
        K=[]
        for j in range(10):
            k={}
            for s,z in product(S,repeat=2):
                c=min(pw,pg) if (s[0]*s[1]==1)==(j%2==0) else Q(0)
                k[s,z]={(True,True):c,(True,False):pw-c,
                        (False,True):pg-c,(False,False):1+ c-pw-pg}[
                            s[0]!=z[0],s[1]!=z[1]]
            assert all(sum(k[s,z] for z in S)==1 for s in S)
            assert all(sum(k[s,z] for z in S if z[0]!=s[0])==pw for s in S)
            assert all(sum(k[s,z] for z in S if z[1]!=s[1])==pg for s in S)
            K.append(k)
            pi.append({z:sum(pi[j][s]*k[s,z] for s in S) for z in S})
        for M in range(1,11):
            f=lambda j,s: Q(2)+3*a**(M-j)*s[0]
            g=lambda j,s: -Q(1)+2*b**(M-j)*s[1]
            FG0=sum(pi[0][s]*f(0,s)*g(0,s) for s in S)
            FGM=sum(pi[M][s]*f(M,s)*g(M,s) for s in S)
            C=Q(0)
            for j in range(1,M+1):
                df=lambda s,z:f(j,z)-f(j-1,s)
                dg=lambda s,z:g(j,z)-g(j-1,s)
                p=lambda s,z:pi[j-1][s]*K[j-1][s,z]
                assert all(sum(K[j-1][s,z]*df(s,z) for z in S)==0 for s in S)
                assert all(sum(K[j-1][s,z]*dg(s,z) for z in S)==0 for s in S)
                vw=sum(p(s,z)*df(s,z)**2 for s,z in product(S,repeat=2))
                vg=sum(p(s,z)*dg(s,z)**2 for s,z in product(S,repeat=2))
                cc=sum(p(s,z)*df(s,z)*dg(s,z) for s,z in product(S,repeat=2))
                r=M-j
                assert vw==9*a**(2*r)*(1-a*a) <= 18*(1-a)
                assert vg==4*b**(2*r)*(1-b*b)
                assert cc*cc<=vw*vg
                C+=cc
            assert FGM==FG0+C
            checks+=1
assert checks==150
assert Q(4,3)/4==Q(1,3)
assert Q(4,3)/2-Q(4,3)/4==Q(1,3)
assert 2*Q(1,3)-Q(2,5)==Q(4,15)
print("R165: 150 exact co-adapted telescopic backward martingale horizons, separate variances, positive physical exponents PASS")
