"""Separate R125 binomial filter audit: finite differences and reflected Hankel form."""
from fractions import Fraction as Q
from math import comb

def coeff(m,L,U):
    # Bernstein control points to monomials by the exact forward-difference rule.
    v=[int(L<=j<=U) for j in range(m+1)]; p=[]
    for j in range(m+1):
        p.append(comb(m,j)*v[0]); v=[r-l for l,r in zip(v,v[1:])]
    return p

def val(p,x):
    r=0
    for a in reversed(p):r=r*x+a
    return r

checks=0;cond=0;wrap=0
for m in [8,12,16,20,28,36]:
    L=m//4; U=3*m//4; p=coeff(m,L,U); A=[sum(p[k]*p[j-k] for k in range(max(0,j-m),min(m,j)+1)) for j in range(2*m+1)]
    assert all(z==0 for z in A[:2*L]) and sum(A)==0
    norm=sum(map(abs,A))
    for x in map(lambda pair:Q(*pair),[(2,5),(1,2),(3,5)]):
        # Necessary lower bound on conditioning, not a mere upper norm.
        assert 0<val(p,x)**2*x**(-2*L)<=norm<=9**m
        cond+=1
    for d in (1,4):
        N=8*m*d+2
        # Both arcs and a tied, nonzero background; a Hankel bilinear computation.
        weights=[(Q(5,7),Q(1,2)),(Q(9,11),Q(2,3)),(Q(2,3),Q(15,16))]
        G=[Q(17,5)+sum(w*(q**(t*d)+q**(N-t*d)) for w,q in weights) for t in range(2*m+1)]
        hh=sum(p[i]*p[j]*G[i+j] for i in range(m+1) for j in range(m+1))
        expected=sum(w*(val(p,q**d)**2+q**N*val(p,q**(-d))**2) for w,q in weights)
        assert hh==expected==sum(a*g for a,g in zip(A,G))
        checks+=1
    # No headroom example: when 2md reaches the period, the backwards
    # tail cannot generally be discarded even if q^N itself is tiny.
    q=Q(1,128); N=2*m
    assert q**N< Q(1,10**10) and q**N*val(p,1/q)**2>1
    wrap+=1
print('PASS',checks,'exact reflected Hankel/return/DC-tie identities;',cond,'conditioning bounds;',wrap,'finite wrap counterguards')
