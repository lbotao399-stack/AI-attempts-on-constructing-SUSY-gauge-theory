"""Exact algebra interfaces for the actual R184 elastic spectrum proof."""
from fractions import Fraction as Q
from math import factorial, comb
from itertools import combinations
from random import Random

def add(d,k,v):
    d[k] = d.get(k,0)+v

def char_times_fund(d):
    out={}
    for j,v in d.items():
        add(out,j+1,v)
        if j>0: add(out,j-1,v)
    return out

def char_times_adj(d):
    out={}
    for j,v in d.items():
        add(out,j+2,v)
        if j>=1: add(out,j,v)
        if j>=2: add(out,j-2,v)
    return out

def I_coeff(n,r):
    if r<n or (r-n)%2:
        return Q(0)
    k=(r-n)//2
    return Q(1,2**r*factorial(k)*factorial(n+k))

def character_checks():
    char={0:1}
    coeff=term=0
    for r in range(25):
        input_series={j:Q(c,2**r*factorial(r)) for j,c in char.items()}
        output_series=char_times_adj(input_series)
        for j in range(27):  # here j counts twice the spin
            assert input_series.get(j,0)==I_coeff(j,r)-I_coeff(j+2,r)
            assert I_coeff(j,r)-I_coeff(j+2,r)==2*(j+1)*I_coeff(j+1,r+1)
            assert output_series.get(j,0)==sum(input_series.get(k,0)
                  for k in ([j+2] if j==0 else [j,j+2] if j==1 else [j-2,j,j+2]))
            coeff+=3
        char=char_times_fund(char)
    for b in (Q(1,7),Q(4,3),Q(5),Q(19,2)):
        for n in range(3,33):
            for k in range(12):
                W=(b/2)**(n+2*k)/Q(factorial(k)*factorial(n+k))
                A=(b/2)**(n-2+2*k)/Q(factorial(k)*factorial(n-2+k))
                assert b*b*A==4*(n+k)*(n+k-1)*W
                assert b*b*A>=4*n*(n-1)*W
                term+=2
    return coeff,term

def diagnostic_checks():
    rng=Random(184)
    cases=0
    for n in (4,6,9,11):
        for N in (5,9,17):
            for _ in range(8):
                l=[Q(rng.randint(1,14),14) for i in range(n)]
                l[1]=l[0]  # true within-block traceless directions
                U=[[Q(rng.randint(-5,5),7) if l[i]==l[j] else Q(0)
                    for j in range(n)] for i in range(n)]
                Z=lambda N:sum(x**N for x in l)
                def mean(N):
                    return sum(x**(N-1)*U[i][i] for i,x in enumerate(l))/Z(N)
                mu=mean(N); p=[x**N/Z(N) for x in l]
                B=[[U[i][j]/l[i]-(mu if i==j else 0) for j in range(n)] for i in range(n)]
                M0=sum(p[i]*B[i][j]**2 for i in range(n) for j in range(n))
                d={x:sum(B[i][i] for i in range(n) if l[i]==x)/l.count(x) for x in set(l)}
                Mc=sum(p[i]*d[x]**2 for i,x in enumerate(l))
                assert sum(p[i]*d[x] for i,x in enumerate(l))==0
                traceless=sum(p[i]*(B[i][j]-(d[l[i]] if i==j else 0))**2
                              for i in range(n) for j in range(n))
                assert M0-Mc==traceless and Mc<=M0
                for h in (0,1,2,4,11):
                    ew=Z(N+h)/Z(N)
                    w=[x**h/ew for x in l]
                    dd=mean(N+h)-mu
                    assert dd==sum(p[i]*(w[i]-1)*d[x] for i,x in enumerate(l))
                    v=sum(p[i]*(w[i]-1)**2 for i,x in enumerate(l))
                    assert v==Z(N)*Z(N+2*h)/Z(N+h)**2-1 and v>=0
                    assert dd*dd<=Mc*v<=M0*v
                    cases+=3
    return cases

def four_hop_coefficients():
    # Clifford coefficients of ordered four-hop path 0+,1+,0-,1-.
    checks=0
    for d in range(2,13):
        total=0
        for slots in combinations(range(1,2*d+1),4):
            out=[1,0,0,0]
            for pos,axis,orient in zip(slots,(0,1,0,1),(1,1,-1,-1)):
                nxt=out.copy()
                for k,v in enumerate(out):
                    phase=-1 if (axis==0 and k&2) else 1
                    nxt[k^(1<<axis)]+=phase*orient*(-1)**pos*v
                out=nxt
            assert out[0] in (-2,2)
            total+=out[0]//2
            checks+=1
        assert 6*total==d*(d-1)*(2*d*d-4*d-3)
        assert total!=0
        if d==3:
            assert 4*total==12 and (2*d-4)*4*total==24
    return checks

if __name__=="__main__":
    a,b=character_checks()
    print(f"PASS: {a} exact character/fusion/Bessel coefficient assertions; {b} term-ratio assertions; {diagnostic_checks()} exact centered-block/period inequalities; {four_hop_coefficients()} exact four-hop Clifford slot checks.")
