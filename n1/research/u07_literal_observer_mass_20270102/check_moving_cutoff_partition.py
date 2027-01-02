#!/usr/bin/env python3
"""Exact integer/rational diagnostic, original cyclic cutoffs only."""
from itertools import product
from random import Random
from fractions import Fraction as F
from math import comb

def parts(n,T):
    q,r=divmod(n,T)
    return [tuple(range(j*T,(j+1)*T if j<q-1 else n)) for j in range(q)]

def cyc(n,a,b):
    d=abs(a-b); return min(d,n-d)

def coord_support(n,T,x,ps):
    return [(j,min(cyc(n,x,a) for a in p)) for j,p in enumerate(ps)
            if min(cyc(n,x,a) for a in p)<T]

def chivals(n,T,x,ps):
    A=[coord_support(n,T,a,ps) for a in x]
    out={}
    for v in product(*A):
        d=sum(x[1] for x in v)
        if d<T:
            out[tuple(x[0] for x in v)]=T-d  # actual chi=(T-d)/T
    return out

def shell(d):
    return 1 if d==0 else sum(2**k*comb(4,k)*comb(d-1,k-1)
                              for k in range(1,min(4,d)+1))

def exact_shell_check():
    counts={i:0 for i in range(7)}
    for z in product(range(-6,7),repeat=4):
        d=sum(map(abs,z))
        if d<=6: counts[d]+=1
    assert all(shell(d)==counts[d] for d in counts)
    cases=0
    for r in (F(1,3),F(1,2),F(3,4),F(7,8),F(2047,2048)):
        gen=((1+r)/(1-r))**4
        deriv=gen*8*r*(1+8*r+r*r)/(1-r*r)**2
        for D in (10,25,100,300):
            S0=sum(F(shell(d))*r**d for d in range(D+1))
            S2=sum(F(shell(d))*d*d*r**d for d in range(D+1))
            assert S0<=gen and S2<=deriv
            cases+=1
    q0=F(1023,1024)
    rupper=F(2047,2048)
    assert rupper*rupper>=q0
    for d in range(1,220):
        assert q0**(d//2)<=rupper**(d-1)
    return cases

def main():
    rng=Random(51207)
    cnt=paircnt=owncnt=0; maxaxis=0; max4=0
    for n in range(2,81):
        for T in range(1,n+1):
            ps=parts(n,T)
            assert sorted(a for p in ps for a in p)==list(range(n))
            assert all(T<=len(p)<=2*T-1 for p in ps)
            for a in range(n):
                A=coord_support(n,T,a,ps)
                maxaxis=max(maxaxis,len(A)); assert len(A)<=3
                owner=min(a//T,n//T-1)
                assert a in ps[owner]
                assert (owner,0) in A; owncnt+=1
            if len(ps)==1:
                assert all(coord_support(n,T,a,ps)==[(0,0)] for a in range(n))
            cnt+=1
            for _ in range(3):
                x=tuple(rng.randrange(n) for _ in range(4))
                y=tuple(rng.randrange(n) for _ in range(4))
                X=chivals(n,T,x,ps); Y=chivals(n,T,y,ps)
                max4=max(max4,len(X),len(Y))
                assert len(X)<=81 and len(Y)<=81
                assert X[tuple(min(a//T,n//T-1) for a in x)]==T
                assert sum(a*a for a in X.values())<=81*T*T
                d=sum(cyc(n,a,b) for a,b in zip(x,y))
                diff=[abs(X.get(k,0)-Y.get(k,0)) for k in X.keys()|Y.keys()]
                assert all(v<=min(T,d) for v in diff)
                assert sum(v*v for v in diff)<=162*min(T,d)**2
                paircnt+=1
    assert maxaxis==3
    print(f"PASS {cnt} exact cyclic partitions; {owncnt} own-site assignments, axis overlap max={maxaxis}")
    print(f"PASS {paircnt} four-axis exact pair-cutoff square bounds, observed support max={max4}≤81")
    c=exact_shell_check()
    print(f"PASS exact Z⁴ shell count and {c} rational row/second-moment partial sums; propagation exponential majorant")
    print("Scope: deterministic original physical cutoff geometry; no gauge probability or native replay.")
if __name__=="__main__":
    main()
