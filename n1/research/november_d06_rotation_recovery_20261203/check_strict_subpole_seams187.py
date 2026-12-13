"""Exact finite checks for the #541 sharp-envelope and same-gauge seam corollaries."""
from fractions import Fraction as Q
from math import prod
from itertools import combinations_with_replacement,product
from random import Random

def envelopes():
    n=0
    for k in range(7):
        for ss in combinations_with_replacement(map(Q,range(7)),k):
            for u in (Q(1,8),Q(1),Q(2),Q(10,3),Q(8)):
                Mc=prod(max(u,s) for s in ss)
                assert max(u**j*prod(ss[j:]) for j in range(k+1))==Mc
                assert Mc>=prod(ss)
                n+=2
    return n

def densities():
    rng=Random(541)
    n=0
    for m in (3,5,8,16):
        for _ in range(160):
            p=[Q(rng.randint(-20,30),9) for j in range(m)]
            w=[Q(rng.randint(1,8),4) for j in range(m)]
            M=[abs(v)+Q(rng.randint(0,10),5) for v in p]
            Z=sum(a*b for a,b in zip(p,w)); Zs=sum(a*b for a,b in zip(M,w))
            if Z<=0:continue
            assert Zs>=Z
            assert sum(v*abs((x-y)/Z) for v,x,y in zip(w,p,M))==Zs/Z-1
            assert sum(v*abs(x/Z-y/Zs) for v,x,y in zip(w,p,M))<=2*(Zs/Z-1)
            n+=3
    return n

def nonwinding():
    n=0
    for N in (4,5,6):
        for ell in range(N):
            for dirs in product(((1,0),(-1,0),(0,1),(0,-1),(0,0)),repeat=ell):
                if any(sum(x[i] for x in dirs)%N for i in range(2)):continue
                for x0 in ((0,0),(0,N-1),(N-1,0),(N-1,N-1)):
                    x=x0; winding=[0,0]
                    for u in dirs:
                        z=tuple(a+b for a,b in zip(x,u))
                        for i in range(2):winding[i]+=z[i]//N
                        x=tuple(a%N for a in z)
                    assert x==x0 and winding==[0,0]
                    for signs in product((1,-1),repeat=2):
                        assert prod(s**(w%2) for s,w in zip(signs,winding))==1
                        n+=1
    return n

if __name__=="__main__":
    print(f"PASS: {envelopes()} exact sharp-product assertions, {densities()} normalized signed-envelope assertions, {nonwinding()} closed-path seam checks.")
