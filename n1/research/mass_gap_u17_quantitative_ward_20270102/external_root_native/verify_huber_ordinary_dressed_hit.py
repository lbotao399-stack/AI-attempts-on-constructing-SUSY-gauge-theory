"""Exact finite ordered positive decorated-series checks, not field price suppliers."""
from fractions import Fraction as F
from random import Random
from itertools import product
from math import factorial
r=Random(20270102)
for _ in range(100):
    # Actual suffix time powers are arbitrary nonnegative integers.
    n=r.randrange(1,9); d=[r.randrange(6) for j in range(n)]
    denominator=1
    for j in range(n): denominator*=n-j+sum(d[j:])
    assert denominator>=factorial(n)
for _ in range(100):
    # Three series factors; exact multinomial and single insertion mark.
    x=[F(r.randrange(1,5),r.randrange(1,5)) for j in range(3)]
    y=[F(r.randrange(0,5),5)*z for z in x]
    M=sum(x); H=sum(y)
    for n in range(7):
      v=F(0); w=F(0)
      for a in range(n+1):
       for b in range(n-a+1):
        ns=(a,b,n-a-b)
        q=F(1)
        for z,k in zip(x,ns):q*=z**k/factorial(k)
        v+=q
        w+=q*sum(k*mark/z for k,mark,z in zip(ns,y,x))
      assert v==M**n/factorial(n)
      assert w==(H*M**(n-1)/factorial(n-1) if n else 0)
for _ in range(70):
    # Distinct seed regions; a closest-site witness must retain m.
    seeds=sorted(set(r.randrange(40) for j in range(r.randrange(1,10))))
    H=2
    B=set(z for s in seeds for z in range(s-H,s+H+1))
    D=r.randrange(40)
    z=min(B,key=lambda x:abs(x-D)); y=min(seeds,key=lambda x:abs(x-z))
    dy=abs(y-D); dz=abs(z-D)
    assert dy<=dz+H and len(B)<=5*len(seeds)
    assert F(len(B),2**dz)<=F(5*len(seeds)*2**H,2**dy)
print("PASS 100 simplex, 700 multinomial/marked degrees, 70 actual-witness cost checks")
