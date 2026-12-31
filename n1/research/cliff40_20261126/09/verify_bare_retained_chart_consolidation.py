"""Exact finite reserve/shape and recentering controls, not a physical chart."""
from fractions import Fraction as Q
from functools import reduce
from math import factorial
import random
rng=random.Random(1432026)

def prod(xs): return reduce(lambda a,b:a*b,xs,Q(1))
def add(A,B,k=Q(1)):
    R=A.copy()
    for s,v in B.items():
        R[s]=R.get(s,Q(0))+v*k
        if not R[s]: del R[s]
    return R
def mul(A,B):
    R={}
    for (a,z),x in A.items():
        for (b,w),y in B.items():
            if a&b or z&w: continue
            sg=(-1)**sum(1 for i in range(4) for j in range(i) if a>>i&1 and b>>j&1)
            k=(a|b,z|w); R[k]=R.get(k,Q(0))+sg*x*y
    return {k:v for k,v in R.items() if v}
ONE={(0,0):Q(1)}
def ex(A):
    R=ONE; p=ONE
    for j in range(1,8):
        p={k:v/j for k,v in mul(p,A).items()}
        R=add(R,p)
    assert not mul(p,A)
    return R
def inv(A):
    assert A[(0,0)]==1
    P=add(A,ONE,-1); R=ONE;p=ONE
    for j in range(1,8):
        p=mul(p,P);R=add(R,p,(-1)**j)
    assert not mul(p,P)
    assert mul(R,A)==ONE
    return R

reserves=0
for _ in range(1200):
    a=Q(rng.randrange(10),5); e0=Q(rng.randrange(1,40),13); d0=Q(rng.randrange(1,40),11)
    d=d0/4; dp=d0/4;e=e0/2
    assert a+dp+2*e+d<=a+2*e0+d0
    v=Q(rng.randrange(1,10000)); C=Q(rng.randrange(1,300),9); K=rng.randrange(7)
    # e^e is not rational: use arbitrary positive conservative P bound.
    P=Q(factorial(K),1)/e**K*Q(rng.randrange(1,10))
    t=min(Q(1,8),d/(128*v),dp/(256*v*(1+C*P)))
    assert 3*t<=d/(16*v)
    assert 4*v*(4*t)/d<=Q(1,8)
    assert 8*C*P*t<=dp/(32*v)
    reserves+=1

shapes=fares=0
for _ in range(700):
    n=rng.randrange(1,8); k,j=rng.randrange(7),rng.randrange(4)
    old=[Q(rng.randrange(1,10),3) for _ in range(n)]
    more=[Q(rng.randrange(1,10),5) for _ in range(n)]
    c=sum(old)+sum(more); p=Q(rng.randrange(1,15),7)
    assert (1+sum(old))**k <=(1+c)**k
    assert p*(1+c)**k*(1+c)**j==p*(1+c)**(k+j)
    shapes+=1
    w1=[Q(rng.randrange(1,10),8) for _ in range(n)]
    w2=[Q(rng.randrange(1,10),9) for _ in range(n)]
    assert prod(w1)<=prod(x+y for x,y in zip(w1,w2))
    assert prod(w2)<=prod(x+y for x,y in zip(w1,w2))
    fares+=2

# Four retained exterior slots and three ordered squarefree commuting tests.
# Entire original χ-degree and all test contacts retained.
recenter=0
for _ in range(250):
    E0={}; Eplus={}; S=ONE.copy();D=ONE.copy()
    for a in range(16):
        if a.bit_count()==2:
            E0[(a,0)]=Q(rng.randrange(-2,3),5)
            for z in range(1,8):
                Eplus[(a,z)]=Q(rng.randrange(-2,3),7)
    for z in range(1,8):
        D[(0,z)]=Q(rng.randrange(-2,3),5);S[(0,z)]=D[(0,z)]
    for a in range(1,16):
        if a.bit_count()%2==0:
            for z in range(8):
                S[(a,z)]=Q(rng.randrange(-2,3),11)
    E=add(E0,Eplus)
    R=mul(S,inv(D))
    F0=mul(ex(E0),R)
    moving=mul(ex(add(E0,E,-1)),R)
    assert F0==mul(ex(E),moving); recenter+=1
    assert {(a,z):v for (a,z),v in moving.items() if a==0}==ONE
    recenter+=1
# Omitting moving-reference factor really changes positive grade.
a={(3,0):Q(2)}; b={(3,1):Q(1)}
assert ex(a)!=ex(add(a,b))
print(f"exact reserve={reserves}, shape={shapes}, alternative fares={fares}, recenter/denominator={recenter}, missing reference negative=1")
