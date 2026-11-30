#!/usr/bin/env python3
"""Exact scalar radius and graded common-reference contact algebra controls."""
from fractions import Fraction as F
from collections import defaultdict
from random import Random
from itertools import product
import sympy as sp
rng=Random(143145)

def add(*ps):
    o=defaultdict(F)
    for p in ps:
        for k,v in p.items():o[k]+=v
    return {k:v for k,v in o.items() if v}
def sc(p,c):return {k:v*c for k,v in p.items() if v*c}
def mul(p,q):
    o=defaultdict(F)
    for a,x in p.items():
        for b,y in q.items():
            if a&b:continue
            sign=(-1)**sum((b&((1<<i)-1)).bit_count() for i in range(a.bit_length()) if a>>i&1)
            o[a|b]+=x*y*sign
    return {k:v for k,v in o.items() if v}
def mono(i,c=1):return {1<<i:F(c)} if c else {}
def scalar(c):return {0:F(c)} if c else {}
def ma(A,B):return [[add(a,b) for a,b in zip(ar,br)] for ar,br in zip(A,B)]
def ms(A,c):return [[sc(p,c) for p in row] for row in A]
def mm(A,B):return [[add(*(mul(a,b) for a,b in zip(row,col))) for col in zip(*B)] for row in A]
def I(n):return [[scalar(i==j) for j in range(n)] for i in range(n)]
def neg(A,B):return ma(A,ms(B,-1))
def bil(u,M,v):return add(*(mul(mul(u[i],M[i][j]),v[j]) for i,j in product(range(len(u)),repeat=2)))
def mv(A,u):return [add(*(mul(x,y) for x,y in zip(row,u))) for row in A]
def va(*vs):return [add(*p) for p in zip(*vs)]
def trace(A):return add(*(row[i] for i,row in enumerate(A)))
def rat(x):return F(int(x.p),int(x.q))
alg=0
for _ in range(180):
    n=2 if rng.randrange(2) else 4
    A=sp.zeros(n)
    for i in range(n):
        for j in range(i+1,n):A[i,j]=rng.randrange(-4,5);A[j,i]=-A[i,j]
    if not A.det():continue
    G0=A.inv(); G=[[scalar(rat(G0[i,j])) for j in range(n)] for i in range(n)]
    Aext=[[scalar(rat(A[i,j])) for j in range(n)] for i in range(n)]
    # four ζ tags at bits 0..3; D homogeneous ζ-degree2
    D=[[{} for j in range(n)]for i in range(n)]; degrees=[k for k in range(16) if k.bit_count()==2]
    for i in range(n):
        for j in range(i+1,n):
            D[i][j]=add(*({m:F(rng.randrange(-2,3),5)} for m in rng.sample(degrees,3)))
            D[j][i]=sc(D[i][j],-1)
    P=mm(G,D); P2=mm(P,P); assert mm(P2,P)==[[{}]*n for i in range(n)]
    N=ma(neg(I(n),P),P2);Gc=mm(N,G)
    assert mm(ma(Aext,D),Gc)==I(n)
    Delta=neg(Gc,G);assert Delta==ms(mm(mm(G,D),Gc),-1)
    # original other odd tags o, common guide b uses same four ζ
    o=[add(mono(4+i,rng.randrange(-3,4)),mono(8+i,rng.randrange(-3,4))) for i in range(n)]
    b=[add(*(mono(j,rng.randrange(-2,3)) for j in range(4))) for i in range(n)]
    j=va(o,b); logpf=add(sc(trace(P),F(1,2)),sc(trace(P2),F(-1,4)))
    L=add(logpf,sc(bil(j,Gc,j),F(-1,2)))
    base=sc(bil(o,G,o),F(-1,2)); addlog=add(logpf,sc(bil(b,Gc,b),F(-1,2)),sc(bil(o,Gc,b),-1),sc(bil(o,Delta,o),F(-1,2)))
    assert L==add(base,addlog)
    assert bil(o,Gc,b)==bil(b,Gc,o)
    assert all(k&15 for k in addlog)
    assert mv(Gc,j)==va(mv(G,o),mv(Gc,b),mv(Delta,o))
    alg+=1

# Positive rational precommit declaration, exact no numerical square root.
# Choosing r<=1 and eps/(C1+C2+1) is an alternative stricter witness.
for _ in range(2000):
    c,Ia,C1,C2,T1,T2=[F(rng.randrange(50),rng.randrange(1,10)) for i in range(6)]
    eps,delta=[F(rng.randrange(1,30),rng.randrange(1,25)) for i in range(2)]
    r0=min(F(1),1/(2*(c+1)*(Ia+1)))
    r=min(r0,F(1),eps/(C1+C2+1),delta/(T1+T2+1))
    assert r>0 and r*r<=1/(2*(c+1)*(Ia+1))
    a=r*r*c;assert (Ia+1)*a<=F(1,2)
    assert C1*r+C2*r*r<=eps and T1*r+T2*r*r<=delta
    hInt=F(rng.randrange(1,10),3);base=F(rng.randrange(1,10),4);hIn=hInt+base+delta
    assert hInt+base+r*T1+r*r*T2<=hIn

# Exact square-root-version scalar margin inequalities via rational tests
# directly meeting r and r^2 bounds (no approximations).
for _ in range(500):
    C1,C2,eps=[F(rng.randrange(1,30),rng.randrange(1,15)) for j in range(3)]
    r=min(F(1),eps/(2*(C1+1)),eps/(2*(C2+1)))
    assert r<=eps/(2*(C1+1)) and r*r<=eps/(2*(C2+1))
    assert r*C1+r*r*C2<=eps

# Complete three-support root mark bound on finite supported scalar legs
# and matrix entries; signed products use positive absolute majorants.
for _ in range(300):
    n=4; pts=range(6)
    def atom(i,j=None):return (F(rng.randrange(-5,6),7),{i}|({j} if j is not None else set())|{rng.choice(list(pts))})
    u=[atom(i) for i in range(n)];v=[atom(i) for i in range(n)];M=[[atom(i,j) for j in range(n)] for i in range(n)]
    Au=max(abs(x) for x,S in u);Av=max(abs(x) for x,S in v)
    AM=max(max(sum(abs(x) for x,S in row) for row in M),max(sum(abs(M[i][j][0]) for i in range(n)) for j in range(n)))
    for root in pts:
        Bu=sum(abs(x) for x,S in u if root in S);Bv=sum(abs(x) for x,S in v if root in S)
        BM=sum(abs(x) for row in M for x,S in row if root in S)
        val=sum(abs(u[i][0]*M[i][j][0]*v[j][0]) for i,j in product(range(n),repeat=2) if root in u[i][1]|M[i][j][1]|v[j][1])
        assert val<=Bu*AM*Av+Au*BM*Av+Au*AM*Bv
print(f'PASS exact full common reference/contact and ordered shift {alg}, precommit radii 2000, sqrt margin 500, rooted three-factor 1800')
