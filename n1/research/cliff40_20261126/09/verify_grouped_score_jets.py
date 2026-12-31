"""Exact finite checks of grouped ordered score algebra and budget collisions."""
import itertools as it
from fractions import Fraction as F
from math import factorial
import sympy as s

# Squarefree polynomials keyed by bit masks, scalar coefficients.
def add(a,b):
    c=dict(a)
    for k,v in b.items(): c[k]=c.get(k,0)+v
    return {k:s.expand(v) for k,v in c.items() if v != 0}
def mul(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if not i&j: c[i|j]=c.get(i|j,0)+x*y
    return {k:s.expand(v) for k,v in c.items() if s.expand(v)!=0}
def exp(a,r):
    assert not a.get(0,0)
    out={0:s.Integer(1)}; term={0:s.Integer(1)}
    for k in range(1,r+1):
        term={i:v/k for i,v in mul(term,a).items()}
        out=add(out,term)
    return out
def mm(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j:continue
            c[i|j]=c.get(i|j,s.zeros(2))+x*y
    return c

I=s.eye(2); sigmas=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-s.I],[s.I,0]]),s.diag(1,-1)]
A=[s.I*m for m in sigmas]
Q1=(F(3,5)*I+F(4,5)*A[0]); Q2=(F(5,13)*I+F(12,13)*A[2])
r=4; rate=s.Rational(7,3)
cases=0
wrong_order_detected=False
for ids in it.product(range(3),repeat=r):
    E={0:I}; Erev={0:I}
    for i,j in enumerate(ids):
        E=mm({0:I,1<<i:A[j]},E)
        Erev=mm(Erev,{0:I,1<<i:A[j]})
    for Q in (I,Q1,Q2):
        raw={k:s.expand(rate*s.trace(M*Q)/2) for k,M in E.items() if k}
        ref={k:s.expand(rate*s.trace(M)/2) for k,M in E.items() if k}
        ctr={k:s.expand(rate*s.trace(M*(Q-I))/2) for k,M in E.items() if k}
        assert exp(raw,r)==mul(exp(ref,r),exp(ctr,r))
        rawrev={k:s.expand(rate*s.trace(M*Q)/2) for k,M in Erev.items() if k}
        wrong_order_detected |= rawrev!=raw
        if Q==I: assert exp(ctr,r)=={0:1}
        cases+=1
assert wrong_order_detected
# Same variable cannot be selected twice on distinct bonds.
assert mul({1:2},{1:3})=={}
assert mul({1:2,2:3},{3:5})=={}
# All subsets of 4 oriented bonds at two sites with arbitrary overlapping old warning set.
warncases=0
bonds=list(it.product(range(2),range(4)))
for oldmask in range(8):
    O={i for i in range(3) if oldmask>>i&1}
    for mask in range(256):
        D={b for i,b in enumerate(bonds) if mask>>i&1}
        W={b[0] for b in D}
        assert F(len(O|W))>=F(len(O),2)+F(len(D),8)
        warncases+=1
# Exact finite polynomial price and packet union count.
for r in range(1,12):
    for L in [F(0),F(1,7),F(1),F(5),F(100)]:
        p=sum(L**k/factorial(k) for k in range(r+1))
        assert p<=(r+1)*(1+L)**r
for a,b in it.product(range(16),repeat=2):
    X={i for i in range(4) if a>>i&1};Y={i for i in range(4) if b>>i&1}
    assert len(X|Y)<=4*2
print(f"PASS: {cases} ordered SU(2) squarefree centering cases; {warncases} overlapping warning/bond subsets; polynomial and packet bounds; reverse order negative control")
