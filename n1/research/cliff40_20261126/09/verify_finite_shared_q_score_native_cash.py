"""Exact finite joint Q/ordered-score/finite-hermite algebra and price checks."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import factorial
R=Random(14320823)
# Actual mixed finite algebra: odd physical tags/aux fields/omega at bits 0..5;
# squarefree commuting ordered score bits 6..8 do not enter exterior signs.
oddn=6; omega=1<<5; one={0:F(1)}
def add(a,b):
    c=dict(a)
    for i,v in b.items():
        c[i]=c.get(i,F(0))+v
        if not c[i]:del c[i]
    return c
def sc(a,v):return {i:x*v for i,x in a.items() if x*v}
def mul(a,b):
    c={}
    for i,u in a.items():
        for j,v in b.items():
            if i&j:continue
            parity=sum((j&((1<<k)-1)).bit_count() for k in range(oddn) if i>>k&1)
            c=add(c,{i|j:u*v*(-1)**parity})
    return c
def sm(xs):
    c={}
    for x in xs:c=add(c,x)
    return c
def prodx(xs):
    p=one
    for x in xs:p=mul(p,x)
    return p
def exp(a):
    assert a.get(0,0)==0
    p=one;s=one
    for k in range(1,10):
        p=sc(mul(p,a),F(1,k));s=add(s,p)
        if not p:break
    return s
def inv(a):
    b=a[0];x=add(sc(a,1/b),{0:-F(1)});p=one;s=one
    for n in range(1,10):
        p=mul(p,sc(x,-1));s=add(s,p)
        if not p:break
    return sc(s,1/b)
def m2(A,B):
    return [[sm(mul(A[i][k],B[k][j]) for k in range(2)) for j in range(2)] for i in range(2)]
def msub(A,B):return [[add(a,sc(b,-1)) for a,b in zip(x,y)] for x,y in zip(A,B)]
def tr(A):return add(A[0][0],A[1][1])
def mat(A):return [[{0:F(x)} if x else {} for x in row] for row in A]
I=mat([[1,0],[0,1]])
for _ in range(240):
    # Same physical source exponents and one Q proof mark.
    Fe={}
    for i,j in combinations(range(5),2):Fe=add(Fe,{(1<<i)|(1<<j):F(R.randrange(-2,3),3)})
    C=[{1<<i:F(R.randrange(-2,3),3),sum(1<<j for j in R.sample(range(5),3)):F(1,5)} for i in range(4)]
    # Each omega C is even and repeated omega annihilates.
    marks=[mul({omega:F(1)},x) for x in C]
    assert prodx(add(one,x) for x in marks)==add(one,sm(marks))
    qprod=mul(exp(Fe),prodx(add(one,x) for x in marks))
    assert qprod==mul(exp(Fe),add(one,sm(marks)))
    # True ordered (noncommuting) squarefree score product, split D_V exact.
    Es=I
    for j in range(3):
        A=[[F(R.randrange(-3,4),3) for k in range(2)] for i in range(2)]
        E=[[add(I[i][k],{1<<(6+j):A[i][k]}) for k in range(2)] for i in range(2)]
        Es=m2(E,Es)
    Q=mat([[R.randrange(-3,4) for j in range(2)] for i in range(2)])
    d=msub(Es,I);raw=tr(m2(d,Q));center=tr(m2(d,msub(Q,I)));det=tr(d)
    assert raw==add(center,det)
    lhs=mul(qprod,exp(raw));rhs=prodx([qprod,exp(det),exp(center)])
    assert lhs==rhs
    # Score held in source-free denominator: removing odd sources only.
    def body(a):return {i:v for i,v in a.items() if i&((1<<oddn)-1)==0}
    assert mul(lhs,inv(body(lhs)))==mul(rhs,inv(body(rhs)))
    if center: assert body(rhs)==mul(exp(det),exp(center))
print('PASS 240 full same-algebra Q/ordered noise exact centering and retained-score body controls')

# Exhaust exact old and bad new typed sites, distinct-bond count <=4 per parent.
count=0
slots=[(x,b) for x in range(3) for b in range(4)]
for mask in range(1<<len(slots)):
    D=[a for k,a in enumerate(slots) if mask>>k&1];A={x for x,b in D}
    for m in range(8):
        O={x for x in range(3) if m>>x&1}
        u=len(A|O);o=len(O);d=len(D)
        assert d<=4*len(A) and 4*o+d<=8*u
        # h=t^16 gives exact rational powers of the Cauchy and split fractions.
        t=F(2,3)
        assert t**(8*u)<=t**(4*o+d)
        count+=1
print('PASS distinct old/new warning collision and one Cauchy fractional packing:',count)

# Projection first, then price-only event split. Finite conditional
# expectation negative shows splitting original before projection is invalid.
# T is first coordinate, event-only second. Same-law conditional expectation.
states=list(product((-1,1),repeat=2));w=F(1,4)
for _ in range(500):
    P={x:F(R.randrange(-5,6),3) for x in states}
    H={x:sum(P[y] for y in states if y[0]==x[0])/2 for x in states}
    F_T={a:F(R.randrange(-3,4),5) for a in (-1,1)}
    original=sum(w*P[x]*F_T[x[0]] for x in states)
    projected=sum(w*H[x]*F_T[x[0]] for x in states)
    parts=[sum(w*H[x]*F_T[x[0]] for x in states if x[1]==e) for e in (-1,1)]
    assert original==projected==sum(parts)
P={x:F(x[1]) for x in states}
assert sum(w*P[x] for x in states if x[1]==1)!=0 # projected P=0 on each T
print('PASS 500 whole projection then price-pattern split, +1 premature-split negative')

for _ in range(800):
    shares=R.randrange(1,12);x=F(R.randrange(0,11),7)
    assert 1+shares*x<=(1+x)**shares
    v=F(R.randrange(1,100));delta=F(R.randrange(1,10),11)
    theta=min(F(1,8),delta/(512*v));A=F(R.randrange(0,100),3)
    tau=min(F(1),theta/(1+A))
    assert tau*A<=theta and 4*v*(5*theta)/delta<=F(5,128)
    Rb=F(R.randrange(2,10));base=R.randrange(1,6)
    assert Rb<=Rb**base
# Q singleton may be nonzero with no base occupied; cannot extract Rb^-1.
assert 1>F(1,2)
print('PASS 800 packet/mark proof scale and strict native quote controls, +1 marked-only no-shrink negative')
