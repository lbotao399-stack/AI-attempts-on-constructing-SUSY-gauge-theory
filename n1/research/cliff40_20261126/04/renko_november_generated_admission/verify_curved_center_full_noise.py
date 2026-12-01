#!/usr/bin/env python3
"""Exact finite algebra controls; not a physical lattice simulation."""
from itertools import product
from fractions import Fraction as F
from math import factorial

# Every distinct old/new warning subset and per-origin distinct bond count.
n=0
for old in range(16):
    for per in product(range(5),repeat=4):
        sites=sum(1<<i for i,v in enumerate(per) if v)
        o=old.bit_count(); a=sites.bit_count(); d=sum(per); u=(old|sites).bit_count()
        assert d<=4*a and 4*o+d<=8*u
        n+=1
print("distinct actual warning packing finite controls",n)

# Exact budget algebra. The bad exponential estimate is monotonicity of exp,
# so it is enough to verify the exponent comparison; good exp bound uses
# sum x^k/k! <= x*sum (1/2)^(k-1) for 0<=x<=1, since k!>=2^(k-1).
n=0
for A,b,W,t,H,theta in product([1,3,8],[1,2,7],[1,4],
        [F(1,7),F(1,100)],[1,3,20],[F(1,8),F(1,64)]):
    r=min(F(1),theta/(8*A*b*W*t),F(H,64*b))
    v=2*b*W*t*r; bad=4*b*r
    assert 0<=v<=theta/(4*A)
    assert A*2*v<=theta/2
    assert -F(H,8)+bad<=-F(H,16)
    assert 4*A*b*r<=A*F(H,16)
    n+=4
for k in range(1,101):
    assert factorial(k)>=2**(k-1);n+=1
print("exact full exponential exponent and budget controls",n)

# Rational SU2 quaternion machinery, actual spatial templates and positive lifts.
def qm(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def qc(q):return(q[0],-q[1],-q[2],-q[3])
def qsub(q,r):return tuple(a-b for a,b in zip(q,r))
def sq(q):return sum(x*x for x in q)
I=(F(1),F(0),F(0),F(0))
def cay(t,i):
    c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    return(c,)+tuple(s if j==i else F(0) for j in range(3))
def comm(a,b):return qm(qm(qm(a,b),qc(a)),qc(b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
n=0
for r in [F(1,16),F(1,32),F(1,100),F(1,1000)]:
    C=[cay(r,i) for i in range(3)]
    c,s=C[0][:2];u=2*c*s**3;v=2*c*c*s*s
    P,Q=comm(C[0],C[1]),comm(C[1],C[2])
    assert P[1:]==(u,-u,v) and Q[1:]==(v,u,-u)
    assert P[0]==Q[0]==1-2*s**4 and dot(P[1:],Q[1:])==-u*u
    assert sq(P[1:])==sq(Q[1:])>=r**4
    n+=3
    for delta in [F(1,10000),F(1,1000000),F(1,100000000)]:
        assert r>delta
        # Actual endpoint gauges and complex-shift real subcase near selected C,
        # not near identity scale delta.
        for i,j,k in product(range(3),repeat=3):
            h1=cay(delta/1024,i);h2=cay(-delta/1024,j);e=cay(delta/1024,k)
            w=qm(qm(qm(qc(h1),e),C[0]),h2)
            assert sq(qsub(w,C[0]))<(delta/16)**2
            assert sq(qsub(w,I))<F(3,16)**2 and w[0]>0
            assert sq(w)==1
            # exact centered trace decomposition of original relative Q:
            pred=C[1];Qr=qm(C[0],qc(pred));E=qm(w,qc(C[0]))
            eq=qm(w,qc(pred))[0]-Qr[0]
            centered=qm(qsub(E,I),qsub(Qr,I))[0]
            assert eq==E[0]-1+centered
            n+=4
print("actual quaternion curved template/relative lift/center traces",n)

# Relative frame bound algebra, no r0<delta condition needed.
n=0
for delta,a,t in product([F(1,100),F(1,100000),F(1,10000000)],
                          [F(1,8),F(1,1000),F(1,100000)],
                          [F(1,5),F(1,100),F(1,1000000)]):
    e=a*min(F(1),delta,t)/65536;eta=320*e/a
    assert 12*eta+3*e<delta/16
    assert F(1,8)+delta/16<=F(3,16)
    n+=2
print("rational relative frame geometry slack",n)
