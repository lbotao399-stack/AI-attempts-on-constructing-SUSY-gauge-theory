"""Independent exact rational quaternion checks; not field-theory proof."""
from fractions import Fraction as F
import random

r=random.Random(4184)
I=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):
    return (a[0],-a[1],-a[2],-a[3])
def prod(xs):
    p=I
    for q in xs:
        p=mul(p,q)
    return p
def randq():
    v=[F(r.randrange(-7,8),r.randrange(1,9)) for _ in range(3)]
    norm=sum(x*x for x in v)
    q=((1-norm)/(1+norm),*(2*x/(1+norm) for x in v))
    assert mul(q,inv(q))==I
    return q
cnt=0
for _ in range(1200):
    B=[randq() for _ in range(4)]
    T=[randq() for _ in range(4)]
    S=[mul(b,inv(t)) for b,t in zip(B,T)]
    lhs=prod(B)
    rhs=mul(prod(mul(mul(prod(T[:i]),S[i]),inv(prod(T[:i]))) for i in range(4)),prod(T))
    assert lhs==rhs
    cnt+=1
    prefix=[randq() for _ in range(r.randrange(0,6))]
    a=[randq() for _ in range(r.randrange(0,6))]
    b=[randq() for _ in range(r.randrange(0,6))]
    Px=prod(prefix+a); Py=prod(prefix+b)
    assert mul(inv(Px),Py)==mul(inv(prod(a)),prod(b))
    cnt+=1
print("PASS root exact quaternion Bianchi and tree transport:",cnt)
