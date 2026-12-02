"""Exact algebra fixtures for half-clock commutators and grouped outer terms."""
from fractions import Fraction as F
from random import Random

def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def neg(a): return [[-x for x in r] for r in a]
def mul(a,b):
    return [[sum(x*y for x,y in zip(r,s)) for s in zip(*b)] for r in a]
def diag(d): return [[d[i] if i==j else F(0) for j in range(len(d))] for i in range(len(d))]
def com(a,b): return add(mul(a,b),neg(mul(b,a)))
def trans(a): return list(map(list,zip(*a)))

rng=Random(99)
assertions=0
for size in range(2,6):
    for trial in range(16):
        x=[F(rng.randint(1,9),10) for _ in range(size)]
        Y=diag(x)
        k=diag([F(rng.randint(1,9),10) for _ in range(size)])
        ca=[[F(rng.randrange(-5,6),7) for j in range(size)] for i in range(size)]
        c=add(ca,trans(ca))
        da=[[F(rng.randrange(-5,6),11) for j in range(size)] for i in range(size)]
        m=add(diag([F(2)]*size),mul(da,trans(da)))
        t=mul(m,mul(k,m))
        o=add(mul(com(c,m),mul(k,m)),mul(m,mul(k,com(c,m))))
        assert com(c,t)==add(o,mul(m,mul(com(c,k),m)))
        assertions+=1
        # Positive diagonal model with transfer eigenvalues x_i^2:
        # half-integer powers are rational here.
        d=lambda half:diag([m**half for m in x])
        for N in (12,18,24):
            a=N//3
            for offset in (-1,0,1):
                a0=a+offset
                b0=N-a0
                lhs=mul(d(2*a0-1),mul(com(c,d(2)),d(2*b0-1)))
                rhs=add(mul(d(2*a0-1),mul(c,d(2*b0+1))),
                        neg(mul(d(2*a0+1),mul(c,d(2*b0-1)))))
                assert lhs==rhs
                for i in range(size):
                    for j in range(size):
                        assert lhs[i][j]==x[i]**(2*a0)*c[i][j]*x[j]**(2*b0)*(x[j]/x[i]-x[i]/x[j])
                        assertions+=1
                assertions+=1
print(f"{assertions} exact grouped outer and half-clock orientation checks passed")
