#!/usr/bin/env python3
"""Exact rational exterior/Gaussian reference compensation, including singular C."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache
from math import factorial
import random
import sympy as sp
r=random.Random(14371)
N=3; R=4; L=4; zero=(0,)*N
ONE={(0,zero):Q(1)}
def add(*xs):
    z={}
    for x in xs:
        for k,v in x.items():z[k]=z.get(k,Q(0))+v
    return {k:v for k,v in z.items() if v}
def scale(a,c):return {k:v*c for k,v in a.items() if v*c}
def sign(i,j):
    return -1 if sum((j&((1<<k)-1)).bit_count() for k in range(R+L) if i>>k&1)%2 else 1
def mul(a,b):
    z={}
    for (i,g),v in a.items():
        for (j,h),w in b.items():
            if i&j:continue
            k=(i|j,tuple(x+y for x,y in zip(g,h)))
            z[k]=z.get(k,Q(0))+sign(i,j)*v*w
    return {k:v for k,v in z.items() if v}
def prod(xs):
    z=ONE
    for x in xs:z=mul(z,x)
    return z
def exp(a):
    z=ONE;p=ONE
    for k in range(1,R+L+1):
        p=mul(p,a);z=add(z,scale(p,Q(1,factorial(k))))
    assert not mul(p,a)
    return z
def z(i):return {(0,tuple(1 if j==i else 0 for j in range(N))):Q(1)}
def ext(i):return {(1<<i,zero):Q(1)}
def expectation(a,C):
    @lru_cache(None)
    def moment(g):
        if not sum(g):return Q(1)
        if sum(g)%2:return Q(0)
        i=next(i for i,v in enumerate(g) if v);h=list(g);h[i]-=1
        return sum((C[i][j]*h[j]*moment(tuple(h[k]-(k==j) for k in range(N))) for j in range(N) if h[j]),Q(0))
    res={}
    for (m,g),v in a.items():res[(m,zero)]=res.get((m,zero),Q(0))+v*moment(g)
    return {k:v for k,v in res.items() if v}
def bdot(b):return add(*(mul(a,z(i)) for i,a in enumerate(b)))
def qform(b,C):return scale(add(*(scale(mul(b[i],b[j]),C[i][j]) for i,j in product(range(N),repeat=2))),Q(1,2))
def eb(b,C):return exp(add(bdot(b),scale(qform(b,C),-1)))
def fermion(a):
    lm=((1<<L)-1)<<R
    return {(m^lm,g):v for (m,g),v in a.items() if m&lm==lm}
def cov(B):return [[sum(Q(x*y) for x,y in zip(row,col)) for col in B] for row in B]

def random_b():
    return [add(*(scale(mul(ext(t),ext(R+i)),Q(r.randrange(-1,2),3)) for t in range(R) for i in range(L))) for _ in range(N)]
def make_f():
    return add(scale(mul(ext(0),ext(R+1)),Q(2,3)),scale(mul(ext(R),ext(R+1)),Q(-1)),scale(mul(ext(R+2),ext(R+3)),Q(-2)),scale(mul(ext(2),ext(R+2)),Q(-1,2)))

def marginal_b(b,C,T):
    # Solve C_T c = sum_i C_{ti} b_i coefficientwise. Sympy exact rational
    # linear equations allow singular blocks; null components don't affect c*z_T.
    Z=[add(*(scale(b[i],C[t][i]) for i in range(N))) for t in T]
    keys=set().union(*[set(v) for v in Z]); out=[{} for _ in range(N)]
    M=sp.Matrix([[C[t][u] for u in T] for t in T]);
    for k in keys:
        rhs=sp.Matrix([v.get(k,Q(0)) for v in Z]);sol,pars=M.gauss_jordan_solve(rhs)
        sol=sol.subs({p:0 for p in pars})
        for j,t in enumerate(T):
            a=Q(sol[j]);
            if a:out[t][k]=a
    return out

count=sing=reg=combined=signed=0
for run in range(64):
    rank=1+run%3; B=[[r.randint(-2,2) for _ in range(rank)] for _ in range(N)]
    C=cov(B); b=random_b(); q=qform(b,C); e=exp(bdot(b)); p=eb(b,C)
    assert expectation(e,C)==exp(q);assert expectation(p,C)==ONE;count+=1
    if sp.Matrix(C).det()==0:sing+=1
    # Arbitrary local Borel test identity audited analytically; exact polynomial fixture.
    T=sorted(r.sample(range(N),1+run%2));c=marginal_b(b,C,T)
    test=add(ONE,prod(z(i) for i in T),scale(mul(z(T[0]),z(T[0])),Q(2,5)),mul(ext(1),ext(R)))
    assert expectation(mul(p,test),C)==expectation(mul(eb(c,C),test),C);reg+=1
    ff=exp(make_f());W=add(ONE,mul(z(0),z(1)),mul(mul(ext(0),ext(R+2)),z(2)))
    direct=fermion(mul(ff,expectation(mul(e,W),C)))
    compensated=fermion(mul(mul(ff,exp(q)),expectation(mul(p,W),C)))
    assert direct==compensated;combined+=1
# Explicit sign: b0 = ζ0 λ0, b1 = ζ1 λ1, C01=1 gives -ζ0ζ1λ0λ1.
b=[mul(ext(0),ext(R)),mul(ext(1),ext(R+1)),{}];C=[[Q(1),Q(1),Q(0)],[Q(1),Q(1),Q(0)],[Q(0),Q(0),Q(0)]]
assert qform(b,C)==scale(prod([ext(0),ext(1),ext(R),ext(R+1)]),-1);signed+=1
# A hard-mask analogue (nonconstant test) cannot be evaluated at old mean and left unchanged.
assert expectation(mul(eb(b,C),mul(z(0),z(1))),C)!=expectation(mul(z(0),z(1)),C)
# Disjoint Gaussian blocks may share external source algebra but factor exactly, after compensation.
C=[[Q(1),Q(0),Q(0)],[Q(0),Q(2),Q(0)],[Q(0),Q(0),Q(0)]]
b=random_b(); w0=add(ONE,z(0));w1=add(ONE,mul(z(1),z(1)))
assert expectation(mul(eb(b,C),mul(w0,w1)),C)==mul(expectation(mul(eb(b,C),w0),C),expectation(mul(eb(b,C),w1),C))
print(f'PASS {count} exact Gaussian normalizations ({sing} singular), {reg} local marginal regressions, {combined} joint gauge/Berezin compensations, {signed} explicit induced skew sign, unchanged-mask and disjoint-factor controls.')
