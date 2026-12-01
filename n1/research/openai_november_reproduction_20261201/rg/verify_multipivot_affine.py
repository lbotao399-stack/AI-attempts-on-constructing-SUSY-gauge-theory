#!/usr/bin/env python3
"""Exact finite product and mixed derivative checks for affine restoration."""
from itertools import product, combinations
import sympy as s

u,v=s.symbols('u v')
counts=0
for n in [1,2,3]:
    xs=list(product([0,1], repeat=n))
    # Use joint source dependence at the first pivot, and different
    # first-source variation elsewhere. Means are normalized jets.
    p=[s.Rational(i+2,8)+(i+1)*u+(i%2+1)*v+2*u*v for i in range(n)]
    q=[s.Rational(i+3,9)+2*u+(2-i)*v+(i+1)*u*v for i in range(n)]
    mu=lambda i,a:p[i] if a else 1-p[i]
    nu=lambda i,a:q[i] if a else 1-q[i]
    dif=lambda i,a:mu(i,a)-nu(i,a)
    def one(M,i):
        return {x:s.expand(M[x]+sum(dif(i,a)*M[x[:i]+(a,)+x[i+1:]]
                                   for a in [0,1])) for x in xs}
    def calc(M,order):
        for i in order: M=one(M,i)
        return M
    def mean(M,K):
        return s.expand(sum(M[x]*s.prod(K(i,a) for i,a in enumerate(x)) for x in xs))
    F={x:s.prod((a+1+i) for i,a in enumerate(x))+u*sum(x)+v*sum(x)**2+u*v
       for x in xs}
    R=calc(F,range(n))
    T=calc(F,reversed(range(n)))
    for x in xs: assert s.expand(R[x]-T[x])==0
    counts+=len(xs)
    P=mean(R,nu)-mean(F,mu)
    for a,b in [(0,0),(1,0),(0,1),(1,1)]:
        assert s.expand(s.diff(P,u,a,v,b))==0
        counts+=1
    C=calc({x:1 for x in xs},range(n))
    assert set(C.values())=={1}
    counts+=1
    for i,j in combinations(range(n),2):
        G={x:2*x[i]+u for x in xs}
        H={x:3*x[j]+v for x in xs}
        GH={x:G[x]*H[x] for x in xs}
        A,B,AB=calc(G,[i]),calc(H,[j]),calc(GH,[i,j])
        for x in xs: assert s.expand(AB[x]-A[x]*B[x])==0
        counts+=len(xs)
        same={x:x[i]**2 for x in xs}
        one_x=calc({x:x[i] for x in xs},[i])
        one_x2=calc(same,[i])
        assert any(s.expand(one_x[x]**2-one_x2[x])!=0 for x in xs)
        counts+=1
print(f'PASS: {counts} exact affine restoration and mixed derivative checks')
for n in [2,3]:
    vals=dict()
    for xs in product([0,1], repeat=n):
        vals[xs]=s.Integer(1+sum((i+1)*a for i,a in enumerate(xs)))+u*sum(xs)**2+v*sum(xs)+u*v
    def prob(x,which):
        i=len(x)
        base=s.Rational(2+sum(x)+which,9)
        return base+(1+sum(x))*u+(which+i)*v+(i+which+1)*u*v
    def K(M,which):
        i=len(next(iter(M)))-1
        out={}
        for x in product([0,1],repeat=i):
            p=prob(x,which)
            out[x]=s.expand((1-p)*M[x+(0,)]+p*M[x+(1,)])
        return out
    F=vals.copy()
    G=F.copy()
    for i in range(n-1,-1,-1):
        M,P=K(G,0),K(G,1)
        for x in F: F[x]=s.expand(F[x]+M[x[:i]]-P[x[:i]])
        G=M
    for _ in range(n): F=K(F,1)
    assert s.expand(F[()]-G[()])==0
    for a,b in [(0,0),(1,0),(0,1),(1,1)]:
        assert s.expand(s.diff(F[()]-G[()],u,a,v,b))==0
        counts+=1
print(f'PASS: {counts} total including sequential backward contacts')
