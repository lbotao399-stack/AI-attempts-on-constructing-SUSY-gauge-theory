#!/usr/bin/env python3
"""R102 exact finite checks, stdlib only. No claim about the physical Gibbs law."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from collections import defaultdict


def cardinal(panel, n):
    k = min(n, len(panel))
    assert k >= 1
    def vol(points):
        return abs(prod(y-x for x,y in combinations(points,2)))
    nodes = max(combinations(panel,k),key=vol)
    def row(x):
        return tuple(prod((Q(x-z,y-z) for z in nodes if z != y),start=Q(1)) for y in nodes)
    for x in panel:
        a = row(x)
        assert max(map(abs,a)) <= 1 and sum(map(abs,a)) <= n
        assert all(sum(c*j**d for j,c in zip(nodes,a)) == x**d for d in range(k))
    return nodes,row


def blocks(grid, maxwidth, thresholds=()):
    # Lift integer momentum representatives, with exact dyadic panels and sign.
    d = defaultdict(list)
    for x in grid:
        key = ((x>0)-(x<0), abs(x).bit_length(), tuple(abs(x)<=u for u in thresholds))
        if len(d[key]) and x-d[key][0]>maxwidth:
            raise AssertionError("fixture dyadic width exceeds cap")
        d[key].append(x)
    return list(d.values())


def clock():
    N=20
    # Genuine positive transfer spectrum and a real symmetric site insertion.
    # Distinct states with equal transfer eigenvalue and nonzero momentum gap.
    eig=list(map(Q,[3,3,2,1]))
    mom=[0,1,3,0]; P=5
    def w(i,j):
        return Q((i+j+2)**2,(1+abs(i-j))**2)
    Z=sum(l**N for l in eig)
    maxgapratio=Q(2,3)   # strict high gap = lambda_low/lambda_high < 2/3
    def nodal(t,p):
        return sum(w(i,j)*eig[i]**(N-t)*eig[j]**t/Z
                   for i,j in product(range(4),repeat=2) if (mom[j]-mom[i])%P==p)
    def forward(p, strict=False, tail=False):
        return [(w(i,j)*eig[i]**N/Z,eig[j]/eig[i]) for i,j in product(range(4),repeat=2)
                if (mom[j]-mom[i])%P==p and
                (eig[i]>eig[j] if strict else eig[i]>=eig[j]) and
                (not tail or eig[j]/eig[i]<maxgapratio)]
    for p in range(P):
        f=forward(p); rev=forward(-p%P,strict=True)
        B=max(sum(m for m,_ in f),sum(m for m,_ in rev))
        for t in range(N+1):
            s=N-t; d=min(t,s)
            two=sum(m*r**t for m,r in f)+sum(m*r**s for m,r in rev)
            assert two==nodal(t,p)==nodal(s,-p%P)
            tail=sum(m*r**t for m,r in forward(p,tail=True))+sum(
                m*r**s for m,r in forward(-p%P,strict=True,tail=True))
            low=sum(m*r**t for m,r in f if r>=maxgapratio)+sum(
                m*r**s for m,r in rev if r>=maxgapratio)
            assert low+tail==two and 0<=tail<=2*B*maxgapratio**d
    assert any(r==1 for _,r in forward(1)) and any(r==1 for _,r in forward(0))
    assert nodal(3,1)!=nodal(17,1) # failing to relabel backward momentum is detectable
    return nodal


def tensor(nodal):
    n=3
    # One product panel in the retained complement of an inner cube; all real
    # grid point values are used, without an interpolated spectator coordinate.
    s=blocks(range(-15,16),8,(3,6,13))
    assert sorted(x for panel in s for x in panel)==list(range(-15,16))
    assert [0] in s
    for panels in product(s,repeat=3):
        assert len({max(map(abs,p))<=6 for p in product(*panels)})==1
    panels=([3,4,5,6,7],s[-2],s[0],next(p for p in s if p[0]==8))
    # Exercise >=n nodes, genuine interpolation, and optional short panels.
    assert max(map(len,panels))>n
    rows=[cardinal(p,n) for p in panels]; nodes=[u for u,_ in rows]
    def value(x):
        t,p,q,r=x; return nodal(t,(p-2*q+3*r)%5)
    def weight(x):
        t,p,q,r=x
        return Q((-1)**((t+p+q+r)%2)*(1+abs(p-q)),1+t+abs(p)+abs(q)+abs(r))
    accum=defaultdict(Q); direct=Q(); cap=Q(); approx=Q(); err=Q()
    maxerr=Q()
    for x in product(*panels):
        vecs=[u(v) for v,(_,u) in zip(x,rows)]
        hats=[prod(c) for c in product(*vecs)]
        assert sum(map(abs,hats))<=n**4 and sum(hats)==1
        v=sum(l*value(j) for j,l in zip(product(*nodes),hats))
        w=weight(x); cap+=abs(w); direct+=w*value(x); approx+=w*v
        err+=w*(value(x)-v); maxerr=max(maxerr,abs(value(x)-v))
        for j,l in zip(product(*nodes),hats): accum[j]+=w*l
    assert direct-err==approx==sum(w*value(j) for j,w in accum.items())
    assert abs(err)<=cap*maxerr and sum(map(abs,accum.values()))<=n**4*cap
    assert min(accum.values())<0<max(accum.values())


def price():
    for k in range(1,12):
        a=Q(1,2**k)
        b=[2**j for j in range(k+1)]
        assert sum(a**-2*r*(a*r)**4 for r in b)==a*a*(32*b[-1]**5-1)/31
        assert sum(a**-2*r*(a*r)**4 for r in b)<Q(32,31)*a**-3
        assert k*(k*(k*k)**3)==k**8
        assert (k+1)*(1+k+k*k+k**3)<=(k+1)**4


if __name__ == '__main__':
    tensor(clock()); price()
    print("PASS: exact forward/strict return clocks, degenerate ties, reversed momentum, gap cutoff, finite Fekete/reproduction, rectangular split, signed tensor weights, dyadic physical price and node count")
