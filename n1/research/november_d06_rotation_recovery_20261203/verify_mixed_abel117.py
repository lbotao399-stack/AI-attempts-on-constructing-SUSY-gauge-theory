#!/usr/bin/env python3
"""Exact finite weighted interval and mixed electric norm checks. No analytic claim."""
from fractions import Fraction as Q
from itertools import product
import random

rng=random.Random(118)
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def n2(x):return sum(a*a for a in x)
def orthogonal(labels,axes):
    n=len(labels); A=eye(n)
    for _ in range(1+rng.randrange(5)):
        i=rng.randrange(n)
        cand=[j for j in range(n) if i!=j and all(abs(labels[i][e]-labels[j][e])<=1 for e in range(axes))]
        j=rng.choice(cand)
        c,s=rng.choice(((Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(0),Q(1))))
        u,v=A[i][:],A[j][:]
        A[i]=[c*a+s*b for a,b in zip(u,v)]
        A[j]=[-s*a+c*b for a,b in zip(u,v)]
    return A
def deg(A,labels,axes):
    return [max(abs(labels[i][e]-labels[j][e]) for i in range(len(A))
                for j in range(len(A)) if A[i][j]) for e in range(axes)]
def rat_product(xs):
    out=Q(1)
    for x in xs:out*=x
    return out

weighted=0;mixed=0;exponents=0;rects=0
for shape in ((5,), (3,4)):
    axes=len(shape)
    # Two finite fiber modes are included; degree constrain only link coordinates.
    labels=list(product(*(range(n) for n in shape),range(2)))
    n=len(labels)
    for seed in range(16):
        ops=[orthogonal(labels,axes) for _ in range(3)]
        ds=[deg(A,labels,axes) for A in ops]
        A=ops[0];d=ds[0]
        x=[Q(rng.randrange(-8,9),7) for _ in range(n)]
        y=mv(A,x)
        base=[Q(rng.randrange(4,8),3) for _ in shape]
        wlow=[rng.randrange(1,4) for _ in shape]
        def u(e,j):return base[e]**(j+wlow[e])
        def v(e,j):return 1/base[e]**(2*j+1)
        def wf(j,ds=None):
            ds=[0]*axes if ds is None else ds
            return rat_product(u(e,j[e]+ds[e])*v(e,max(0,j[e]-ds[e])) for e in range(axes))
        assert sum(wf(j)*z*z for j,z in zip(labels,y))<=sum(wf(j,d)*z*z for j,z in zip(labels,x))
        weighted+=1
        # Verify one actual rectangle block implication, allowing empty intervals.
        for _ in range(12):
            l=[rng.randrange(s+1) for s in shape];m=[rng.randrange(s+1) for s in shape]
            out=[all(l[e]<=j[e]<=m[e] for e in range(axes)) for j in labels]
            ext=[all(max(0,l[e]-d[e])<=j[e]<=m[e]+d[e] for e in range(axes)) for j in labels]
            assert all(A[i][j]==0 for i in range(n) for j in range(n) if out[i] and not ext[j])
            assert sum(z*z for z,flag in zip(y,out) if flag)<=sum(z*z for z,flag in zip(x,ext) if flag)
            rects+=1
        # Exact rational electric square roots. k_j=b^(-2j(j+1)) guarantees
        # both ratio bounds with exponent 4jd+2d²+3d, without pretending these
        # finite k values are actual Bessel eigenvalues.
        def kroot(j):return rat_product(base[e]**(-j[e]*(j[e]+1)) for e in range(axes))
        roots=[kroot(j) for j in labels]
        for m in (2,3):
            total=[sum(d[e] for d in ds[:m]) for e in range(axes)]
            def R(j):
                return rat_product(base[e]**(4*j[e]*total[e]+2*total[e]**2+3*total[e]) for e in range(axes))
            rhs=sum(R(j)*z*z for j,z in zip(labels,x))
            for signs in product((-1,1),repeat=m):
                z=x[:]
                for B,sgn in reversed(list(zip(ops[:m],signs))):
                    z=[w*root**(-sgn) for w,root in zip(z,roots)]
                    z=mv(B,z)
                    z=[w*root**sgn for w,root in zip(z,roots)]
                assert n2(z)<=rhs
                mixed+=1

for j,D,d in product(range(12),range(6),range(6)):
    assert 4*(j+d)*D+2*D*D+3*D+4*j*d+2*d*d+3*d==4*j*(D+d)+2*(D+d)**2+3*(D+d)
    exponents+=1
print("Mixed Abel exact checks passed:",weighted,"arbitrary interval-weight norm bounds,",
      rects,"banded rectangle inclusions,",mixed,"all-sign mixed operator norms,",
      exponents,"degree-sum exponent identities.")
