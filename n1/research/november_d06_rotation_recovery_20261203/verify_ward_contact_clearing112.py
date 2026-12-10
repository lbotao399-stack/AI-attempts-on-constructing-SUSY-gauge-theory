#!/usr/bin/env python3
"""Exact rational full tensor parity-contact fixture and finite-bin clearing."""
from fractions import Fraction as F
from random import Random
from collections import Counter
from itertools import product, permutations

rng=Random(1122)
def P(z): return z*(1-z/4)

def coeff(n,a,b,z,c):
    # Per-orbit, stabilizer-invariant polynomial in the cosine coordinates.
    if n==a==b:
        q=z[n]; r=sum(z[t] for t in range(4) if t!=n)
        v=c[0]
    elif n==a or n==b:
        j=b if n==a else a
        q=z[n];r=z[j];v=c[1]
    elif a==b:
        q=z[n];r=z[a];v=c[2]
    else:
        q=z[n];r=z[a]+z[b];v=c[3]
    return v[0]+v[1]*q+v[2]*r+v[3]*q*r+v[4]*q*q+v[5]*r*r

def scalar(mon, n,a,b,z,c):
    ex=Counter(mon)
    for k,num in Counter([n,a,b]).items():
        if num%2: ex[k]+=1
    assert all(k%2==0 for k in ex.values())
    out=coeff(n,a,b,z,c)
    for k,num in ex.items(): out*=P(z[k])**(num//2)
    return out

def uv(i,j,z,c):
    return coeff(i,i,i,z,c),coeff(i,j,i,z,c),coeff(j,j,i,z,c)

def tensor(i,z,c):
    tr=[j for j in range(4) if j!=i]
    kb=sum(scalar([j],i,j,i,z,c) for j in tr)-scalar([i],i,i,i,z,c)
    v4=sum(scalar([j,a,b],j,a,b,z,c) for j,a,b in product(tr,repeat=3))
    v4-=sum(scalar([i,j,a],a,j,i,z,c) for j,a in product(tr,repeat=2) if j!=a)
    kc=v4-sum(scalar([i,j,j],j,j,i,z,c) for j in tr)
    return kb,kc,v4

def counter(i,z,c):
    tr=[j for j in range(4) if j!=i]
    z0=list(z);z0[i]=F(0)
    kb,kc,v4=tensor(i,z,c)
    pp=P(z[i]); ac=coeff(i,i,i,z,c);bc=F(0);cc=v4
    for j in tr:
        _,u,up=uv(i,j,z,c)
        _,u0,up0=uv(i,j,z0,c)
        r0=up0-u0
        assert pp!=0
        ac+=P(z[j])*(up-u-r0)/pp
        bc+=P(z[j])*(up-r0)
        cc-=pp*P(z[j])*r0
    assert bc-pp*ac==kb
    assert cc-pp*bc==kc
    return ac,bc,cc

def prod(xs):
    p=F(1)
    for x in xs:p*=x
    return p

def interp(x, nodes,vals):
    return sum(v*prod((x-w)/(z-w) for w in nodes if w!=z)
               for z,v in zip(nodes,vals))

def rem(x,nodes):
    return prod(x-z for z in nodes)/((4-x)*prod(4-z for z in nodes))

nodes=[F(10+l,10) for l in range(1,10)]
checks=bins=0
for _ in range(24):
    c=[[F(rng.randint(-7,7),rng.randint(1,5)) for _ in range(6)] for k in range(4)]
    # Arbitrary complete index permutations preserve coefficient structure.
    z=[F(rng.randint(1,9),10) for k in range(4)]
    for perm in permutations(range(4)):
        zp=[F(0)]*4
        for i in range(4):zp[perm[i]]=z[i]
        for i,j,k in product(range(4),repeat=3):
            assert coeff(i,j,k,z,c)==coeff(perm[i],perm[j],perm[k],zp,c)
            checks+=1
    for i in range(4):
        tr=[j for j in range(4) if j!=i]
        assert all(uv(i,j,[F(0)]*4,c)[1]==uv(i,j,[F(0)]*4,c)[2] for j in tr)
        for w in (F(1,8),F(1,16),F(1,32)):
            z=[w*w*F(j+1,4) for j in range(4)]
            x=w*w;y=4*x-x*x
            z0=z[:];z0[i]=F(0)
            z4=z[:];z4[i]=F(4)
            gamma=sum(P(z[j])*((uv(i,j,z4,c)[2]-uv(i,j,z4,c)[1])
                                -(uv(i,j,z0,c)[2]-uv(i,j,z0,c)[1])) for j in tr)
            def vals(zi):
                r=z[:];r[i]=zi
                return counter(i,r,c)
            v=vals(x);t=vals(y);hard=[vals(s) for s in nodes]
            for (a,b,d) in hard:
                assert abs(a)<=1000 and abs(b)<=1000*w*w and abs(d)<=1000*w**4
            l=[v[j]-interp(x,nodes,[k[j] for k in hard])-
               t[j]+interp(y,nodes,[k[j] for k in hard]) for j in range(3)]
            assert l[1]==l[2]==0
            assert l[0]==gamma*(rem(x,nodes)-rem(y,nodes))
            assert abs(l[0])<=10**7*w**4
            bins+=len(hard)+2
print(f"PASS: {checks} complete tensor index permutation checks, {bins} exact rational node identities and contact filter residues")

# Literal four-spin charge congruence for geometric reflections/swaps.
# This is distinct from the antilinear OS map in R111.
import sympy as sp
I=sp.I
s1=sp.Matrix([[0,1],[1,0]])
s2=sp.Matrix([[0,-I],[I,0]])
s3=sp.diag(1,-1)
eye=sp.eye(2)
gm=[sp.kronecker_product(s1,eye),sp.kronecker_product(s2,eye),
    sp.kronecker_product(s3,s1),sp.kronecker_product(s3,s2)]
C=gm[0]*gm[2]
g5=gm[0]*gm[1]*gm[2]*gm[3]
def eq(a,b): assert (a-b).applyfunc(sp.simplify)==sp.zeros(a.rows,a.cols)
pin_count=0
for a in range(4):
    S=I*g5*gm[a]
    eq(S*S,sp.eye(4));eq(S.T*C*S,C)
    assert sp.simplify(S.det())==1
    for j in range(4): eq(S*gm[j]*S,(-1 if j==a else 1)*gm[j])
    pin_count+=1
for a,b in product(range(4),repeat=2):
    if a>=b:continue
    S=I*g5*(gm[a]-gm[b])/sp.sqrt(2)
    eq(S*S,sp.eye(4));eq(S.T*C*S,C)
    assert sp.simplify(S.det())==1
    for j in range(4): eq(S*gm[j]*S,gm[b if j==a else a if j==b else j])
    pin_count+=1
print(f"PASS: {pin_count} literal spin charge-preserving oriented reflection/permutation determinants")
