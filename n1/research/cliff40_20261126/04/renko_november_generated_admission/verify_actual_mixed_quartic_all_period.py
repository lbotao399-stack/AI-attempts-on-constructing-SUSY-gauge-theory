#!/usr/bin/env python3
"""Exact finite algebra only, not a physical law simulation."""
from fractions import Fraction as F
from itertools import product

def mat(a,b,c,d):return ((F(a),F(b)),(F(c),F(d)))
def add(a,b):return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))
def neg(a):return tuple(tuple(-x for x in u) for u in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def inv(a):
    (x,y),(z,w)=a; d=x*w-y*z
    return mat(w/d,-y/d,-z/d,x/d)

# Exact noncommuting 2x2 controls for deterministic-right identities.
ms=[mat(2,a,b,3) for a,b in product([-1,0,1],repeat=2)]
qs=[mat(a,b,0,c) for a,b,c in product([-1,0,1],repeat=3)]
n=0
for m,m0,q,q0 in product(ms,ms,qs,qs):
    r,r0=inv(m),inv(m0)
    a,a0=mul(r,q),mul(r0,q0)
    assert sub(a,a0)==sub(mul(r,sub(q,q0)),mul(mul(r,sub(m,m0)),a0))
    assert sub(mul(q,a),mul(q0,a0))==add(mul(q,sub(a,a0)),mul(sub(q,q0),a0))
    n+=2
print("noncommuting resolvent and safe Schur identities",n)

# Exact weighted centered variance and bilinear (real subcase) covariance.
weights=(F(9,25),F(16,25))
def E(a):return sum(p*x for p,x in zip(weights,a))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def sq(a):return E(tuple(x*x for x in a))
n=0
for x1,x2,y1,y2,x0,y0 in product([-2,-1,0,1,2],repeat=6):
    x=(F(x1),F(x2));y=(F(y1),F(y2))
    xc=diff(x,(E(x),)*2);yc=diff(y,(E(y),)*2)
    assert sq(xc)<=sq(diff(x,(x0,)*2))
    cv=E(tuple(a*b for a,b in zip(xc,yc)))
    assert cv*cv<=sq(diff(x,(x0,)*2))*sq(diff(y,(y0,)*2))
    n+=2
print("centered finite weighted covariance bounds",n)

# A single active sample (probability 9/25), scalar RMS exactly 3/5
# times each component's deterministic displacement.
n=0
for a,b,c,d,x0,y0 in product([-1,0,1],repeat=6):
    X=(F(x0+a),F(x0));Y=(F(y0+b),F(y0))
    Z=(F(c),F(0));K=(F(d),F(0))
    s=F(3,5); h=F(2)
    assert sq(diff(X,(x0,)*2))<=s*s
    assert sq(diff(Y,(y0,)*2))<=s*s
    err=abs(E(tuple(x*y for x,y in zip(X,Y)))-x0*y0)
    assert err<=2*h*s
    cov=abs(E(tuple(z*k for z,k in zip(Z,K)))-E(Z)*E(K))
    assert cov<=s*s
    # Three colors and six products with common conservative envelope.
    assert (3*cov+6*err)/3<=s*s+4*h*s
    n+=5
print("actual coefficient-error algebra finite controls",n)

n=0
for a,b,k in product(range(-8,9),range(-8,9),range(0,12)):
    q=F(a,6);q0=F(b,6);b2=F(k,2)
    if abs(q0)>=b2/3 and abs(q-q0)<=b2/6:
        assert abs(q)>=b2/6;n+=1
print("strict lower transfer",n)

# Three quaternionic compressed minors, common spin-coordinate sign only.
# Complex Gaussian integer arithmetic is exact on these small built-in integers.
n=0
z=list(product([-1,0,1],repeat=2))
def cmul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def cconj(z):return (z[0],-z[1])
pairs=[(f,d) for f,d in product(z,z)]
for i,j in product(range(len(pairs)),repeat=2):
    k=(i+3*j)%len(pairs);ds=[]
    for t in (i,j,k):
        f,d=pairs[t];a=cmul(f,cconj(f));b=cmul(d,(-d[0],d[1]))
        det=(a[0]-b[0],a[1]-b[1])
        assert det==(sum(x*x for x in f+d),0) and det[0]>=0
        ds.append(det[0]);n+=1
    for common in [-1,1]:
        assert abs(sum(common*v for v in ds))>=max(ds)
        n+=1
print("all-flat three-color quaternionic noncancellation",n)
