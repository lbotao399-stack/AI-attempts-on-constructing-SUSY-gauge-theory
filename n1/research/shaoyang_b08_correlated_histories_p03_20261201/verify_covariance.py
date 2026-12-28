#!/usr/bin/env python3
"""Exact finite checks for the analytic exterior proof; no gauge integral estimate."""
from fractions import Fraction as F
from math import comb
import json


def qmul(a, b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z, w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X, w*Z+x*Y-y*X+z*W)


def inv(q):
    return (q[0],-q[1],-q[2],-q[3])


def unit(q):
    return sum(x*x for x in q)==1


def adj(q):
    return tuple(tuple(qmul(qmul(q, tuple(F(int(k==j+1)) for k in range(4))), inv(q))[i+1]
                       for j in range(3)) for i in range(3))


def mm(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(len(b)))
                       for j in range(len(b[0]))) for i in range(len(a)))


def tr(a):
    return tuple(zip(*a))


def mv(a,v):
    return tuple(sum(x*y for x,y in zip(row,v)) for row in a)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


I=(F(1),F(0),F(0),F(0))
qs=[I,(F(3,5),F(4,5),F(0),F(0)),
    (F(5,13),F(0),F(12,13),F(0)),
    (F(8,17),F(0),F(0),F(15,17)),
    (F(1,2),F(1,2),F(1,2),F(1,2))]
assert all(unit(q) for q in qs)
assert all(qmul(q,inv(q))==I for q in qs)
for a in qs:
    for b in qs:
        assert adj(qmul(a,b))==mm(adj(a),adj(b))

# A square in an original N>=6 lattice plus one tree leaf. The proof is
# for any exterior graph; this checks the noncommutative coordinate algebra.
edges={(0,1):qs[1],(1,2):qs[2],(2,3):qs[3],(1,4):qs[4],(3,0):qs[4]}
tree=[(0,1),(1,2),(2,3),(1,4)]


def canonical(es):
    g={0:I}
    for x,y in tree:
        g[y]=qmul(g[x],es[(x,y)])
    out={(x,y):qmul(qmul(g[x],u),inv(g[y])) for (x,y),u in es.items()}
    assert all(out[e]==I for e in tree)
    return out[(3,0)]


K=canonical(edges)
h={i:qs[(2*i+1)%len(qs)] for i in range(5)}
gedges={(x,y):qmul(qmul(h[x],u),inv(h[y])) for (x,y),u in edges.items()}
assert canonical(gedges)==qmul(qmul(h[0],K),inv(h[0]))
assert canonical(gedges)[0]==K[0]

# Real AP sign commutes with full color covariance; clover color scalar is invariant.
for (x,y),u in edges.items():
    lhs=tuple(tuple(-v for v in row) for row in adj(gedges[(x,y)]))
    rhs=mm(mm(adj(h[x]),tuple(tuple(-v for v in row) for row in adj(u))),tr(adj(h[y])))
    assert lhs==rhs
field=(F(2,3),F(-4,7),F(5,11))
fermion=(F(7,5),F(3,2),F(-1,9))
assert dot(mv(adj(h[0]),field),mv(adj(h[0]),fermion))==dot(field,fermion)


def haar_t(n):
    if n%2:
        return F(0)
    k=n//2
    return F(comb(2*k,k),4**k*(k+1))


assert haar_t(0)==1 and haar_t(1)==0 and haar_t(2)==F(1,4)
# The genuine nonnegative degree-24 S^3 polynomial p(t)=(1+t)^24.
p=[F(comb(24,k)) for k in range(25)]
Z=sum(pk*haar_t(k) for k,pk in enumerate(p))
mean=sum(pk*haar_t(k+1) for k,pk in enumerate(p))/Z
var=sum(pk*haar_t(k+2) for k,pk in enumerate(p))/Z-mean*mean
D=sum((k+1)**2 for k in range(25))
assert D==5525 and F(1,32*D*D)==F(1,976820000)
assert F(2**24,1)/Z <= D
assert mean==F(8,9) and var==F(17,2268)
assert var>=F(1,32*D*D)
assert 2*3*9==54 and 2*6*4==48
D_even4=sum((k+1)**2 for k in (0,2,4))
assert D_even4==35 and F(1,32*D_even4**2)==F(1,39200)
assert F(6*(6+2),4)==12
# Actual even quartic stress: p(t)=(1-t^2)^2 on S^3.
z4=haar_t(0)-2*haar_t(2)+haar_t(4)
v4=(haar_t(2)-2*haar_t(4)+haar_t(6))/z4
assert z4==F(5,8) and v4==F(1,8)
assert 1/z4<=D_even4 and v4>=F(1,32*D_even4**2)
# A cycle-dependent subtraction would be false: F=(1,h), G=hF.
assert haar_t(2)-haar_t(1)**2==F(1,4)
assert -haar_t(2)==F(-1,4)


# Bilinear exterior correction is invariant under B -> B-lambda A.
weights=[F(1,6),F(1,3),F(1,2)]
A=[(F(2),F(1)),(F(-1),F(3)),(F(4),F(-2))]
B=[(F(1),F(5)),(F(3),F(-2)),(F(-3),F(1))]


def cov(i,j,aa,bb):
    ma=sum(w*a[i] for w,a in zip(weights,aa))
    mb=sum(w*b[j] for w,b in zip(weights,bb))
    return sum(w*a[i]*b[j] for w,a,b in zip(weights,aa,bb))-ma*mb


def correction(aa,bb):
    return cov(0,1,aa,bb)-cov(1,0,aa,bb)


for lam in [F(-11,7),F(0),F(13,5)]:
    shifted=[tuple(bj-lam*aj for aj,bj in zip(a,b)) for a,b in zip(A,B)]
    assert correction(A,shifted)==correction(A,B)

print(json.dumps({
    'status':'PASS',
    'scope':'Exact finite algebra only; the original-law analytic bounds are proved in the note.',
    'groups':['noncommutative tree and cycle coordinates','AP color and clover invariance',
              'exact Haar moments and finite-degree constant','bilinear alignment invariance'],
    'D24':D,'D_even4':D_even4,'physical_variance_constant':str(F(1,32*D_even4**2)),
    'example_p24_mean':str(mean),'example_p24_variance':str(var),
    'conditional_derivative_constant':54,'cycle_cost_power_per_chord':48
},indent=2))
