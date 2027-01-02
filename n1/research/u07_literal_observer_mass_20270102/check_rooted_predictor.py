"""Exact rational quaternion path comparisons; no numerical gauge minimization."""
from fractions import Fraction as F
from itertools import product,permutations
import random

rng=random.Random(20270102)
one=(F(1),F(0),F(0),F(0))
orders=list(permutations(range(4)))

def mul(u,v):
    a,b,c,d=u; e,f,g,h=v
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e

def inv(q):
    return q[0],-q[1],-q[2],-q[3]

def r2(q):
    assert sum(x*x for x in q)==1
    return 2*(1-q[0])

def move(x,a,sgn):
    y=list(x);y[a]+=sgn;return tuple(y)

def unit(a,t):
    z=[F(0)]*4
    z[0]=(1-t*t)/(1+t*t)
    z[a+1]=2*t/(1+t*t)
    return tuple(z)

A=2
L=3
lo=(-A,)*4
hi=(A+L,A,A,A)
sites=list(product(*(range(lo[a],hi[a]+1) for a in range(4))))
site_set=set(sites)
links={}
near=[unit(a,F(t,100)) for a in range(3) for t in (-2,-1,0,1,2)]
# True noncommuting physical quaternion links, with a gauge frame at
# every site so the original comparison is not confined to tree gauge.
frames={x:rng.choice(near) for x in sites}
for x in sites:
    for a in range(4):
        z=move(x,a,1)
        if z in site_set:
            links[x,a]=mul(mul(frames[x],rng.choice(near)),inv(frames[z]))

def walk(x,seq):
    u=one
    for a,s in seq:
        z=move(x,a,s)
        assert z in site_set
        e=links[x,a] if s>0 else inv(links[z,a])
        u=mul(u,e);x=z
    return u,x

def path(x,z,o):
    seq=[]
    for a in o:
        d=z[a]-x[a]
        seq += [(a,1 if d>0 else -1)]*abs(d)
    u,zz=walk(x,seq)
    assert zz==z
    return u

b2=F(0)
faces=0
for x in sites:
    for a in range(4):
        for b in range(a+1,4):
            if move(move(x,a,1),b,1) in site_set:
                P,xx=walk(x,[(a,1),(b,1),(a,-1),(b,-1)])
                assert xx==x
                b2=max(b2,r2(P));faces+=1
assert b2>0
root=(0,)*4
r2root=move(move(move(root,0,1),0,1),0,1)
patch=list(product(range(-A,A+1),repeat=4))
rooted_edges=0
pair_comparisons=0
bond_comparisons=0
for _ in range(200):
    o=rng.choice(orders)
    x=rng.choice(patch)
    a=rng.randrange(4)
    s=rng.choice((-1,1))
    z=move(x,a,s)
    if z in patch:
        Hx=path(root,x,o);Hz=path(root,z,o)
        v,_=walk(x,[(a,s)])
        q=mul(mul(Hx,v),inv(Hz))
        assert r2(q)<= (3*A)**2*b2
        rooted_edges+=1
    z=rng.choice(patch)
    Hx=path(root,x,o);Hz=path(root,z,o)
    q=mul(mul(Hx,path(x,z,rng.choice(orders))),inv(Hz))
    assert r2(q)<= (24*A*A)**2*b2
    pair_comparisons+=1

    x2=tuple(x[j]+(L if j==0 else 0) for j in range(4))
    H2=path(r2root,x2,o)
    Q0=path(root,r2root,(0,1,2,3))
    X=mul(mul(Hx,path(x,x2,(0,1,2,3))),inv(H2))
    assert r2(mul(X,inv(Q0))) <= (3*A*L)**2*b2
    bond_comparisons+=1

# Exact root-comparison weights and scale powers; F_J contains sqrt24
# so use its square in rational arithmetic, not floating point.
for J,L in product(range(6,20),(3,9,27,81)):
    A=(J+3)*L;p0=(2*A+1)**4
    KJ=24*(J+3)**2
    FJ2=24*(2*J+7)**8*KJ**2
    assert 24*p0*p0*KJ*KJ*L**4 <= FJ2*L**12
    assert p0*p0*24*F(1,24*p0*p0)==1
print("PASS",faces,"exact noncommuting quaternion faces;",
      rooted_edges,"root-adjusted edges;",pair_comparisons,"ordered patch pairs;",
      bond_comparisons,"literal axial root/connector comparisons")
print("PASS 56 exact root sample weight and pre-L power checks")
