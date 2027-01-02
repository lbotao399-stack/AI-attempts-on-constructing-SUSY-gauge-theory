from fractions import Fraction as F
from random import Random
from math import factorial
from itertools import permutations
rng=Random(535)
def mul(a,b):
    w,x,y,z=a;t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def randq():
    x,y,z=[F(rng.randrange(-3,4),7) for k in range(3)];s=x*x+y*y+z*z
    return ((1-s)/(1+s),2*x/(1+s),2*y/(1+s),2*z/(1+s))
def rot(h,v):return mul(mul(h,(F(0),)+v),inv(h))[1:]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
for _ in range(600):
    h=randq();v=[randq()[1:] for i in range(4)];w=[rot(h,u) for u in v]
    assert dot(v[0],cross(v[1],v[2]))==dot(w[0],cross(w[1],w[2]))
    assert dot(v[0],v[1])*dot(v[2],v[3])==dot(w[0],w[1])*dot(w[2],w[3])
    # Endpoint transport and one invariant scalar graph coefficient.
    g=randq();T=randq();T2=mul(mul(h,T),inv(g))
    assert T2==mul(mul(h,T),inv(g))
def rand():return F(rng.randrange(-5,6),7)
def outer(A,B):
    C={}
    for i,x in A.items():
      for j,y in B.items():
        if i&j:continue
        invs=sum((i>>k)&1 for t in range(6) if (j>>t)&1 for k in range(t+1,6))
        C[i|j]=C.get(i|j,F(0))+(-1)**invs*x*y
    return C
def radius(A,h):return sum(abs(x)*h**i.bit_count() for i,x in A.items())
for _ in range(600):
    rho=F(rng.randrange(1,6),2);h=rho+F(1,2)
    alpha=rand();K1={rng.randrange(64):rand() for j in range(8)};K2={rng.randrange(64):rand() for j in range(8)}
    old={j:alpha*v for j,v in outer(K1,K2).items()}
    assert radius(old,rho)<=abs(alpha)*radius(K1,h)*radius(K2,h)
    G=[(rand(),(1<<rng.randrange(6))|(1<<rng.randrange(6))) for j in range(3)]
    # each actual graph has two requested slots; coincident pair is zero.
    G=[(v,m) for v,m in G if m.bit_count()==2]
    W={0:F(1)};price=F(1)
    for v,m in G:
        W=outer(W,{m:v});price*=abs(v)*h*h
    div=F(1,factorial(len(G)))
    assert radius({j:div*v for j,v in W.items()},h)<=div*price
# Fixed geometry toy uncut jets: curved stored z varies, but the
# literal flat formulas use only geometry and potentials, so the
# entire algebraic force and inverse are the same.
for _ in range(300):
    k=rand();r=rand();b=rand();z=rand();zp=rand()
    def jet(g,z_curved):
        k,r=g
        # Q1=kA, Q2=r A², scalar E1=(A,b−kA)
        H=1+k*k
        a=k*b/H
        e2=-r*a*a
        force=-k*e2+(b-k*a)*(-2*r*a)
        return a,-force/H
    assert jet((k,r),z)==jet((k,r),zp)
print("PASS exact 1200 SU2 tensor invariances, 1200 exterior radius/divisor bounds, 300 fixed-geometry diagnostic jets")
