"""Independent exterior matrices for the measured commutators and ordered signs."""
import numpy as np
from itertools import product
from fractions import Fraction
from random import Random

# 4 centered coordinates, two equation and two ordinary source coordinates.
n=4
size=1<<(n+4)
def elt(i,c=1):
    v=np.zeros(size,dtype=object)
    v[i]=c
    return v

def mul(a,b):
    out=elt(0,0)
    for i in map(int,np.flatnonzero(a)):
        for j in map(int,np.flatnonzero(b)):
            if i&j: continue
            s=sum((j&((1<<k)-1)).bit_count() for k in range(8) if i>>k & 1)
            out[i+j]+=(-1)**s*a[i]*b[j]
    return out

def diff(a,i):
    out=elt(0,0)
    for j in map(int,np.flatnonzero(a)):
        if j>>i & 1:
            out[j^(1<<i)]=(-1)**(j% (1<<i)).bit_count()*a[j]
    return out

def dot(a,b):
    return sum(mul(x,y) for x,y in zip(a,b))

def exp(a):
    v=r=elt(0)
    for k in range(1,5):
        v=mul(v,a)*Fraction(1,k)
        r=r+v
    return r

rng=Random(812)
def mat(p,q):
    return np.array([[rng.randint(-2,2) for j in range(q)] for i in range(p)],dtype=object)
def skew(p):
    a=mat(p,p)
    return a-a.T
def same(a,b):
    assert all(a==b), np.flatnonzero(a-b)

C=np.kron(np.eye(2,dtype=object),np.array([[0,1],[-1,0]],dtype=object))
D=-C@skew(4)
b=-C@skew(4)
K=-(np.eye(4,dtype=object)-D)@C
B=-b@C
half=Fraction(1,2)
var=np.array([elt(1<<k) for k in range(8)])
X,xi,eta=var[:4],var[4:6],var[6:]
f,df=mat(4,2)@xi,mat(4,2)@xi
r,dr=mat(4,2)@eta,mat(4,2)@eta
N,dN=skew(2),skew(2)

def measure(Y,t=0):
    F,R=f+t*df,r+t*dr
    P=-C@(F+R)
    scalar=dot(F,C@R)+half*dot(R,C@R)-half*dot(eta,(N+t*dN)@eta)
    A=exp(scalar-dot(R,X))
    Z=elt(0,0)
    for j in map(int,np.flatnonzero(Y)):
        v=elt(0,Y[j])
        for i in range(8):
            if j>>i&1:
                v=mul(v,X[i]+P[i] if i<n else var[i])
        Z+=v
    return mul(A,Z)

def gluino(Y,i):
    return mul((D@X)[i],Y)-sum(K[i,j]*diff(Y,j) for j in range(4))

def gauge(Y):
    term=mul(-half*dot(X,C@b@X)+half*np.trace(b)*elt(0),Y)
    term-=dot(b@X,[diff(Y,j) for j in range(4)])
    return term+half*sum(B[i,j]*diff(diff(Y,j),i) for i,j in product(range(4),repeat=2))

u=dr+b.T@f
v=-C@(df+u)
s=dot(df,C@r)-half*dot(eta,dN@eta)+half*dot(f,B@f)
def delta(Y):
    return mul(s-dot(u,X),Y)+dot(v,[diff(Y,i) for i in range(4)])
def no_quadratic(Y):
    return delta(Y)-half*mul(dot(f,B@f),Y)
assert np.any(no_quadratic(elt(0))!=delta(elt(0)))
target=-(-C@dr-D@C@df-C@b.T@f)
for j in range(16):
    Y=elt(j)
    Z=measure(Y)
    for i in range(4):
        same(gluino(Z,i)-measure(gluino(Y,i)),measure(mul((C@r+D@C@f)[i],Y)))
        same(gluino(delta(Y),i)-delta(gluino(Y,i)),mul(target[i],Y))
    # At most four odd sources, so polynomial degree at most four in t.
    slope=(8*(measure(Y,1)-measure(Y,-1))-(measure(Y,2)-measure(Y,-2)))*Fraction(1,12)
    same(slope+gauge(Z)-measure(gauge(Y)),measure(delta(Y)))

for length in range(1,6):
    pairs=[(i,j) for i in range(length) for j in range(i+1,length)]
    for l,p,h in product(product([0,1],repeat=length),repeat=3):
        z=[(a+b)%2 for a,b in zip(l,p)]
        cut=sum(z[i]*z[j]*(1-h[i])*h[j] for i,j in pairs)
        sign=cut+sum(p[i]*l[j]*h[i]*h[j] for i,j in pairs)
        trans=sum(h)+sum(l[i]*l[j]*h[i]*h[j] for i,j in pairs)
        restore=cut+sum(z[i]*l[j]*h[i]*h[j] for i,j in pairs)
        assert (sign+trans+restore)%2==sum(h)%2
print("Measured gauge, gluino, free-endpoint records and subset transpose signs through length five passed")
