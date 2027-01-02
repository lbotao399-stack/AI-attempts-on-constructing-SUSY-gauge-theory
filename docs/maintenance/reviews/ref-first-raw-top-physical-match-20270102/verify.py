from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random
rng=Random(9735)
Z=(F(0),)*3
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(c,a):return tuple(c*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def br(a,b):return scale(-2,cross(a,b))
def qmul(a,b):return (a[0]*b[0]-dot(a[1:],b[1:]),*add(add(scale(a[0],b[1:]),scale(b[0],a[1:])),scale(-1,cross(a[1:],b[1:]))))
Q0=(F(0),)*4; Q1=(F(1),*Z)
def exp(a):
    aa=(F(0),*a);p=[Q1]
    for i in range(1,5):p.append(qmul(p[-1],aa))
    return [scale(F(1,factorial(i)),p[i]) for i in range(5)]
def pmul(a,b):return [tuple(sum(qmul(a[j],b[i-j])[k] for j in range(i+1)) for k in range(4)) for i in range(5)]
def pconj(a):return [(v[0],*scale(-1,v[1:])) for v in a]
def path(seq):
    p=[Q1]+[Q0]*4
    for a in seq:p=pmul(p,exp(a))
    return p
def jets(seq):
    a=b=c=Z
    for x in reversed(seq):
        a,b,c=add(x,a),add(b,scale(F(1,2),br(x,a))),add(add(c,scale(F(1,2),br(x,b))),scale(F(1,12),add(br(x,br(x,a)),br(a,br(a,x)))))
    return a,b,c
def sjet(seq):
    a,b,c=jets(seq)
    return a,b,add(c,scale(-dot(a,a)/6,a))
n=3
sites=list(product(range(n),repeat=4))
U={(x,i):tuple(F(rng.randint(-5,5),rng.randint(1,5)) for _ in range(3)) for x in sites for i in range(4)}
def shift(x,i,s):return tuple((v+s*(k==i))%n for k,v in enumerate(x))
def read(x,steps):
    seq=[]
    for i,s in steps:
        y=shift(x,i,s)
        seq.append(U[(x,i)] if s==1 else scale(-1,U[(y,i)]))
        x=y
    return x,seq
def face(x,i,j):return read(x,[(i,1),(j,1),(i,-1),(j,-1)])[1]
cnt=0
for _ in range(250):
    x=rng.choice(sites);i,j=rng.sample(range(4),2);p=face(x,i,j);P=path(p);a,b,c=sjet(p)
    assert [P[k][1:] for k in (1,2,3)]==[a,b,c]
    assert -P[3][0]==dot(a,b)
    assert -P[4][0]==dot(a,c)+dot(b,b)/2+dot(a,a)**2/8
    terms=[]; weights=[]
    for z in range(rng.randrange(1,5)):
        steps=[(rng.randrange(4),rng.choice([-1,1])) for _ in range(rng.randrange(0,14))]
        y,route=read(x,steps);i,j=rng.sample(range(4),2)
        seq=face(y,i,j);T=path(route);Fq=path(seq)
        real=pmul(pmul(T,Fq),pconj(T))
        t1,t2,_=jets(route);f1,f2,f3=sjet(seq)
        e1=f1;e2=add(f2,br(t1,f1));e3=add(add(f3,br(t1,f2)),add(br(t2,f1),scale(F(1,2),br(t1,br(t1,f1)))))
        assert [real[k][1:] for k in (1,2,3)]==[e1,e2,e3]
        terms.append([real[k][1:] for k in range(5)]);weights.append(F(rng.randint(-5,5),7));cnt+=1
    E=[tuple(sum(w*a[k][i] for w,a in zip(weights,terms)) for i in range(3)) for k in range(5)]
    for degree,expect in [(3,dot(E[1],E[2])),(4,dot(E[1],E[3])+dot(E[2],E[2])/2)]:
        pair=sum(w*v*dot(a[k],b[degree-k])/2 for w,a in zip(weights,terms) for v,b in zip(weights,terms) for k in range(degree+1))
        assert pair==expect
    cnt+=5
# physical signed affine pivot acts by exact torus root permutation.
for perm in [(0,1,2,3),(2,0,3,1),(3,2,1,0)]:
  for signs in product((-1,1),repeat=4):
    p=(1,2,0,1)
    mapped={tuple((p[i]+signs[i]*(x[perm[i]]-p[perm[i]]))%n for i in range(4)) for x in sites}
    assert len(mapped)==len(sites);cnt+=1
print("PASS",cnt,"actual signed physical BCH/chord/Ad/ordered-row and affine diagnostics")
