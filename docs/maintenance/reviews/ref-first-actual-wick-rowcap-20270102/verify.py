from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(991)
I=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a;t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def prod(qs):
    a=I
    for b in qs:a=mul(a,b)
    return a
def randq(den):
    x,y,z=[F(rng.randrange(-2,3),den) for _ in range(3)];s=x*x+y*y+z*z
    return ((1-s)/(1+s),2*x/(1+s),2*y/(1+s),2*z/(1+s))
def dist2(a,b):return sum((x-y)**2 for x,y in zip(a,b))
L=3;M=2;n=L*M;d0=F(1,10);eta=F(1,5)
def adv(x,i,k=1,N=n):
    y=list(x);y[i]=(y[i]+k)%N;return tuple(y)
def parent(x):return tuple(((z+(L-1)//2)//L)%M for z in x)
cache={};pert=[{},{}];gau={}
def C(x,i):
    key=(x,i)
    if key not in cache:
        cache[key]=randq(180)
        assert dist2(cache[key],I)<=(eta/4)**2
    return cache[key]
def R(x,i):
    p=parent(x)
    return I if p==parent(adv(x,i)) else C(p,i)
def G(x):
    if all(z%L==0 for z in x):return I
    if x not in gau:gau[x]=randq(4)
    return gau[x]
def V(j,x,i):
    key=(x,i)
    if key not in pert[j]:
        pert[j][key]=randq(40)
        assert dist2(pert[j][key],I)<=(2*d0)**2
    return prod((G(x),pert[j][key],R(x,i),inv(G(adv(x,i)))))
def face(U,x,i,j,N=n):
    y=adv(x,i,N=N);z=adv(x,j,N=N)
    return prod((U(x,i),U(y,j),inv(U(z,i)),inv(U(x,j))))
count=0
for _ in range(500):
    x=tuple(rng.randrange(n) for _ in range(4))
    i,j=rng.sample(range(4),2)
    p=parent(x)
    assert face(R,x,i,j) in (I,face(C,p,i,j,M))
    assert dist2(V(0,x,i),V(1,x,i))<=(4*d0)**2
    for k in range(2):
        assert dist2(face(lambda z,d:V(k,z,d),x,i,j),I)<=(eta+8*d0)**2
        q=tuple(rng.randrange(M) for _ in range(4));root=tuple(L*z for z in q)
        r=prod(V(k,adv(root,i,v),i) for v in range(L))
        assert dist2(r,C(q,i))<=(2*L*d0)**2
    count+=6
# Literal open path rows: transpose particle end is the fine direction,
# and removal*hole end is likewise fixed fine.
def mat(A,B):return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))]for i in range(len(A))]
def tr(A):return list(map(list,zip(*A)))
def row(A):return max(sum(v) for v in A)
def both(A):return max(row(A),row(tr(A)))
for _ in range(400):
    f=4;c=3
    rp=[[F(rng.randrange(8),8) for j in range(f)]for i in range(f)]
    rm=[[F(rng.randrange(8),8) for j in range(f)]for i in range(f)]
    ep=[[F(rng.randrange(8),8) for j in range(f)]for i in range(c)]
    eh=[[F(rng.randrange(8),8) for j in range(c)]for i in range(f)]
    p1=tr(mat(ep,rp));p2=mat(rm,eh)
    e=max(row(tr(ep)),row(eh))
    assert row([p1[i]+p2[i] for i in range(f)])<=(both(rp)+both(rm))*e
    count+=1
print(f"PASS {count} exact rational compatible-pair curvature/straight and native fine-end orientation identities")
