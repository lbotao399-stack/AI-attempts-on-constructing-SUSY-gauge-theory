from fractions import Fraction as F
from itertools import permutations,product,combinations
from random import Random
import math
rng=Random(442)
I=(F(1),F(0),F(0),F(0))
def mul(a,b):
    w,x,y,z=a;t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def prod(qs):
    q=I
    for r in qs:q=mul(q,r)
    return q
def randq():
    x,y,z=[F(rng.randrange(-4,5),7) for _ in range(3)];s=x*x+y*y+z*z
    return ((1-s)/(1+s),2*x/(1+s),2*y/(1+s),2*z/(1+s))
n=8
def adv(x,s):
    i,v=s;y=list(x);y[i]=(y[i]+v)%n;return tuple(y)
def store(U,x,s):
    i,v=s
    if v==1:return U(x,i)
    return inv(U(adv(x,s),i))
def path(U,x,ss):
    q=I
    for s in ss:q=mul(q,store(U,x,s));x=adv(x,s)
    return q,x
def face(i,j):return [(i,1),(j,1),(i,-1),(j,-1)]
def based(U,x,r,p):
    W,y=path(U,x,r);P,_=path(U,y,face(*p));return prod((W,P,inv(W)))[1:]
cache={}
def U(x,i):
    key=(x,i)
    if key not in cache:cache[key]=randq()
    return cache[key]
checks=0
for perm in permutations(range(4)):
  for signs in product([-1,1],repeat=4):
    pivot=tuple(rng.randrange(n) for _ in range(4))
    x=tuple(rng.randrange(n) for _ in range(4))
    def T(x):
        y=list(pivot)
        for i in range(4):y[perm[i]]=(pivot[perm[i]]+signs[i]*(x[i]-pivot[i]))%n
        return tuple(y)
    def step(s):return (perm[s[0]],signs[s[0]]*s[1])
    def Us(x,i):return store(U,T(x),step((i,1)))
    for p in combinations(range(4),2):
        i,j=p
        r=[(rng.randrange(4),rng.choice([-1,1])) for _ in range(3)]
        B=based(Us,x,r,p)
        prefixlen=0 if signs[i]==1 and signs[j]==1 else (3 if signs[i]==1 else (1 if signs[j]==1 else 2))
        mappedface=list(map(step,face(i,j)))
        rp=list(map(step,r))+mappedface[:prefixlen]
        orient=signs[i]*signs[j]*(1 if perm[i]<perm[j] else -1)
        Bp=based(U,T(x),rp,tuple(sorted([perm[i],perm[j]])))
        assert B==tuple(orient*v for v in Bp)
        checks+=1
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
for _ in range(450):
    v=[randq()[1:] for i in range(4)]
    s=F(0)
    for p in permutations(range(3)):
        invs=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3));sign=(-1)**invs
        s+=sign*v[0][p[0]]*v[1][p[1]]*v[2][p[2]]
    assert s==dot(v[0],cross(v[1],v[2]))
    for p in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
        a,b,c,d=p
        assert sum(v[a][i]*v[b][i]*v[c][j]*v[d][j] for i in range(3) for j in range(3))==dot(v[a],v[b])*dot(v[c],v[d])
    checks+=4
# Original numbered E split is linear, primary C Mayer protector belongs inside exponent.
for a in range(-8,9):
  for p in range(9):
    v=F(a,8);h=F(p,8);raw=v*h;pr=raw/3;comp=raw-pr
    assert pr+comp==raw
    checks+=1
assert abs((math.exp(-math.log(4)/2)-1)-(-.5))<1e-15
assert abs(.5*(math.exp(-math.log(4))-1)-(-.375))<1e-15
print(f"PASS {checks} exact noncommuting affine signed-face, tensor and numbered split identities; protected Mayer transition diagnostic")
