from fractions import Fraction as F
from itertools import product,combinations
from random import Random
rng=Random(20270102);n=7
Z=(F(0),)*3;I=(F(1),*Z)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def mul(a,b):
 x=a[1:];y=b[1:]
 return (a[0]*b[0]-sum(u*v for u,v in zip(x,y)),*(a[0]*y[i]+b[0]*x[i]-x[(i+1)%3]*y[(i+2)%3]+x[(i+2)%3]*y[(i+1)%3] for i in range(3)))
def inv(a):return (a[0],*(-x for x in a[1:]))
def ad(a,b):return mul(mul(a,b),inv(a))
def pos(x,i,s=1):return tuple((a+s*(j==i))%n for j,a in enumerate(x))
def canon(z):return [(i,1 if a>0 else -1) for i,a in enumerate(z) for _ in range(abs(a))]
def end(x,p):
 for i,s in p:x=pos(x,i,s)
 return x
def lift(p):return tuple(sum(s for i,s in p if i==j) for j in range(4))
def vec(q):return q[1:]
def step(U,x,i,s):return U[x,i] if s==1 else inv(U[pos(x,i,-1),i])
def route(U,x,p):
 u=I
 for i,s in p:
  u=mul(u,step(U,x,i,s));x=pos(x,i,s)
 return u
def face(U,x,i,j):return route(U,x,[(i,1),(j,1),(i,-1),(j,-1)])
def based(U,x,p,i,j):return ad(route(U,x,p),face(U,end(x,p),i,j))
U={}
for x in product(range(n),repeat=4):
 for i in range(4):
  a=[F(0)]*3;a[rng.randrange(3)]=rng.choice([-1,1])*F(4,5);U[x,i]=(F(3,5),*a)
def high(X):
 a,b,c=[sub(x,I) for x in X]
 return [mul(a,b),mul(a,c),mul(b,c),mul(mul(a,b),c)]
def summ(xs):
 v=(F(0),)*4
 for x in xs:v=add(v,x)
 return v
cnt=0
for _ in range(32):
 x=tuple(rng.randrange(n) for i in range(4))
 for i,j,l in combinations(range(4),3):
  L=[face(U,x,i,j),based(U,x,[(j,1)],i,l),face(U,x,j,l)]
  R=[based(U,x,[(i,1)],j,l),face(U,x,i,l),based(U,x,[(l,1)],i,j)]
  assert mul(mul(*L[:2]),L[2])==mul(mul(*R[:2]),R[2])
  assert sub(summ(R),summ(L))==sub(summ(high(L)),summ(high(R)))
  # exact left/right sign and common transport of all eight words
  pre=canon(tuple(rng.randrange(-2,3) for _ in range(4)));T=route(U,x,pre)
  assert ad(T,sub(summ(R),summ(L)))==sub(summ(ad(T,x) for x in high(L)),summ(ad(T,x) for x in high(R)))
  cnt+=3
# Genuine independent/last dependent null origin shift onto common
# root, both physical routes equal exact integer endpoint.
for k in (2,3):
 for _ in range(100):
  z=[tuple(rng.randrange(-3,4) for _ in range(4)) for _ in range(k)]+[(0,)*4]
  axis=rng.randrange(4);slot=rng.randrange(k+1);shifted=rng.choice([True,False])
  e=tuple(int(i==axis) for i in range(4))
  originShift=neg(e) if shifted and slot==k else (0,)*4
  old=[]
  for j in range(k+1):
   if j==k:old.append((0,)*4)
   elif shifted and slot==k:old.append(sub(z[j],e))
   elif shifted and j==slot:old.append(add(z[j],e))
   else:old.append(z[j])
  for j in range(k+1):
   a=canon(neg(originShift))+canon(old[j])
   b=canon(z[j])+([(axis,1)] if shifted and j==slot else [])
   assert lift(a)==lift(b);cnt+=1
   x=tuple(rng.randrange(n) for _ in range(4));i,l=sorted(rng.sample(range(4),2))
   ka=based(U,x,a,i,l);kb=based(U,x,b,i,l)
   Q=mul(route(U,x,a),inv(route(U,x,b)))
   assert ka==ad(Q,kb);cnt+=1
print('PASS',cnt,'exact quaternion cube, full shifted integer root and route identities')
