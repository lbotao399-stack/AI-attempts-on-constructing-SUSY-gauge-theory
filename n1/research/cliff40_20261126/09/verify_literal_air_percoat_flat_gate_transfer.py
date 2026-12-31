"""Exact grouped noncommuting algebra controls, not a numerical physical q gate."""
from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(143)
N=9
def mat(z):return tuple(tuple(map(F,r)) for r in z)
I=mat([[1,0],[0,1]]);Z=mat([[0,0],[0,0]])
def add(a,b):return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def scale(a,c):return tuple(tuple(c*x for x in r) for r in a)
def mul(a,b):return tuple(tuple(sum(x*y for x,y in zip(r,s)) for s in zip(*b)) for r in a)
def pa(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def ps(a,c):return tuple(scale(x,c) for x in a)
def pm(a,b):
 out=[]
 for i in range(N):
  z=Z
  for j in range(i+1):
   if a[j]!=Z and b[i-j]!=Z:z=add(z,mul(a[j],b[i-j]))
  out.append(z)
 return tuple(out)
PI=(I,)+(Z,)*(N-1);PZ=(Z,)*N
def pw(a,n):
 if n>=N and a[0]==Z:return PZ
 o=PI
 for _ in range(n):o=pm(o,a)
 return o
def trace(a):return tuple(x[0][0]+x[1][1] for x in a)
ni=nl=nt=0
for _ in range(12):
 S=mat([[rng.randrange(-2,3),rng.randrange(-2,3)],[rng.randrange(-2,3),rng.randrange(-2,3)]])
 L=mat([[rng.randrange(-2,3),rng.randrange(-2,3)],[rng.randrange(-2,3),rng.randrange(-2,3)]])
 K=(Z,add(S,L))+(Z,)*(N-2);Sk=(Z,S)+(Z,)*(N-2);Lk=(Z,L)+(Z,)*(N-2)
 inv=PZ;log=PZ
 for n in range(N):
  inv=pa(inv,ps(pw(K,n),(-1)**n))
  if n:log=pa(log,ps(pw(K,n),F((-1)**(n+1),n)))
 for k in (2,3,4):
  long=PZ
  for choices in product((0,1),repeat=k):
   if not any(choices):continue
   o=PI
   for q in choices:o=pm(o,Lk if q else Sk)
   long=pa(long,o)
  assert pa(pw(Sk,k),long)==pw(K,k);nl+=1
  res=PZ;geom=PZ
  for r in range(k):res=pa(res,ps(pw(K,r),(-1)**r))
  for m in range(N):geom=pa(geom,ps(pw(K,k*m),(-1)**(k*m)))
  assert pm(res,geom)==inv
  assert pm(pa(PI,K),inv)==PI;ni+=1
  gl=PZ
  for n in range(1,N):
   m,r=divmod(n,k)
   assert m+1<=2*n
   gl=pa(gl,ps(pm(pw(pw(K,k),m),pw(K,r)),F((-1)**(n+1),n)))
  assert trace(gl)==trace(log);nt+=1
print(f"PASS exact noncommuting long group {nl}, grouped inverse {ni}, trace log {nt}")
