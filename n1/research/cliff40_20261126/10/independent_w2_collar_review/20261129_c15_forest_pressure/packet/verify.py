import itertools as it
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb,factorial
def parts(s):
 if not s:
  yield ();return
 for p in parts(s[1:]):
  yield ((s[0],),)+p
  for j,g in enumerate(p):
   yield p[:j]+((s[0],)+g,)+p[j+1:]
def check(n):
 slots=[(v,(2*v+i)%7) for v in range(n) for i in range(2)]
 def c(i,j):
  return 0 if i==j else (1 if i<j else -1)*(1+(i+j)%3)
 @lru_cache(None)
 def pf(a):
  if not a:return 1
  return sum((-1)**(j+1)*c(slots[a[0]][1],slots[a[j]][1])*pf(a[1:j]+a[j+1:]) for j in range(1,len(a)))
 def pair(a,edges):
  if not a:
   seen={0}
   for _ in range(n):
    for i,j in edges:
     if i in seen or j in seen:seen.update((i,j))
   return int(len(seen)==n)
  return sum((-1)**(j+1)*c(slots[a[0]][1],slots[a[j]][1])*pair(a[1:j]+a[j+1:],edges+((slots[a[0]][0],slots[a[j]][0]),)) for j in range(1,len(a)))
 cumul=0
 for p in parts(tuple(range(n))):
  term=(-1)**(len(p)-1)*factorial(len(p)-1)
  for block in p:term*=pf(tuple(i for v in block for i in (2*v,2*v+1)))
  cumul+=term
 assert cumul==pair(tuple(range(2*n)),())
 return cumul
for n in range(1,7):print("connected",n,check(n))
for n in range(2,8):
 z=0
 for pr in it.product(range(n),repeat=n-2):
  d=Counter(pr);v=1
  for i in range(n):v*=factorial(d[i]+1)
  z+=v
 assert z==factorial(n-2)*comb(3*n-3,n-2)
 print("weighted-Pruefer",n,z)

def markcheck(n):
 slots=[(v,(2*v+i)%7) for v in range(n) for i in range(2)]
 def c(i,j):
  if i==j:return (0,0)
  a,b=sorted((i,j));sgn=1 if i<j else -1
  return (sgn*(1+(a+b)%3),sgn*(1 if (a+2*b)%3==0 else 0))
 def prod(x,y):return x[0]*y[0],x[0]*y[1]+x[1]*y[0]
 def add(x,y,sgn=1):return x[0]+sgn*y[0],x[1]+sgn*y[1]
 @lru_cache(None)
 def pf(a):
  if not a:return (1,0)
  out=(0,0)
  for j in range(1,len(a)):
   out=add(out,prod(c(slots[a[0]][1],slots[a[j]][1]),pf(a[1:j]+a[j+1:])),(-1)**(j+1))
  return out
 def pair(a,edges):
  if not a:
   seen={0}
   for _ in range(n):
    for i,j in edges:
     if i in seen or j in seen:seen.update((i,j))
   return (int(len(seen)==n),0)
  out=(0,0)
  for j in range(1,len(a)):
   step=prod(c(slots[a[0]][1],slots[a[j]][1]),pair(a[1:j]+a[j+1:],edges+((slots[a[0]][0],slots[a[j]][0]),)))
   out=add(out,step,(-1)**(j+1))
  return out
 cumul=(0,0)
 for p in parts(tuple(range(n))):
  term=(1,0)
  for block in p:term=prod(term,pf(tuple(i for v in block for i in (2*v,2*v+1))))
  cumul=add(cumul,term,(-1)**(len(p)-1)*factorial(len(p)-1))
 assert cumul==pair(tuple(range(2*n)),())
 return cumul
for n in range(1,7): print("marked-connected",n,markcheck(n))

