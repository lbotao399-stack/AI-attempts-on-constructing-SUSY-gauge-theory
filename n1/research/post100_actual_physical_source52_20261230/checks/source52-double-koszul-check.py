"""Exact rational double-Koszul homotopy at homogeneous positive polynomial degree."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
from collections import defaultdict
rng=Random(371)
N=4
def clean(a):return {k:v for k,v in a.items() if v}
def add(a,b,c=1):
 out=defaultdict(F,a)
 for k,v in b.items():out[k]+=c*v
 return clean(out)
def scale(a,c):return clean({k:v*c for k,v in a.items()})
def contraction(a,side):
 out=defaultdict(F)
 for (m,n,e),v in a.items():
  masks=[m,n];mask=masks[side]
  for i in range(N):
   if mask>>i&1:
    w=masks[:];w[side]^=1<<i; p=list(e);p[i]+=1
    out[(w[0],w[1],tuple(p))]+=v*((-1)**((mask&((1<<i)-1)).bit_count()))
 return clean(out)
def delta(a,side):
 out=defaultdict(F)
 for (m,n,e),v in a.items():
  masks=[m,n];mask=masks[side]
  for i in range(N):
   if e[i] and not mask>>i&1:
    w=masks[:];w[side]|=1<<i;p=list(e);p[i]-=1
    out[(w[0],w[1],tuple(p))]+=v*e[i]*((-1)**((mask&((1<<i)-1)).bit_count()))
 return clean(out)
def hom(a,side,degree,form):
 assert degree+form>0
 return scale(delta(a,side),F(1,degree+form))
def masks(n):return [sum(1<<i for i in c) for c in combinations(range(N),n)]
def randompoly(k,a,b):
 out=defaultdict(F)
 for _ in range(30):
  e=[0]*N
  for j in range(k):e[rng.randrange(N)]+=1
  out[(rng.choice(masks(a)),rng.choice(masks(b)),tuple(e))]+=F(rng.randrange(-9,10),rng.randrange(1,7))
 return clean(out)
def test(A,k):
 i1=lambda x:contraction(x,0);i2=lambda x:contraction(x,1)
 assert i1(i2(A))=={}
 B=i2(A);C=hom(B,0,k+1,2);assert i1(C)==B
 assert i1(i2(C))=={}
 D=hom(i2(C),0,k+1,3);assert i1(D)==i2(C)
 E=hom(D,1,k,0);assert i2(E)==D
 C1=add(C,i1(E),-1);assert i2(C1)=={} and i1(C1)==B
 X=hom(C1,1,k,1);assert i2(X)==C1
 remainder=add(A,i1(X),-1);assert i2(remainder)=={}
 Y=hom(remainder,1,k,2)
 assert add(i1(X),i2(Y))==A
for k in range(1,6):
 for _ in range(24):
  a=randompoly(k-1,3,2);b=randompoly(k-1,2,3)
  test(add(contraction(a,0),contraction(b,1)),k)
# Constant oriented wedge coefficient is contraction-closed but no nonzero
# representation using regular nonnegative polynomial-degree F and G at q=0.
eps={}
for L in masks(2):
 R=15^L
 a=[i for i in range(4) if L>>i&1];b=[i for i in range(4) if R>>i&1]
 inv=sum(i>j for i in a for j in b)
 eps[(L,R,(0,0,0,0))]=F((-1)**inv)
assert contraction(contraction(eps,1),0)=={}
assert eps
print("PASS 120 exact rational positive-degree double-Koszul decompositions; constant-wedge obstruction retained")
