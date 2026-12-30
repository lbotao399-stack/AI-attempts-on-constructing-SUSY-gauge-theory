"""Exact group/coordinate regression for native and doubled corner adapter.
S3 is a nonabelian finite group, used to test order and index combinatorics;
Haar proof for compact SU(2) is mathematical, not inferred from test.
"""
from itertools import product,permutations
from fractions import Fraction as F
from random import Random
perms=list(permutations(range(3)));E=(0,1,2)
def mul(a,b):return tuple(a[b[i]] for i in range(3))
def inv(a):return tuple(a.index(i) for i in range(3))
def conj(a,b,c):return mul(mul(a,b),inv(c))
def step(x,i,d,n):return tuple((v+d)%n if j==i else v for j,v in enumerate(x))
def walk(U,x,path,n):
 z=E
 for i,d in path:
  y=step(x,i,d,n)
  z=mul(z,U(x,i) if d==1 else inv(U(y,i)));x=y
 return z
def cell(x,d,n):return tuple((3*a+b)%n for a,b in zip(x,d))
def root(y,n):return tuple((3*a-2)%n for a in y)
def odd(x,n):return tuple((2*a+1)%n for a in x)
def path(d,scale=1):return [(i,1) for i,a in enumerate(d) for _ in range(scale*a)]
def U(x,i):return perms[sum((j+3)*v*v+(j+1)*i*v for j,v in enumerate(x))%6]
def G(x):return perms[(sum((j+1)*(v+2)**2 for j,v in enumerate(x))+1)%6]
def Ug(x,i):return conj(G(x),U(x,i),G(step(x,i,1,12)))
fn=6; fg=12; cg=4; n=2
def block(U,y,i):return walk(U,root(y,fg),[(i,1)]*3,fg)
def fLinks(U,x,i,sz):return walk(U,odd(x,2*sz),[(i,1)]*2,2*sz)
# exact split-coordinates for all fine gauge links
site=set();solved=set();first_second=set()
for x in product(range(cg),repeat=4):
 for d in product(range(3),repeat=4):
  y=tuple((3*a+b-2)%fg for a,b in zip(x,d))
  assert y not in site;site.add(y)
 for i in range(4):
  e=[(step(root(x,fg),i,j,fg),i) for j in range(3)]
  assert e[2] not in solved
  solved.add(e[2]);first_second.update(e[:2])
assert len(site)==fg**4 and not solved&first_second
# coarse links and the fine odd-site embedding commute with doubled fermionLinks
count=0
for X in product(range(n),repeat=4):
 assert root(odd(X,cg),fg)==odd(tuple(3*a for a in X),fg)
 for i in range(4):
  lhs=fLinks(lambda y,j:block(U,y,j),X,i,n)
  rhs=E; r=tuple(3*a for a in X)
  for j in range(3):rhs=mul(rhs,fLinks(U,step(r,i,j,fn),i,fn))
  assert lhs==rhs
  count+=1
 for d in product(range(3),repeat=4):
  r=tuple(3*a for a in X);s=cell(X,d,fn)
  # native fermion path equals doubled microscopic gauge path
  p1=walk(lambda x,i:fLinks(U,x,i,fn),r,path(d),fn)
  p2=walk(U,odd(r,fg),path(d,2),fg)
  assert p1==p2
  p2g=walk(Ug,odd(r,fg),path(d,2),fg)
  assert p2g==conj(G(odd(r,fg)),p2,G(odd(s,fg)))
  count+=2
# spin seam movement: sign on old seam c and desired canonical cut m-1.
# choose rephase s(x)=(-1) for x>c; old hop * s(x)*s(x+1) = new.
for m in [2,3,6,12]:
 for c in range(m):
  signs=[(-1 if x>c else 1)for x in range(m)]
  for x in range(m):
   assert signs[x]*(-1 if x==c else 1)*signs[(x+1)%m]==(-1 if x==m-1 else 1)
   count+=1
# Haar coordinate map bijection verifies exact noncommutative orientation
# on all 6^3 group triples.
for a,b,c in product(perms,repeat=3):
 v=mul(mul(a,b),c)
 assert mul(inv(mul(a,b)),v)==c
 count+=1
print(f'PASS {count} exact nonabelian link/path/seam/triple assertions; {len(solved)} distinct solved gauge links')
