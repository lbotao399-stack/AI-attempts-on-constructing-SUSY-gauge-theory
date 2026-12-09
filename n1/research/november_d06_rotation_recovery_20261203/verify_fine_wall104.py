"""Exact finite SO(3) exterior Casimirs, signed clipping, collar incidence
and Hopf positive cubature moment checks. Not an SYM ensemble simulation."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from collections import Counter

J=(((0,0,0),(0,0,-1),(0,1,0)),((0,0,1),(0,0,0),(-1,0,0)),((0,-1,0),(1,0,0),(0,0,0)))
def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def cas(k):
 basis=list(combinations(range(6),k)); idx={s:i for i,s in enumerate(basis)}; n=len(basis)
 C=[[0]*n for _ in range(n)]
 for Jt in J:
  M=[[0]*n for _ in range(n)]
  for j,S in enumerate(basis):
   for loc,i in enumerate(S):
    for u in range(3):
     y=Jt[u][i%3]
     if not y:continue
     T=list(S);T[loc]=i//3*3+u
     if len(set(T))<k:continue
     inv=sum(t>z for t,z in combinations(T,2))
     M[idx[tuple(sorted(T))]][j]+=(-1)**inv*y
  sq=mm(M,M)
  C=[[x-y for x,y in zip(a,b)] for a,b in zip(C,sq)]
 def shift(c,v):
  return [[x-v*(i==j) for j,x in enumerate(row)] for i,row in enumerate(c)]
 assert not any(any(row) for row in mm(C,mm(shift(C,2),shift(C,6))))
 # Eigenvalue multiplicities independently counted via weight differences.
 weights=Counter(sum((-1,0,1,-1,0,1)[j] for j in S) for S in basis)
 mult=[weights[j]-weights[j+1] for j in range(3)]
 assert min(mult)>=0 and n==sum((2*j+1)*x for j,x in enumerate(mult))
 assert sum(C[i][i] for i in range(n))==sum(j*(j+1)*(2*j+1)*x for j,x in enumerate(mult))
 return mult
assert [cas(j) for j in range(7)]==[[1,0,0],[0,2,0],[1,3,1],[4,2,2],[1,3,1],[0,2,0],[1,0,0]]
# Variable signed marginal with no pointwise positivity or comparison.
count=0
for r,d,u,j in product(range(5),range(-3,7),range(-4,5),range(-10,11)):
 L=F(2); u=F(u,2);j=F(j,2)
 v=min(L,max(-L,j/d)) if d>0 else F(0)
 assert r*abs(u-v)<=abs(j-r*u)+3*L*abs(d-r)
 count+=1
# Closed cubical time slab of width >=2: only the two terminal spatial slices
# have one incident exterior plaquette. Enumerate a small periodic 4-torus.
N=8; times={1,2,3,4}
def plus(x,dir):return tuple((u+int(i==dir))%N for i,u in enumerate(x))
S={(x,i) for x in product(range(N),repeat=4) for i in range(4)
   if x[0] in times and plus(x,i)[0] in times}
ct=Counter()
for x in product(range(N),repeat=4):
 for i,jj in combinations(range(4),2):
  ed={(x,i),(x,jj),(plus(x,i),jj),(plus(x,jj),i)}
  if not ed<=S:
   ct.update(ed&S)
assert all(ct[e]==int(e[1]!=0 and e[0][0] in {1,4}) for e in S)
# Continuous Haar = Hopf uniform phases, uniform s. Quotient by degree-n
# shifted Legendre polynomial tests the Gauss interpolatory moment algebra
# without ever rounding the implicitly algebraic roots.
def reduced_moments(n,maxpower):
 p=[F((-1)**(n-i)*comb(n,i)*comb(n+i,i)) for i in range(n+1)]
 for i in range(n):
  assert sum(c/F(i+j+1) for j,c in enumerate(p))==0
 x=[F(1)]; mom=[]
 for k in range(maxpower+1):
  mom.append(sum(c/F(i+1) for i,c in enumerate(x)))
  x=[F(0)]+x
  if len(x)==n+1:
   z=x[-1]/p[-1];x=[u-z*v for u,v in zip(x,p)][:-1]
 return mom
checks=0
for D in (4,8,13,17):
 q=D+1;n=(D//2+2)//2; moms=reduced_moments(n,D//2)
 for a,b,c,d in product(range(D+1),repeat=4):
  if a+b+c+d>D:continue
  exact=F(factorial(a)*factorial(c),factorial(a+c+1)) if a==b and c==d else 0
  phases=(a-b)%q==0 and (c-d)%q==0
  assert not phases or (a==b and c==d)
  val=sum((-1)**z*comb(c,z)*moms[a+z] for z in range(c+1)) if phases else 0
  assert val==exact
  checks+=1
print(f'PASS: 7 complete exterior-representation Casimir matrices; {count} signed clipping cases; {len(S)} microscopic slab-edge incidences; {checks} exact Hopf cubature monomials.')
