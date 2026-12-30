"""Finite exact regressions, not a proof of Schwartz density or physical bounds."""
from fractions import Fraction as Q
from itertools import product
from math import prod, factorial
from functools import lru_cache

# Each cut factor restricts its own coordinate to the positive half.
x=(-1,1,2); chi=(0,1,1); fs=(2,3,5); gs=(7,-11,13)
P={(i,j):fs[i]*gs[j] for i,j in product(range(3),repeat=2)}
U={(i,j):chi[i]*chi[j]*P[i,j] for i,j in P}
assert all(v==0 for (i,j),v in U.items() if x[i]<=0 or x[j]<=0)
assert any(chi[i]*P[i,j]!=0 for i,j in P if x[j]<=0) # omitted second multiplier
assert any(P[i,j]!=U[i,j] for i,j in P) # don't mistake arbitrary product for already half-supported

# Exact Gaussian integer pair arithmetic to test complex Gram convention.
def add(z,w):return (z[0]+w[0],z[1]+w[1])
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def star(z):return (z[0],-z[1])
def sm(zs):return tuple(map(sum,zip(*zs))) if zs else (0,0)
def dot(v,w):return sm([mul(star(a),b) for a,b in zip(v,w)])
vs=[((2,1),(0,-1)),((1,-2),(3,0)),((2,1),(0,-1))]
cs=[(0,1),(1,-1),(3,2)]
V=tuple(sm([mul(c,v[j]) for c,v in zip(cs,vs)]) for j in range(2))
gram=sm([mul(mul(star(cs[i]),cs[j]),dot(vs[i],vs[j])) for i,j in product(range(3),repeat=2)])
assert gram==dot(V,V) and gram[0]>=0 and gram[1]==0
assert mul(mul((0,1),(0,1)),(1,0))==(-1,0) # mutation no conjugation

# Uniform rank bound for correction using weights of all retained positions.
# letter=(oddness, profile integer); D,Z are explicitly multilinear in profiles.
def split(w):
 for mask in range(1<<len(w)):
  r=[i for i in range(len(w)) if mask>>i&1]; k=[i for i in range(len(w)) if not mask>>i&1]
  s=(-1)**sum(w[i][0] and w[j][0] for i in k for j in r if i<j)
  yield s,tuple(w[i] for i in r),tuple(w[i] for i in k)
def wt(w):return prod(abs(a) for _,a in w)
def D(w):return Q(prod(a for _,a in w),2) if w and sum(o for o,_ in w)%2==0 else Q(0)
def Z(w):return Q(prod(a for _,a in w))
def unit(w):return Q(not w)
def conv(F,G):
 @lru_cache(None)
 def H(w):return sum((s*F(r)*G(k) for s,r,k in split(w)),Q(0))
 return H
pw=[unit]
for n in range(1,5):pw.append(conv(D,pw[-1]))
def exp(w):return sum((pw[n](w)/factorial(n) for n in range(len(w)+1)),Q(0))
corrected=conv(exp,Z); count=0
for k in range(5):
 A=Q(1,2); B=Q(1); C=2**k*B*sum((2**k*A)**n for n in range(k+1))
 for w in product(((0,2),(1,-3),(1,0)),repeat=k):
  assert len(list(split(w)))==2**k
  for s,r,t in split(w):assert wt(r)*wt(t)==wt(w) and abs(s)==1
  assert abs(corrected(w))<=C*wt(w)
  for j in range(k):
   o,a=w[j]; u=w[:j]+((o,a+1),)+w[j+1:]; v=w[:j]+((o,1),)+w[j+1:]
   assert corrected(u)==corrected(w)+corrected(v)
  count+=1
assert len(set((r,t) for _,r,t in split(((0,2),(0,2)))))==3<4 # dedup masks mutation
print(f'PASS: exact coordinate crop, complex Gram sum, {count} graded word bound/linearity regressions.')
print('KILLED: omit coordinate cutoff; forget conjugation; deduplicate repeated-word masks.')
