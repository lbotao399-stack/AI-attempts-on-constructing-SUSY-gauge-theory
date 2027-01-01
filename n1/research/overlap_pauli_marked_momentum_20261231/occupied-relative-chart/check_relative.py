"""Exact finite rational SU2 quaternion checks of the periodic path sort.
No numerical estimate of the interacting Haar integral.
SU2 chord squared = 2*(1-real part of unit quaternion).
"""
from itertools import product
from fractions import Fraction as Q
from random import Random

rng=Random(2081639)
one=(Q(1),Q(0),Q(0),Q(0))
minus=(-Q(1),Q(0),Q(0),Q(0))

def mul(a,b):
 w,x,y,z=a; r,u,v,s=b
 return (w*r-x*u-y*v-z*s,w*u+x*r+y*s-z*v,w*v-x*s+y*r+z*u,w*s+x*v-y*u+z*r)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def prod(xs):
 u=one
 for v in xs:u=mul(u,v)
 return u
def chord2(u):return 2*(1-u[0])
def rational_unit():
 t=[Q(rng.randrange(-2,3),7) for _ in range(3)]
 s=sum(x*x for x in t)
 return ((1-s)/(1+s),*(2*x/(1+s) for x in t))

counts={'cells':0,'fine_edges':0,'internal':0,'crossing':0,'plaquettes':0}
for N in (1,2,3):
 n=2*N
 coarse=list(product(range(N),repeat=4))
 fine=list(product(range(n),repeat=4))
 edges=[(x,i) for x in fine for i in range(4)]
 def root(x):return tuple((2*a+1)%n for a in x)
 def step(x,i,k=1):return tuple((a+(k if j==i else 0))%n for j,a in enumerate(x))
 def cell(x):
  t=tuple((a-1)%n for a in x)
  return tuple(a//2 for a in t),tuple(a%2 for a in t)
 for X in coarse:
  for b in product((0,1),repeat=4):
   y=tuple((2*x+1+d)%n for x,d in zip(X,b))
   assert cell(y)==(X,b)
   counts['cells']+=1
 def tree(e):
  y,i=e;d=cell(y)[1]
  return d[i]==0 and all(d[j]==0 for j in range(i+1,4))
 first={(X,i):(root(X),i) for X in coarse for i in range(4)}
 second={(X,i):(step(root(X),i),i) for X in coarse for i in range(4)}
 S=set(second.values())
 T={e for e in edges if tree(e)}
 # actual tree-fixed independent compact coordinates (with generally nonflat V).
 V={e:rational_unit() for e in first}
 U={e:(one if e in T else rational_unit()) for e in edges if e not in S}
 U.update({q:V[e] for e,q in second.items()})
 assert all(prod([U[first[e]],U[second[e]]])==V[e] for e in first)
 def plaq(W,y,i,j):
  return prod([W[y,i],W[step(y,i),j],inv(W[step(y,j),i]),inv(W[y,j])])
 eps2=max(chord2(plaq(U,y,i,j)) for y in fine for i in range(4) for j in range(i+1,4))
 for e in edges:
  y,i=e;X,b=cell(y)
  r=sum(b[j] for j in range(4) if j!=i)
  rep=one if b[i]==0 else V[X,i]
  B=chord2(prod([inv(rep),U[e]]))
  if b[i]==0:
   assert B <= r*r*eps2
   counts['internal']+=1
  else:
   assert B <= (7*r)**2*eps2
   counts['crossing']+=1
  counts['fine_edges']+=1
 counts['plaquettes']+=len(fine)*6
 # Arbitrarily far constant commuting coarse V, exactly flat actual replica.
 W={e:(minus if cell(e[0])[1][e[1]] else one) for e in edges}
 assert all(chord2(plaq(W,y,i,j))==0 for y in fine for i in range(4) for j in range(i+1,4))
 assert any(chord2(W[e])==4 for e in edges)
 assert all(prod([W[first[e]],W[second[e]]])==minus for e in first)
 assert all(chord2(prod([inv(minus if cell(e[0])[1][e[1]] else one),W[e]]))==0 for e in edges)
 print(f'N={N}: exact path caps, periodic cells, and far-flat coarse-link shortcut rejected')
print(counts)
