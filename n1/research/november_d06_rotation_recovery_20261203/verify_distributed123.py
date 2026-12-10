"""Exact prefix rotation and torus-incidence tests; no random Wilson measure."""
from fractions import Fraction as F
from itertools import product,combinations
from math import comb
def mu(p,q):
 a,b,c,d=p; h,i,j,k=q
 return a*h-b*i-c*j-d*k,a*i+b*h+c*k-d*j,a*j+c*h+d*i-b*k,a*k+d*h+b*j-c*i
def inv(p):return (p[0], *(-x for x in p[1:]))
I=(1,0,0,0)
U=[I]+[tuple(F(v,5) for v in row) for row in ((3,4,0,0),(3,0,4,0),(4,0,0,-3),(-3,0,4,0),(0,3,4,0))]
def pw(p,m):
 q=I
 for i in range(m):q=mu(q,p)
 return q
def prefixes(g):
 v=[I]
 for u in g:v.append(mu(v[-1],u))
 return v
def step(g,h):
 vs=prefixes(g)
 a=[mu(pw(h,i),v) for i,v in enumerate(vs)]
 new=[mu(inv(v),w) for v,w in zip(a,a[1:])]
 assert new==[mu(mu(inv(v),mu(h,v)),u) for v,u in zip(vs,g)]
 return new
total=0
for n in (4,6,8,11):
 for m in range(40):
  g=[U[(i*i+2*m*i+i+m)%len(U)] for i in range(n)]
  for h in U:
   b=step(g,h)
   assert step(b,inv(h))==g
   assert prefixes(b)[-1]==mu(pw(h,n),prefixes(g)[-1])
   total+=1

# all relative positions of a second spatial plaquette at the adjacent clock.
# Explicitly count ordinary 4d plaquettes incident to either set.
def mov(x,d,n=1): return tuple((v+n)%7 if k==d else v for k,v in enumerate(x))
def face(x,i,j):
 return frozenset([(x,i),(mov(x,i),j),(mov(x,j),i),(x,j)])
def incident(f):
 cand=set()
 for x,i in f:
  for j in range(4):
   if j!=i:cand.update((face(x,*sorted([i,j])),face(mov(x,j,-1),*sorted([i,j]))))
 return cand
f=face((0,0,0,0),0,1); fx=incident(f); npos=0; roots=set()
for pos in product(range(7),repeat=3):
 for a,b in combinations(range(3),2):
  g=face((*pos,1),a,b)
  h=fx|incident(g); k=[(len(z&f),len(z&g)) for z in h]
  assert sum(i*i for i,j in k)==sum(j*j for i,j in k)==36
  n=sum(i*j for i,j in k); roots.add(n); assert n<=4
  for x,y in [(1,4),(5,4),(7,2),(1,1)]:
   assert sum((i*x+j*y)**2 for i,j in k) <= 40*(x*x+y*y)
  npos+=1
assert roots=={0,1,4},roots
# Rigorous log of 5/(4-sqrt11) = log(4+sqrt11). Bound sqrt and sum atanh.
l=F(331662479,10**8); u=l+F(1,10**8); assert l*l<11<u*u
def lb(x):
 a=(x-1)/(x+1); return 2*sum(a**(2*i+1)/(2*i+1) for i in range(50))
def ub(x):
 a=(x-1)/(x+1); return lb(x)+2*a**101/(101*(1-a*a))
L=lb(4+l); H=ub(4+u)
assert F(19901,10000)<L<H<F(19902,10000)
r=F(47,2000); assert 8*r*L +2*r*r/F(126,100) > F(3,8)
assert 8*r*H+2*r*r/F(301,100)<F(3,8)
t=F(15,100)
assert F(1,2)+t*t/(24*(1-t*t))<F(501,1000)
print(f"PASS: {total} noncommuting rational prefix transformations/inverses/loop actions; {npos} two-clock physical incidences incl wrap (crosses 0,1,4); exact logarithmic hard threshold and tube margins.")
