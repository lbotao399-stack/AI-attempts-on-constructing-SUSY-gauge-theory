"""Exact finite algebra guards, not equilibrium or continuum Wilson validation."""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as F
from math import ceil
# Correlated nearest-neighbor Gibbs ring, with a genuine hard wall excluding
# adjacent 1s, and nontrivial two-site pressures. Compare block means from
# full exterior vs just boundary, and do not infer independence of exteriors.
n=11
rows=[]
for u in product((0,1), repeat=n):
 if any(u[j]*u[j-1] for j in range(n)):continue
 w=2**sum(u)*3**sum(u[j]==u[(j+1)%n] for j in range(n));rows.append((u,w))
def y(u,i):return 2*u[i]-u[(i-1)%n]*u[(i+1)%n]
inside=lambda i:{(i+j)%n for j in (-1,0,1)}
shell=lambda i:sorted((i+j)%n for j in (-2,2))
def grouped(i,sel):
 t=defaultdict(lambda:[0,0])
 for u,w in rows:
  k=tuple(u[j] for j in sel);t[k][0]+=w*y(u,i);t[k][1]+=w
 return {k:F(num,den) for k,(num,den) in t.items()}
innov={}
for i in range(n):
 outside=sorted(set(range(n))-inside(i));a=grouped(i,outside);b=grouped(i,shell(i))
 for u,w in rows:
  p=b[tuple(u[j] for j in shell(i))]
  assert p==a[tuple(u[j] for j in outside)]
  innov[u,i]=y(u,i)-p
far=0
for i,j in product(range(n),repeat=2):
 if inside(i).isdisjoint(inside(j)|set(shell(j))):
  assert sum(w*innov[u,i]*innov[u,j] for u,w in rows)==0;far+=1
# Explicit six coordinate planes avoiding the thickened 4D block and retaining
# all six cohomology coordinates. Over F2 add an exact plaquette coboundary to
# a harmonic class represented once per coordinate 2-torus (not constant for even mesh).
mesh=6; coords=tuple(product(range(mesh),repeat=4))
pairs=list(combinations(range(4),2))
def nxt(x,j):
 z=list(x);z[j]=(z[j]+1)%mesh;return tuple(z)
def edge(x,j): # deterministic raw center-link cochain
 return ((sum((a+1)*(v+3)**(1+a%2) for a,v in enumerate(x))+17*x[(j+1)%4]**2+7*j*x[(j+3)%4])%13)%2
def dz(x,i,j):return edge(x,i)^edge(x,j)^edge(nxt(x,i),j)^edge(nxt(x,j),i)
pcount=0
for ell,(i,j) in enumerate(pairs):
 perp=sorted(set(range(4))-{i,j})
 for bits in range(64):
  bit=(bits>>ell)&1
  for shifts in ((0,0),(4,4),(1,5)):
   p=0
   for x in coords:
    if (x[perp[0]],x[perp[1]])!=shifts:continue
    p^=dz(x,i,j)^(bit & (x[i]==0) & (x[j]==0))
   assert p==bit;pcount+=1
# Marginal harmonic-tail weights and max error exponent on both clocks.
checks=0
for N in (16,32,48,64,128):
 for m in (1,2,4,7):
  W=F(m,N)
  v=sum(min(F(k,N),W*W*N/k) for k in range(1,1+N//2))*2/N
  harmonic=sum(F(1,k) for k in range(1,N+1))
  assert v<=2*W*W*harmonic;checks+=1
for x in (F(1,2),F(1)):
 assert F(1,16)+F(4,5)+F(1,128)-2*x<0
print(f'OK: {len(rows)} positive hard-constrained ring states, {n*len(rows)} exact collar means, {far} far innovation covariances, {pcount} translated six-flux witnesses, {checks} Matsubara bounds and 2 price calendars.')
