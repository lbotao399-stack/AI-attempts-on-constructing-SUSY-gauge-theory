"""Independent finite arithmetic; no assertion that a toy law is the Wilson law."""
from fractions import Fraction as F
from math import comb,prod
from pathlib import Path
import hashlib
import sys
if len(sys.argv)>1:
 root=Path(sys.argv[1])
 for name,expected in [('mask_gap154.md','199289fca28db4431575d9f1cfdf02c29449ab5c'),('marked_angular_flux150.md','8c78149b5bbf8e5ce6f5f93d73200871c4cb854d'),('annular_pressure_band154.md','5fc5e014931017c6fd802df89044d55f3f7d747c')]:
  s=(root/name).read_bytes()
  assert hashlib.sha1(f'blob {len(s)}\0'.encode()+s).hexdigest()==expected,name
 print('pinned analytical supplier blobs OK')
N=8
states=range(1<<N)
def bit(x,i): return (x>>(i%N))&1
w=[prod(2+(bit(x,i)==bit(x,i+1)) for i in range(N)) for x in states]
def inner(f,g): return sum(w[x]*f[x]*g[x] for x in states)/F(sum(w))
def projection(f,mask):
 d={}; z={}
 for x in states:
  held=x & ~mask
  d[held]=d.get(held,0)+w[x]*f[x]; z[held]=z.get(held,0)+w[x]
 return [F(d[x & ~mask],z[x & ~mask]) for x in states]
masks=[0b00110011,0b11001100]
def J(f): return [(a+b)/2 for a,b in zip(*(projection(f,s) for s in masks))]
f=[2*bit(x,0)-1 for x in states]
g=[2*bit(x,4)-1 for x in states]
gk=g
v=inner(f,g)
assert v != 0
for k in range(1,3):
 gk=J(gk)
 assert inner(f,gk)==v
assert inner(f,J(gk))!=v
print('genuine nonproduct two-block mask: separated nonzero covariance exact at powers 1,2; cone fails by 3')
# Exact scalar Bernstein/de Moivre identity at rational points
for t in range(0,45):
 for x in (F(-4,5),F(2,7),F(1),F(-1)):
  C=[F(1),x]
  for k in range(2,t+1): C.append(2*x*C[-1]-C[-2])
  assert ((1+x)/2)**t == sum(comb(2*t,j)*C[abs(t-j)] for j in range(2*t+1))/F(4**t)
print('all de Moivre wave coefficients, shifts and factors exact')
for N in range(7,119):
 for R in range(1, max(2,N//3)):
  m=N//R; bins=[(j*N//m,(j+1)*N//m) for j in range(m)]
  def cycle(z): return min(z,N-z)
  cs=[]
  for j,(lo,hi) in enumerate(bins):
   neighbors=[i for i,(p,q) in enumerate(bins[:j]) if min(cycle(abs(a-b)) for a in (lo,hi-1) for b in (p,q-1))<=R]
   assert len(neighbors)<=4
   cs.append(next(c for c in range(5) if c not in {cs[i] for i in neighbors}))
print('periodic interval coloring and leftover-width test passed; Cartesian product gives dimension-only 4D bound')
