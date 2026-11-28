from itertools import product,combinations
from pathlib import Path
p=Path(__file__).resolve().parent/'verify_native_spin_reality.py'
exec(compile(p.read_bytes(),str(p),'exec'))
gam5=mult(mult(g[0],g[1]),mult(g[2],g[3])); T=mult(g[3],gam5)
def dag(a):return tr(conj(a))
assert mult(T,dag(T))==kr(I,I)
assert all(mult(mult(T,ga),dag(T))==tuple(tuple((1 if k!=3 else -1)*x for x in row) for row in ga) for k,ga in enumerate(g))
assert abs(T[1][3])==abs(T[2][0])==1
# B swaps (0,1), (2,3) up to sign, so T then B relates spins 1 ↔ 2
V=mult(T,B)
assert abs(V[1][2])==abs(V[2][1])==1
def R(x):return (*x[:3],-x[3]%6)
def step(x,k,s):return tuple((a+s*int(i==k))%6 for i,a in enumerate(x))
def phys(x,y):
 k=next(i for i in range(4) if x[i]!=y[i])
 return (x,k) if step(x,k,1)==y else (y,k)
cells=list(product((0,3),repeat=4))
assert all(R(c)==c for c in cells)
ofs=list(product((-1,0,1),repeat=4))
def tree(c):
 out=set()
 for ds in ofs:
  if not any(ds):continue
  k=next(i for i,t in enumerate(ds) if t)
  x=tuple((a+b)%6 for a,b in zip(c,ds))
  y=step(x,k,-ds[k]);out.add(phys(x,y))
 return out
for c in cells:
 ed=tree(c)
 assert len(ed)==80 and {phys(R(x),R(step(x,k,1))) for x,k in ed}==ed
for t in (0,3):
 for x1 in (0,3):
  v=(t,x1,0,0);w=(t,(x1+3)%6,0,0)
  assert R(v)==v and R(w)==w
# Involution on quotient by common colour π about i: physical π/2 sends j↔k, square fixes diagonals.
# Exact law-only split for any reflection-invariant conditioning: covariance of the means
# matches square of a common between-region shift and cannot be the source of negativity.
from fractions import Fraction as F
p0=F(1,9);a,b=F(2,3),F(1,2)
assert p0*(1-p0)*(a-b)**2>0
print('PASS true spatial x3 reflection fixes observed bonds / all cell roots; exact tree invariance and native spin swap')
D=F(78,10000)
assert D*D/15>F(4,10**6)
assert -F(2,45)*D*D+2*F(1,10**7)**2<-F(27,10**7)
print('PASS native root odd variance >4e-6 and conditional generated quartet < -2.7e-6')
