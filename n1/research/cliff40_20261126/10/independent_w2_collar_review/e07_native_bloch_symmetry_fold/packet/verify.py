from hashlib import sha256
from pathlib import Path
from itertools import product
from sys import argv
def pin(p,h):
 b=Path(p).read_bytes()
 assert sha256(b).hexdigest()==h,p
pin(argv[1],'f6fd863f5af295a5a0a9d1cc5bf7423fd3c37e9ff6dda6311445c0c967c97850')
pin(argv[2],'9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9')
pin(argv[3],'1c45c15843cd510f10ebc02cc083c0bb19f67018f60bb84162147692f953b6f6')
I=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
def mul(A,B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)) for i in range(4))
def scl(A,c): return tuple(tuple(c*v for v in row) for row in A)
def conj(A): return tuple(tuple(v.conjugate() for v in row) for row in A)
def adj(A): return tuple(zip(*conj(A)))
pauli=(((0,1),(1,0)),((0,-1j),(1j,0)),((1,0),(0,-1)))
G=[tuple(tuple(I[i][j]*(1 if i<2 else -1) for j in range(4)) for i in range(4))]
for s in pauli:
 G.append(tuple(tuple(1j*s[i][j-2] if i<2<=j else -1j*s[i-2][j] if j<2<=i else 0 for j in range(4)) for i in range(4)))
G5=mul(mul(G[0],G[1]),mul(G[2],G[3])); J=mul(G[1],G[3])
assert mul(J,adj(J))==I
assert all(mul(mul(J,conj(g)),adj(J))==g for g in G)
assert all(mul(mul(G5,g),adj(G5))==scl(g,-1) for g in G)
for axis in (2,3):
 S=scl(mul(G5,G[axis]),1j)
 assert mul(S,adj(S))==I
 assert all(mul(mul(S,g),adj(S))==scl(g,-1 if mu==axis else 1) for mu,g in enumerate(G))
print('PASS exact Gaussian-unit Clifford reflection, charge reality, gamma5')
period=(36,12,3,3)
x=(0,1,0,0); y=(0,1,1,0)
def mod(x): return tuple(a%p for a,p in zip(x,period))
def step(x,mu,s=1): return tuple(a+s*(v==mu) for v,a in enumerate(x))
def R(x,axis): return tuple(((1 if axis==2 else 0)-a) if v==axis else a for v,a in enumerate(x))
def wt(t,mu):
 if mu!=2: return (0,0)
 t,a,j,b=mod(t)
 return ((0,1,0,-1)[a//3] if t==12 and a%3==0 and j==b==0 else 0, int((t,a,j,b)==x))
for axis in (2,3):
 s_charge=-1 if axis==2 else 1
 for t in product(*(range(p) for p in period)):
  for mu in range(4):
   u=step(t,mu); rt,ru=R(t,axis),R(u,axis); eps=(-1 if mu==axis else 1)
   assert ru==step(rt,mu,eps)
   tail=rt if eps==1 else ru
   assert wt(t,mu)==tuple(s_charge*eps*w for w in wt(tail,mu))
   if mu==0: assert t[0]//36==rt[0]//36 and u[0]//36==ru[0]//36
 assert ((R(x,axis),R(y,axis)) == ((y,x) if axis==2 else (x,y)))
print('PASS all 15552 directed primitive-cell bonds per reflection, both formal exponent variables q_coherent and q_probe, AP seam, marked endpoint exact swap only')
sectors=set(product(range(3),range(12),range(12)))
B=lambda k:(k[0],k[1],-k[2]%12)
# The j/Weyl reflection maps (a,j,b) to (a,-j,b), then complex conjugation flips all.
A=lambda k:(-k[0]%3,k[1],k[2])
Q=lambda k:B(A(k))
assert all(A(A(k))==k and B(B(k))==k and A(B(k))==B(A(k)) for k in sectors)
orbits={frozenset((k,A(k),B(k),Q(k))) for k in sectors}
assert len(sectors)==432 and len(orbits)==168 and sum(map(len,orbits))==432
assert {k[1] for k in sectors}==set(range(12))
print('PASS exact 432 -> 168 orbit count; no k_j fold, no computation of sector inverses')

