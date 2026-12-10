"""Exact source pins and finite algebra for full-shear/diagonal one-bin supplier."""
from pathlib import Path
from hashlib import sha1
from itertools import product
from fractions import Fraction as F
from math import prod
root=Path(__file__).resolve().parent.parent
# Pin immutable dependencies by content, without touching the repository.
wanted=set("""4bdf72ddcc85b10cab6873270fa63bec573754a5 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b 2a6604dd1f7e613df28337978b9809bd6a825990 9e596893d82c9b2b042393efe0a6ad689a0c2fde 4c8932b96336c9d1f531f348f1aeccd92c6fe2ea 03fffa4e248ef686ed7bfda7fad5dc8ecbed7e15 e91501096e72978cbbaed5c09857360d7c7a5d45 615a90896c0123fc50f5932cb826fd5c0d5b7884 9357f38d305bec38909b78f27d4c7e70f80bbdce a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a 4f90a30ac9fc5f071d2188bc190eb44a8f000add cddc1c857105733fa7ca7a11df1c02a649d510e0 9aff0a1897561658168b71f0e4b404e18952a2f1 5aecd90bba78fc46a394995bf052a9cb91b5e17f 3574ea0e2fa377bf45cc2790413b03ce811d15f9 c9f51b134f513bcbf6eafbd3c82701797988a772 aad9083e3743290b66cdbf5f28c00be2fcf77dfd f526a89450acc68b9835e4c926135eed6ffd2a45""".split())
found=set()
for n in [111,116,117,118,125,126]:
 for p in (root/f'r{n}_research').glob('*.md'):
  b=p.read_bytes(); h=sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
  if h in wanted:found.add(h)
assert found==wanted,wanted-found
# Parallel positive bonds under half-cell reflection, each spatial projection retained.
rosters=0
for mu,tau in product(range(4),repeat=2):
 corners={u for u in product(range(2),repeat=4) if u[mu]==0}
 def refl(u):
  u=list(u);u[tau]=1-u[tau]-int(mu==tau);return tuple(u)
 assert {refl(u) for u in corners}==corners
 rosters+=1
# Exact quarter-grid: complex integers, magnitude squares as pairs.
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def summer(arr):return tuple(map(sum,zip(*arr)))
def n2(a):return a[0]**2+a[1]**2
uni=[(1,0),(0,1),(-1,0),(0,-1)]; gram=0
for ang in product(range(4),repeat=4):
 H=[]
 for mu in range(4):
  corners=[u for u in product(range(2),repeat=4) if u[mu]==0]
  factor=(1,0)
  for i in range(4):
   if i!=mu:factor=mul(factor,add((1,0),uni[ang[i]]))
  assert factor==summer([uni[sum(a*t for a,t in zip(ang,u))%4] for u in corners]); assert n2(factor)<=64;H.append(factor)
 for seed in [1,2,3]:
  pieces=[mul(H[i%4],(i*i-2*seed,i*seed-1)) for i in range(10)]
  assert n2(summer(pieces))<=len(pieces)*sum(map(n2,pieces))
  marked=[mul((uni[ang[j]][1],0),pieces[j]) for j in range(1,4)]
  assert n2(summer(marked))<=3*sum(map(n2,marked));gram+=1
# Arbitrary symmetric raw Ward tensor with nonzero first divergence.
wards=0
for b in range(1,11):
 K=(b+2,2-b,b+1,-b);R=[[b*(i+j+2)+(i+1)*(j+1) for j in range(4)] for i in range(4)]
 D=[sum(K[i]*R[i][j] for i in range(4)) for j in range(4)]
 B=sum(K[i]*K[j]*R[i][j] for i in range(1,4) for j in range(1,4));A=R[0][0]
 DB=sum(K[i]*D[i] for i in range(1,4))-K[0]*D[0]
 assert DB==B-K[0]**2*A and K[0]**2*abs(A)<=abs(B)+abs(DB);wards+=bool(DB)
assert wards>=8
# Exact *finite cyclic* even slab and native interpolation, computed in a splitting field.
P=193;N=64;d=3;hard=list(range(15,24));omega=pow(5,3,P)
assert pow(omega,N,P)==1!=pow(omega,N//2,P)
def inv(a):return pow(a%P,-1,P)
def z(j):return (2-pow(omega,j,P)-pow(omega,-j,P))%P
Z=list(map(z,hard))
def interp(val,x):
 return sum(y*prod((x-zj)*inv(zi-zj)%P for zj in Z if zj!=zi) for zi,y in zip(Z,val))%P
def coef(t,q):
 if min(t,N-t)<d:return ((min(t,N-t)+2)**2+q+7)%P
 return (pow(q,t-d,P)+pow(q,N-d-t,P))%P
def h(j,q):return sum(coef(t,q)*pow(omega,j*t,P) for t in range(N))%P
cnt=0
for q in [0,1,2,3,4,5,6,8,12,17]:
 vals=[h(j,q) for j in hard]
 for j in [1,2,3,4,5]:
  x=z(j); diff=(h(j,q)-interp(vals,x))%P
  if q in [0,1]:assert diff==0
  else:
   s=(1-q)**2*inv(q)%P
   if any((s+w)%P==0 for w in Z+[x]):continue
   phi=prod((a-x)*inv(a+s)%P for a in Z)*inv(s+x)%P
   assert diff==pow(q,-d-1,P)*(1-pow(q,N,P))*(1-q*q)*phi%P
  cnt+=1
# Finite rational positive protected kernels: exact numerical examples, not continuum proof.
posit=0; nodes=[F(j,8) for j in range(8,17)]
for n in range(15,60):
 q=1-F(1,n);s=(1-q)**2/q
 for x in [s/4,s,4*s]:
  phi=prod((a-x)/(a+s) for a in nodes)/(s+x)
  assert s*phi>F(1,10);posit+=1
print('PASS: immutable source pins',len(found),'half-cell rosters',rosters,'exact phase/Gram',gram,'nonzero Ward',wards,'native one-bin contacts/ties/cyclic spectra',cnt,'positive rational guards',posit)
