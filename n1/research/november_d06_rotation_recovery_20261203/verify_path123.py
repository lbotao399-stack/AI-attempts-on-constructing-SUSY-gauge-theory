"""Planted square in the actual spatial Wilson B inverse. Exact arithmetic only."""
from fractions import Fraction as F
from math import factorial
from itertools import product
from pathlib import Path
from hashlib import sha1
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
# Optional source-identity replay in the cloud layout.
root=Path(__file__).resolve().parent.parent
for dr,p,s in [('r117_research','sandwich117.md','e91501096e72978cbbaed5c09857360d7c7a5d45'),('r118_research','literal_tail118.md','1d9ccb18d5b4af6cdc54680daa4935c7cf584c08'),('r122_research','temporal122.md','10432944961d05af15cff8e53dbaf5e445a4510c'),('r122_research','temporal_review122.md','0f9346290bdba7fdb3025c3f4c90faba8511eb0d')]:
 f=root/dr/p
 if f.exists(): assert blob(f)==s
K=100
def green(dx):
 L=sum(dx);G=F()
 for k in range(L,K+1,2):
  rem=(k-L)//2;tot=0
  for i in range(rem+1):
   for j in range(rem+1-i):
    n=(i,j,rem-i-j);den=1
    for a,x in zip(n,dx): den*=factorial(a)*factorial(a+x)
    tot+=factorial(k)//den
  G+=F(tot,8**k)
 return G
g,m,d=[green(v) for v in [(0,0,0),(1,0,0),(1,1,0)]]
err=4*F(3,4)**(K+1)
def C(w): return (w+1/w)/2
def band(R,cr,wl,wh):
 # R errors <=4 err; critical cosh = cr+4/R
 assert R>4*err and C(wl)<cr+4/(R+4*err)<=cr+4/(R-4*err)<C(wh)
R0=g+2*m+d;R1=g-d;R2=g-2*m+d
band(R0,1,F(7128728,10**6),F(7128729,10**6))
band(R1,0,F(72946,10**4),F(72947,10**4))
band(R2,-1,F(74050,10**4),F(74051,10**4))
assert (C(F(712,100))-1)*(R0+4*err)/4<1
# Proof of .192 log(7.12)>3/8, without floating-point log.
def loglb(x,K=60):
 u=(x-1)/(x+1)
 return 2*sum(u**(2*k+1)/(2*k+1) for k in range(K))
assert F(192,1000)*loglb(F(712,100))>F(3,8)
# Independently build exact AP free Green columns via a periodic even-torus rational solve.
# 4^3 sites, all three antiperiodic seams. No source-time measure modeled.
def ident(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def inv(M):
 n=len(M);A=[a[:] + b for a,b in zip(M,ident(n))]
 for j in range(n):
  p=next(i for i in range(j,n) if A[i][j]); A[p],A[j]=A[j],A[p]
  c=A[j][j];A[j]=[x/c for x in A[j]]
  for i in range(n):
   if i==j or not A[i][j]:continue
   c=A[i][j];A[i]=[x-c*y for x,y in zip(A[i],A[j])]
 return [a[n:] for a in A]
def mul(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
N=4; pts=list(product(range(N), repeat=3)); A=ident(len(pts));kap=F(1,8); idx={u:i for i,u in enumerate(pts)}
for i,u in enumerate(pts):
 for k in range(3):
  for s in [-1,1]:
   v=list(u);v[k]+=s;sign=1 if 0<=v[k]<N else -1;v[k]%=N
   A[i][idx[tuple(v)]]-=kap*sign
G=inv(A); p=[idx[tuple(q)] for q in [(1,1,1),(2,1,1),(2,2,1),(1,2,1)]]
H=[[G[i][j] for j in p] for i in p]; RG=sum(H[0]);assert all(sum(z)==RG for z in H)
a,b,d0,b2=H[0]; assert b==b2
assert H==[[[a,b,d0,b][(j-i)%4] for j in range(4)] for i in range(4)]
# Real complex-angle Cartan z=e^{-2t} rational, m=+1 and -1. Restrict the original
# full inverse by one exact finite-rank Woodbury solve, independently of the uniform-mode formula.
for z in map(F,['1','6/5','7/3','5','8','2/5','1/3']):
 V=[[F(0) for _ in range(4)] for _ in range(4)]
 for i in range(4):V[i][(i+1)%4]=kap*(z-1);V[i][(i-1)%4]=kap*(1/z-1)
 I=ident(4);HV=mul(H,V);Mt=[[I[i][j]-HV[i][j] for j in range(4)] for i in range(4)]
 actual=mul(inv(Mt),H)
 assert sum(map(sum,actual))==4*RG/(1-kap*RG*(z+1/z-2))
 # complex conjugate quarter-momenta summarized algebraically
 g1=a-d0;g2=a-2*b+d0
 q0=RG/(1-kap*RG*(z+1/z-2))
 q2=g2/(1+kap*g2*(z+1/z-2))
 pair=2*g1/(1+(kap*g1*(z-1/z))**2)
 assert all(row[i]==(q0+pair+q2)/4 for i,row in enumerate(actual))
 if z==F(7,3): # direct full 64×64 AP operator, no finite-rank reduction
  full=[r[:] for r in A]
  for i in range(4):
   for j in range(4):full[p[i]][p[j]]-=V[i][j]
  got=inv(full)
  assert [[got[i][j] for j in p] for i in p]==actual
# Laurent recurrence r+r^{-1}=2c checks Fourier Poisson factor and its denominator.
for a in range(2,12):
 for b in range(1,a):
  r=F(b,a); c=C(r); a0=2*r/(1-r*r)
  for k in range(13):
   h=lambda n: a0*r**abs(n)
   assert c*h(k)-(h(k+1)+h(k-1))/2==(1 if k==0 else 0)
print('PASS: exact degree-100 cubic Green brackets: dominant limit w in (7.128728,7.128729), transverse (7.2946,7.2947), opposite (7.4050,7.4051). 7.12 regular, 0.192 log 7.12 > 3/8. Exact 64-site AP Wilson/charged diagonal and compressed Schur inverses; reciprocal Fourier recurrence.')
