"""Exact finite hard2 bare Wilson stationary reference, constrained fixed coarse links.
Compute the COMPLETE pure-gauge unweighted tile-defect regular epsilon^2*dV coefficient
for one physical external coarse-link variation, not interacting prepared density/fermion."""
from fractions import Fraction as F
from itertools import product,combinations
import sympy as s
bits=list(product(range(2),repeat=4)); zero=(0,)*4
res=bits; cells=bits; edges0=list(product(res,range(4))); idx={e:k for k,e in enumerate(edges0)}
pairs=list(combinations(range(4),2)); faces0=list(product(res,pairs))
def unit(i): return tuple(int(j==i) for j in range(4))
def addbit(r,i):
 rr=list(r); cr=rr[i];rr[i]=1-rr[i];return tuple(rr),cr
tr=[]
for child in res[1:]:
 i=max(j for j in range(4) if child[j]); parent=list(child);parent[i]=0
 tr.append(idx[(tuple(parent),i)])
sol=[idx[(unit(i),i)] for i in range(4)]
free=[k for k in range(64) if k not in tr+sol]; ix={k:i for i,k in enumerate(free)}
assert len(free)==45
def addsite(x,i): # physical (cell,residue)
 c,r=x; rr,carry=addbit(r,i); cc=list(c); cc[i]=(cc[i]+carry)%2
 return tuple(cc),rr
def E(x,i):return x[0],idx[(x[1],i)]
def faceword(x,i,j):
 return [(E(x,i),1),(E(addsite(x,i),j),1),(E(addsite(x,j),i),-1),(E(x,j),-1)]
faces=[faceword((c,r),i,j) for c in cells for r in res for i,j in pairs]
def inv(w):return [(e,-sgn) for e,sgn in reversed(w)]
def cj(p,w):return p+w+inv(p)
x0=zero,zero;x10=addsite(x0,0);x01=addsite(x0,1);x11=addsite(x01,0)
a=[(E(x0,0),1)];b=[(E(x0,1),1)];a1=[(E(x01,0),1)]
tiles=[cj(a,faceword(x10,0,1)),faceword(x0,0,1),cj(b+a1,faceword(x11,0,1)),cj(b,faceword(x01,0,1))]
def row(w):
 d={}
 for e,sgn in w:
  if e[1] in ix: d[e]=d.get(e,F(0))+sgn
 return {e:v for e,v in d.items() if v}
r=[row(w) for w in tiles]
assert all(sum(q.get(e,0) for q in r)==0 for e in set().union(*[set(q) for q in r]))
# Fourier inverse of actual constrained H, all modes exact.
def Dp(p):
 D=s.zeros(96,45)
 def add(k,e,c):
  j=idx[e]
  if j in ix:D[k,ix[j]]+=c
 for k,(residue,(i,j)) in enumerate(faces0):
  ri,ci=addbit(residue,i);rj,cj_=addbit(residue,j)
  add(k,(residue,j),-1);add(k,(ri,j),(-1)**(p[i]*ci))
  add(k,(residue,i),1);add(k,(rj,i),-(-1)**(p[j]*cj_))
 return D
def phase(p,c):return (-1)**sum(x*y for x,y in zip(p,c))
def asf(x):return F(int(s.numer(x)),int(s.denom(x)))
def solve_batch(rhs):
 out=[{(c,k):F(0) for c in cells for k in free} for v in rhs]
 for p in bits:
  D=Dp(p); H=D.T*D; Inv=H.inv(method='DM')
  R=s.Matrix([[sum(phase(p,c)*v.get((c,k),0) for c in cells) for v in rhs] for k in free])
  Y=Inv*R
  for m in range(len(rhs)):
   v=[asf(Y[j,m])/16 for j in range(len(free))]
   for c in cells:
    sg=phase(p,c)
    for k,n in zip(free,v):out[m][c,k]+=sg*n
 return out
# One literal external positive coarse edge at root, direction 0; its solved second link is V exactly.
Afix={(zero,sol[0]):F(1)}
rhs={}
for w in faces:
 c=sum(sgn*Afix.get(e,0) for e,sgn in w)
 if c:
  for e,sgn in w:
   if e[1] in ix: rhs[e]=rhs.get(e,F(0))-sgn*c
u0,u1,u2,u3,Afree=solve_batch(r+[rhs]);us=[u0,u1,u2,u3]
A={**Afree,**Afix}
def dot(a,b):return sum(v*b.get(e,0) for e,v in a.items())
C=[[dot(r[i],us[j]) for j in range(4)] for i in range(4)]
assert all(sum(q)==0 for q in C)
# Verify true linear stationary normal equation.
resid={}
for w in faces:
 c=sum(sg*A.get(e,0) for e,sg in w)
 if c:
  for e,sg in w:
   if e[1] in ix:resid[e]=resid.get(e,F(0))+sg*c
assert all(v==0 for v in resid.values())
t=[sum(sg*A.get(e,0) for e,sg in w) for w in tiles]
assert sum(t)==1 # true coarse external plaquette linear flux
# z_i encodes actual t epsilon imaginary product derivative, including base transport words.
zs=[]
for w in tiles:
 z={}
 for (ei,si),(ej,sj) in combinations(w,2):
  if ej[1] in ix:z[ej]=z.get(ej,F(0))+si*A.get(ei,0)*sj
  if ei[1] in ix:z[ei]=z.get(ei,F(0))-sj*A.get(ej,0)*si
 zs.append(z)
# S3 of unit Wilson plaquette: +sum_{i<j<k} det(y_i,y_j,y_k) on actual orientation.
def bilinear_J(u,v):
 val=F(0)
 for w in faces:
  for tri in combinations(w,3):
   (e0,s0),(e1,s1),(e2,s2)=tri
   A0=s0*A.get(e0,0);A1=s1*A.get(e1,0);A2=s2*A.get(e2,0)
   u0=s0*u.get(e0,0);u1=s1*u.get(e1,0);u2=s2*u.get(e2,0)
   v0=s0*v.get(e0,0);v1=s1*v.get(e1,0);v2=s2*v.get(e2,0)
   val+=A0*(u1*v2-u2*v1)+A1*(u2*v0-u0*v2)+A2*(u0*v1-u1*v0)
 return val
# derivative G12_ij = -z_i H^-1 r_j + r_i H^-1 z_j - u_i^T J u_j.
K=[[F(0) for j in range(4)] for i in range(4)]
for i,j in combinations(range(4),2):
 K[i][j]=-dot(zs[i],us[j])+dot(zs[j],us[i])-bilinear_J(us[i],us[j]);K[j][i]=-K[i][j]
alpha=[sum(t[:i])-sum(t[i+1:]) for i in range(4)]
assert all(sum(K[i][j] for i in range(4))==sum(alpha[i]*C[i][j] for i in range(4)) for j in range(4))
cube=-F(1,2)*sum(3*C[j][j]*t[i]+2*C[i][j]*t[j] for i in range(4) for j in range(4) if i!=j)
cube+=sum(-3*C[j][k]*t[i]+C[i][k]*t[j]-3*C[i][j]*t[k] for i,j,k in combinations(range(4),3))
quad=2*sum(K[i][j] for i,j in combinations(range(4),2))
print('PASS exact real-space/Fourier constrained stationary field, ordered tile flux and differentiated covariance Ward')
print('external actual tile first jets:',t)
print('C:',C)
print('kappa:',K)
print('intrinsic cubic:',cube,float(cube))
print('quadratic nonflat covariance:',quad,float(quad))
print('complete regular PURE GUAGE defect coefficient:',cube+quad,float(cube+quad))
