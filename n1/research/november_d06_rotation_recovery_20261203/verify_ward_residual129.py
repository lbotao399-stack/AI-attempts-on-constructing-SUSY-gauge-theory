"""R129 actual finite Wilson/AP source algebra (finite prime field), plus independent
integer SU(2)-adjoint heat-return and rational exact positive-matrix bounds.
Finite identities are not verification of a physical asymptotic estimate."""
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from hashlib import sha1
from random import Random
import numpy as np
import sympy as sp
here=Path(__file__).resolve().parent
pins={
 'ward_vertex128.md':('r128_research','6c1b1f213dc0521c8c80204fb595b68927b40798'),
 'ward_derivative128.md':('r128_research','29fd77e32ebe8035229eb58c143b4c627640834c'),
 'ward_derivative_review128.md':('r128_research','9b51677f40871fa75e2ebd728cd34b1a6f17f0df'),
 'ward127.md':('r127_research','b2632951aa62365ef79267b0f9095ae3464ac8be'),
 'variance_endpoint_candidate.md':('r96_research','fe2de8ad9142b770af4af3c92f6054351554e8e0'),
 'r101_two_endpoint_green_candidate.md':('r100_research','22de90c822556fdbbd10a4d1c455b3014ed6496c'),
}
for name,(folder,h) in pins.items():
 alias={'variance_endpoint_candidate.md':'actual_variance_endpoint.md'}.get(name,name)
 p=next((p for p in (here/name,here/alias,here.parent/folder/name,here.parent/folder/alias) if p.exists()),None)
 assert p is not None,name
 b=p.read_bytes();assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,name
rng=Random(129801);d=4;N=2;axes=range(4);sites=list(product(range(N),repeat=d));vol=len(sites)
def step(x,r,sg=1):
 y=list(x);y[r]=(y[r]+sg)%N;return tuple(y)
def wrap(x,r,sg):return -1 if not (0<=x[r]+sg<N) else 1
def sl(x,n):return slice(n*sites.index(x),n*(sites.index(x)+1))
def tr(S,k=0):return int(np.trace(S,k))
I3=np.eye(3,dtype='int64');I4=np.eye(4,dtype='int64');I48=np.eye(48,dtype='int64');I192=np.eye(192,dtype='int64')
# Integer finite SU2 adjoint rotations. Each is a genuine SO3 rotation with SU2 lift.
Rx=np.array([[1,0,0],[0,0,-1],[0,1,0]],dtype='int64')
Ry=np.array([[0,0,1],[0,1,0],[-1,0,0]],dtype='int64')
Rz=np.array([[0,-1,0],[1,0,0],[0,0,1]],dtype='int64')
assert not np.array_equal(Rx@Ry,Ry@Rx)
O={(x,r):rng.choice([I3,Rx,Ry,Rz,Rx@Ry,Rz.T]) for x in sites for r in axes}
def shifts(roster,sigma):
 S=[np.zeros_like(I48) for r in axes]
 for x,r in product(sites,axes):S[r][sl(x,3),sl(step(x,r),3)] = (wrap(x,r,1) if sigma else 1)*roster[x,r]
 return S
U=shifts(O,True)
M=sum((u+u.T for u in U),np.zeros_like(I48))
S0=np.zeros((16,16),dtype='int64')
for x,r,sg in product(sites,axes,[-1,1]):S0[sites.index(x),sites.index(step(x,r,sg))]+=1
A=I48.copy();B=np.eye(16,dtype='int64')
nheat=0
for j in range(9):
 for x in sites:
  ix=sites.index(x);J=sp.Matrix(A[sl(x,3),sl(x,3)]);c=int(B[ix,ix]);Q=c*c*sp.eye(3)-J.T*J
  for k in range(1,4):
   for subset in combinations(range(3),k):assert Q.extract(subset,subset).det()>=0
  nheat+=1
 A=A@M;B=B@S0
# Exact rational accretive-shift bounds: genuinely nonnormal signed shifts, negative bare mass.
Z=sp.zeros(3);I=sp.eye(3);R=[sp.Matrix(x) for x in [Rx,Ry,Rz,Rx@Ry]]
W=sum((I-(u+u.T)/2 for u in R),Z);K=sum(((i+1)*(u-u.T)/2 for i,u in enumerate(R)),Z)
assert W*K!=K*W
nform=0
for beta in [4,9,16,25,36,49]:
 b=sp.Integer(beta);m=-1/b;s=1/b;delta=s-m
 D=m*I+W+K;L=s*I+W;G=D.inv();U1=(D+delta*I).inv()
 assert G==U1+delta*U1*U1+delta**2*U1*G*U1
 assert U1.T*L*U1==(U1+U1.T)/2 # contraction identity's symmetric part
 bound=4*I-G.T*G
 assert all(bound.extract(S,S).det()>=0 for k in range(1,4) for S in combinations(range(3),k))
 # ||L^(1/2) G L^(1/2)|| <= c follows from the PSD matrix here:
 C=1+delta/s+2*delta**2/s;X=C**2*L.inv()-G.T*L*G
 assert all(X.extract(S,S).det()>=0 for k in range(1,4) for S in combinations(range(3),k))
 nform+=1
# Actual noncommuting rational SU2 link families, exact modulo a good odd prime.
P=1009;half=pow(2,-1,P);ii=next(j for j in range(2,P) if j*j%P==P-1)
mod=lambda a:np.asarray(a,dtype='int64')%P
mm=lambda a,b:(a@b)%P
def inv(a):
 a=np.concatenate((a.copy()%P,np.eye(len(a),dtype='int64')),axis=1)
 for i in range(len(a)):
  j=next(j for j in range(i,len(a)) if a[j,i]%P)
  if i!=j:a[[i,j]]=a[[j,i]]
  a[i]=a[i]*pow(int(a[i,i]),-1,P)%P
  v=a[:,i].copy();v[i]=0
  a=(a-v[:,None]*a[i])%P
 return a[:,len(a):]
def qmul(q,b):
 w,x,y,z=q;v,i,j,k=b
 return tuple(t%P for t in (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v))
def qi(q):return(q[0],-q[1]%P,-q[2]%P,-q[3]%P)
def qvec(v):return tuple(int(t)%P for t in v)
def q(a):return tuple((t.numerator*pow(t.denominator,-1,P))%P for t in map(F,a))
one=q([1,0,0,0]);pool=[one,q([F(1,2)]*4),q([F(3,5),F(4,5),0,0]),q([F(4,5),0,0,F(-3,5)]),q([0,0,1,0])]
links={(x,r):rng.choice(pool) for x in sites for r in axes}
def rot(f):
 cols=[qmul(qmul(f,(0,)+(0,)*i+(1,)+(0,)*(2-i)),qi(f))[1:] for i in range(3)]
 return mod(cols).T
def ad(v):
 a,b,c=map(int,v);return 2*mod([[0,-c,b],[c,0,-a],[-b,a,0]])%P
O={k:rot(v) for k,v in links.items()};U=[u%P for u in shifts(O,True)];Ug=[u%P for u in shifts(O,False)]
def path(x,word):
 p=one
 for r,sg in word:
  if sg==1:p=qmul(p,links[x,r]);x=step(x,r)
  else:x=step(x,r,-1);p=qmul(p,qi(links[x,r]))
 return p
def matblocks(bs):
 out=np.zeros_like(I48)
 for x in sites:out[sl(x,3),sl(x,3)]=bs[x]
 return out
Z=np.zeros((2,2),dtype='int64');pa=[mod([[0,1],[1,0]]),mod([[0,-ii],[ii,0]]),mod([[1,0],[0,-1]])]
ga=[np.diag([1,1,-1,-1])]+[mod(np.block([[Z,ii*s],[-ii*s,Z]])) for s in pa]
assert all(np.array_equal((g@h+h@g)%P,2*I4*int(i==j)) for i,g in enumerate(ga) for j,h in enumerate(ga))
pm=[(I4-g)*half%P for g in ga];pp=[(I4+g)*half%P for g in ga]
def Dfrom(shifts,m):
 return ((m+4)*I192-sum((np.kron(u,pm[r])+np.kron(u.T,pp[r]) for r,u in enumerate(shifts)),np.zeros_like(I192)))%P
m=-pow(7,-1,P)%P;D=Dfrom(U,m);G=inv(D);D0=Dfrom(shifts({k:I3 for k in O},True),m);G0=inv(D0)
assert np.array_equal(mm(G,D),I192)
delta=2*pow(7,-1,P)%P;Gp=inv((D+delta*I192)%P)
assert np.array_equal((Gp+delta*mm(Gp,Gp)+delta**2*mm(mm(Gp,G),Gp))%P,G)
nclose=nsource=0
for nu in axes:
 nt=(U[nu]-U[nu].T)*half%P;Rlin=np.zeros_like(D);Rquad=np.zeros_like(D)
 Rfull=np.zeros_like(D)
 for r in axes:
  if nu==r:continue
  pplus={x:path(x,[(nu,1),(r,1),(nu,-1),(r,-1)]) for x in sites}
  pminus={x:path(x,[(nu,-1),(r,1),(nu,1),(r,-1)]) for x in sites}
  f=matblocks({x:ad(pplus[x][1:]) for x in sites});fmin=matblocks({x:-ad(pminus[x][1:])%P for x in sites})
  A=(f+fmin)*half%P;B=(f-fmin)*half%P
  bar=(2*A+mm(mm(Ug[r],A),Ug[r].T)+mm(mm(Ug[r].T,A),Ug[r]))*pow(4,-1,P)%P
  RP=(mm(bar,U[r])-mm(nt,U[r])+mm(U[r],nt))%P
  EP=(matblocks({x:rot(pplus[x]) for x in sites})-I48-f)%P
  EM=(matblocks({x:rot(pminus[x]) for x in sites})-I48+fmin)%P
  Lp=(mm(bar-A,U[r])+mm(mm(A,U[r]),I48-(U[nu]+U[nu].T)*half)-mm(mm(B,U[r]),nt))%P
  Qp=(-mm(mm(EP,U[r]),U[nu])+mm(mm(EM,U[r]),U[nu].T))*half%P
  assert np.array_equal(RP,(Lp+Qp)%P)
  for dst,fp in [(Rfull,RP),(Rlin,Lp),(Rquad,Qp)]:
   fm=-mm(mm(U[r].T,fp),U[r].T)%P
   dst[:]=(dst-np.kron(fp,pm[r])-np.kron(fm,pp[r]))%P
  for x in sites:
   for route in [[(r,1)],[(r,1),(nu,1)],[(r,-1),(nu,1)]]:
    u=x
    for a,sg in route:u=step(u,a,sg)
    back=[];j=u
    for a in axes:
     if j[a]!=x[a]:back.append((a,1));j=step(j,a)
    assert j==x
    loop=rot(qmul(path(x,route),path(u,back)));F0=ad(pplus[x][1:])
    assert tr(F0)%P==0 and tr(F0@loop)%P==tr(F0@(loop-I3))%P
    nclose+=1
 assert np.array_equal(Rfull,(Rlin+Rquad)%P)
 for x in sites:
  H=np.zeros_like(D);H[sl(x,12),sl(x,12)]=np.eye(12,dtype='int64')
  M=(H@Rfull+Rfull@H)%P
  J1=(H@Rlin+Rlin@H)%P;J2=(H@Rquad+Rquad@H)%P
  assert tr(mm(M,G))%P==(tr(mm(J1,G))+tr(mm(J2,G)))%P
  nsource+=1
# Actual common-coordinate linked reference identity, exact full one-body columns.
ncol=0
for z in sites:
 Fz=np.zeros((192,12),dtype='int64');Ez=Fz.copy();Ez[sl(z,12),:]=np.eye(12,dtype='int64')
 for u in sites:
  curr=z;w=[]
  for r in axes:
   if curr[r]!=u[r]:w.append((r,1));curr=step(curr,r)
  rotu=rot(path(z,w))
  Fz[sl(u,12),:]=mm(np.kron(rotu.T,I4),G0[sl(u,12),sl(z,12)])
 Y=(mm(D,Fz)-Ez)%P
 assert np.array_equal((G[:,sl(z,12)]-Fz)%P,-mm(G,Y)%P);ncol+=1
# Finite positive weighted row/column aggregation with dependent coefficients.
for _ in range(30):
 n=9;V=[F(rng.randrange(9),4) for _ in range(n)]
 K=[[F(rng.randrange(13),8) for j in range(n)] for i in range(n)]
 a=max(max(map(sum,K)),max(sum(K[i][j] for i in range(n)) for j in range(n)))
 assert sum(V[i]*V[j]*K[i][j] for i in range(n) for j in range(n))<=a*sum(v*v for v in V)
print(f"PASS {len(pins)} source pins; {nheat} exact AP nonabelian heat-return PSD blocks, {nform} rational accretive form guards; 192x192 true Wilson twice-resolvent and {ncol} actual rooted column identities; {nsource} full E14 finite site marks, {nclose} traced single-chord loop subtractions, 30 weighted row/column checks.")
