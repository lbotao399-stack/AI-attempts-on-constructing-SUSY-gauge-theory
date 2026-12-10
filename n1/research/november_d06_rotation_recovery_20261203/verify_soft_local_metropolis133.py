"""Exact R133 finite checks: actual quaternion geometry/stencil rank ingredients,
and finite detailed balance/product gap arithmetic. No continuum/gap simulation."""
from fractions import Fraction as Q
from itertools import product
from hashlib import sha1
from pathlib import Path
from random import Random
import numpy as np
from scipy.sparse import coo_matrix
import sympy as sp

here=Path(__file__).resolve().parent
pins={
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'actual_point_to_set_entropy.md':('d06_r88','1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4'),
 'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
 'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
 'soft_strip_quotient131.md':('r131_research','ee6192af574ff36153a6149be9fdf55751875626'),
 'soft_fisher132.md':('r132_research','ef585ed6870a3008441a9dbddedc8f13250d67b9'),
 'soft_coherent_shift132.md':('r132_research','71fafcafa0c4f2c379ba549f4ad796552355ec0f')}
def gitsha(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 assert any(p.is_file() and gitsha(p.read_bytes())==pin for p in (here/name,here.parent/folder/name)),name

rng=Random(13381)
unit=(1,0,0,0)
bases=[tuple(int(i==j) for i in range(4)) for j in range(4)]
pool=[*bases,*(tuple(Q(s,2) for s in z) for z in product((-1,1),repeat=4))]
def qm(a,b):
 w,x,y,z=a;v,X,Y,Z=b
 return (w*v-x*X-y*Y-z*Z,w*X+x*v+y*Z-z*Y,w*Y-x*Z+y*v+z*X,w*Z+x*Y-y*X+z*v)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def sign(q,s):return tuple(s*x for x in q)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def muls(a,t):return tuple(t*x for x in a)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def adjv(q,v):return qm(qm(q,(0,*v)),inv(q))[1:]
def adj(q):
 return np.array([[int(adjv(q,a[1:])[i]) for a in bases[1:]] for i in range(3)],dtype=np.int64)
def skew_axis(q):return muls(q[1:],4*q[0]) # skew(Ad q) vector, harmless scalar convention

# Actual 4D stored links; face linearity in active link including inverses,
# independent opposite frozen quadrant references at its base.
N=4; sites=list(product(range(N),repeat=4)); edges=[(x,i) for x in sites for i in range(4)]
def step(x,i,s):return tuple((v+s*(j==i))%N for j,v in enumerate(x))
def walk(x,path):
 out=[]
 for i,s in path:
  y=step(x,i,s)
  out.append(((x if s==1 else y,i),s))
  x=y
 return out
def face(x,i,j,s=1,t=1):
 return walk(x,[(i,s),(j,t),(i,-s),(j,-t)])
def hol(U,path):
 q=unit
 for e,s in path:q=qm(q,U[e] if s==1 else inv(U[e]))
 return q
U=dict((e,rng.choice(pool)) for e in edges)
# Build all positive elementary faces once, every active edge sees six terms.
faces=[face(x,i,j) for x in sites for i in range(4) for j in range(i+1,4)]
incident={e:[] for e in edges}
for f in faces:
 assert len({e for e,_ in f})==4
 for e,_ in f:incident[e].append(f)
nlinear=nframe=nchange=0
for e in edges:
 assert len(incident[e])==6
 old=U[e]; hs=[]
 for j in range(4):
  U[e]=bases[j]
  hs.append(sum(hol(U,f)[0] for f in incident[e]))
 assert dot(hs,hs)<=36
 for u in pool:
  U[e]=u
  assert sum(hol(U,f)[0] for f in incident[e])==dot(hs,u)
  nlinear+=1
 U[e]=old
 # Take two opposite quadrants in a spatial perpendicular plane (3=time).
 x,mu=e
 i,j=[k for k in range(3) if k!=mu][:2]
 fs=[face(x,i,j,1,1),face(x,i,j,-1,-1)]
 reads=[{g for g,_ in f} for f in fs]
 assert all(e not in k for k in reads)
 assert reads[0]-reads[1] and reads[1]-reads[0]
 # Force axes independently by one exclusive oriented edge per leaf.
 saved=U.copy()
 axes=[]
 for f,r0,r1,qtarget in zip(fs,reads,reads[::-1],[(Q(1,2),Q(1,2),Q(1,2),Q(1,2)),(Q(1,2),Q(-1,2),Q(1,2),Q(1,2))]):
  k=next(i for i,(g,sg) in enumerate(f) if g in r0-r1)
  g,sg=f[k]; a=hol(U,f[:k]); b=hol(U,f[k+1:])
  v=qm(qm(inv(a),qtarget),inv(b)); U[g]=v if sg==1 else inv(v)
  assert hol(U,f)==qtarget
  axes.append(skew_axis(qtarget))
 a,b=[skew_axis(hol(U,f)) for f in fs]; assert [a,b]==axes
 c=cross(a,b);assert dot(c,c)>0
 g=rng.choice(pool)
 # Gauge/center compatibility of the unnormalized Gram-Schmidt frame.
 aperp=sub(b,muls(a,dot(a,b)/dot(a,a)))
 ga,gb=adjv(g,a),adjv(g,b); gc=adjv(g,c)
 assert cross(ga,gb)==gc
 assert sub(gb,muls(ga,dot(ga,gb)/dot(ga,ga)))==adjv(g,aperp)
 assert all(skew_axis(sign(gq,-1))==skew_axis(gq) for gq in (hol(U,fs[0]),hol(U,fs[1])))
 nframe+=1
 U=saved
 # Noncentral SU2 multiplier makes the two face linear forms not ± equal.
 ref=pool[-1]; assert ref[1:]!=(0,0,0)
 f=incident[e][0]; aa=[];bb=[]
 for u in bases:
  U[e]=u;aa.append(hol(U,f)[0]);U[e]=qm(ref,u);bb.append(hol(U,f)[0])
 assert dot(aa,aa)==dot(bb,bb)==1 and aa!=bb and aa!=list(sign(bb,-1))
 U[e]=old;nchange+=1

# Native scaled realified original Wilson stencil, verifies actual old/new
# rank after one-link change including AP seam blocks. Cofinal geometry N=3
# diagnostic avoids duplicate opposite neighbor entries, not physical limit.
I2=np.eye(2,dtype=np.complex128)
X=np.array(((0,1),(1,0)),dtype=np.complex128)
Y=np.array(((0,-1j),(1j,0)),dtype=np.complex128)
Z=np.diag((1,-1)).astype(np.complex128)
def realify(A):
 a=np.block([[A.real,-A.imag],[A.imag,A.real]])
 assert np.array_equal(a,a.astype(np.int64));return a.astype(np.int64)
gam=[realify(g) for g in (np.kron(X,I2),np.kron(Y,I2),np.kron(Z,X),np.kron(Z,Y))]
I=np.eye(8,dtype=np.int64)
shape=(3,3,3,3)
ss=list(product(*(range(g) for g in shape))); idx={x:i for i,x in enumerate(ss)}
def sh(x,i):return tuple((v+(k==i))%shape[k] for k,v in enumerate(x))
EE=[(x,i) for x in ss for i in range(4)];dim=len(ss)*24
def makeD(U):
 rows=[];cols=[];vals=[]
 def add(i,j,M):
  xx,yy=np.nonzero(M)
  rows.extend((24*i+xx).tolist());cols.extend((24*j+yy).tolist());vals.extend(M[xx,yy].tolist())
 for x in ss:add(idx[x],idx[x],15*np.eye(24,dtype=np.int64))
 for x,mu in EE:
  i,j=idx[x],idx[sh(x,mu)]
  a=adj(U[(x,mu)])
  ap=-1 if x[mu]==shape[mu]-1 else 1
  add(i,j,-2*ap*np.kron(I-gam[mu],a));add(j,i,-2*ap*np.kron(I+gam[mu],a.T))
 A=coo_matrix((np.array(vals,dtype=np.int64),(rows,cols)),shape=(dim,dim)).tocsr()
 A.eliminate_zeros();return A
def infnorm(A):return int(np.max(np.asarray(abs(A).sum(axis=1))))
def mm(A,B):
 assert infnorm(A)*infnorm(B)<2**60
 return A@B
uu=dict((e,rng.choice(pool)) for e in EE);D=makeD(uu);Qt=mm(D.T,D)
nrank=0
for i in range(4):
 for pos in (0,shape[i]-1):
  x=tuple(pos if k==i else 0 for k in range(4));y=sh(x,i);e=(x,i)
  rr=[24*idx[z]+k for z in (x,y) for k in range(24)]
  vv=uu.copy();vv[e]=next(u for u in pool if not np.array_equal(adj(u),adj(uu[e])))
  D2=makeD(vv);dD=D2-D;dD.eliminate_zeros()
  ix,jx=dD.nonzero()
  assert set(ix)<=set(rr) and set(jx)<=set(rr)
  assert sp.Matrix((adj(vv[e])-adj(uu[e])).tolist()).rank()<=2
  assert sp.Matrix(dD[rr,:][:,rr].toarray().tolist()).rank()<=16
  # Realification doubles physical complex ranks. This exact algebra
  # verifies Gram difference with two rank-limited factors; no eigenvalue estimate.
  dQ=mm(D2.T,D2)-Qt
  assert (dQ-(mm(D2.T,dD)+mm(dD.T,D))).nnz==0
  nrank+=1

# Exact finite MH and tensor-gap diagnostics: complete graph symmetric
# proposal on a 4-state rational chart, lazy positive Markov matrix.
ngap=nflux=0
for _ in range(40):
 w=[Q(rng.randint(1,20),100) for j in range(4)];z=sum(w);w=[u/z for u in w]
 P=[[Q(0) for j in range(4)] for i in range(4)]
 for i,j in product(range(4),repeat=2):
  if i!=j:P[i][j]=Q(1,8)*min(1,w[j]/w[i])
 for i in range(4):P[i][i]=1-sum(P[i])
 for i,j in product(range(4),repeat=2):
  assert w[i]*P[i][j]==w[j]*P[j][i]
  if i!=j:assert w[i]*P[i][j]==Q(1,8)*min(w[i],w[j])
  nflux+=1
 f=[rng.randint(-10,10) for _ in w]
 mf=sum(x*y for x,y in zip(w,f)); var=sum(w[i]*(f[i]-mf)**2 for i in range(4))
 E=sum(w[i]*Q(1,2)*P[i][j]*(f[i]-f[j])**2 for i,j in product(range(4),repeat=2))
 assert E==sum(w[i]*f[i]*(f[i]-sum(P[i][j]*f[j] for j in range(4))) for i in range(4))
 assert E>=Q(1,8)*var # complete independent proposal min(w_i,w_j) >= w_i*w_j
 for n in (1,2,3,8,32):
  val=[Q(rng.randrange(101),100) for _ in range(n)]
  p=Q(1)
  for t in val:p*=t
  assert p<=min(val);ngap+=1
print("PASS",len(pins),"immutable pins;",nlinear,"actual staple-linearity checks;",nframe,"frozen perpendicular frame checks;",nchange,"adjoint trace-change certificates;",nrank,"native endpoint/Gram rank checks;",nflux,"finite MH flux checks;",ngap,"tensor gap factors.")
