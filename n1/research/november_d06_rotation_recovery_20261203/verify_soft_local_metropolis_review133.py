"""Independent finite regression for R133 local kernel; not an analytical
vMF, Neumann, or actual collective-source gap proof."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from random import Random
import numpy as np
from scipy.sparse import coo_matrix

here=Path(__file__).resolve().parent
pins={
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'actual_point_to_set_entropy.md':('d06_r88','1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4'),
 'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
 'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
 'soft_strip_quotient131.md':('r131_research','ee6192af574ff36153a6149be9fdf55751875626'),
 'soft_fisher132.md':('r132_research','ef585ed6870a3008441a9dbddedc8f13250d67b9'),
 'soft_coherent_shift132.md':('r132_research','71fafcafa0c4f2c379ba549f4ad796552355ec0f')}
def blob(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for n,(d,h) in pins.items():
 assert any(p.is_file() and blob(p.read_bytes())==h for p in (here/n,here.parent/d/n)),n

rng=Random(13379)
def qm(a,b):
 w,x,y,z=a;v,X,Y,Z=b
 return (w*v-x*X-y*Y-z*Z,w*X+x*v+y*Z-z*Y,w*Y-x*Z+y*v+z*X,w*Z+x*Y-y*X+z*v)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):
 x,y,z=a;X,Y,Z=b
 return (y*Z-z*Y,z*X-x*Z,x*Y-y*X)
basis=[tuple(int(i==j) for i in range(4)) for j in range(4)]
pool=basis+ [tuple(F(v,2) for v in q) for q in product((-1,1),repeat=4)]
assert all(dot(q,q)==1 for q in pool)
def ad(q):
 return [[qm(qm(q,a),qi(q))[i+1] for a in basis[1:]] for i in range(3)]
def ap(q,v):
 z=qm(qm(q,(0,*v)),qi(q));assert z[0]==0
 return z[1:]
def axis(q):
 # A skew SO(3) part is proportional to q0 * q_im, exactly.
 R=ad(q)
 s=(R[2][1]-R[1][2],R[0][2]-R[2][0],R[1][0]-R[0][1])
 assert s==tuple(4*q[0]*v for v in q[1:])
 return s
nframe=0
for _ in range(300):
 q,p,g=[rng.choice(pool) for i in range(3)]
 a,b=axis(q),axis(p)
 assert axis(tuple(-v for v in q))==a
 A,B=axis(qm(qm(g,q),qi(g))),axis(qm(qm(g,p),qi(g)))
 assert A==ap(g,a) and B==ap(g,b)
 if dot(a,a) and dot(cross(a,b),cross(a,b)):
  # Gram-Schmidt directions before positive lengths; no reciprocal
  # amplifies proposal angle after normalizing.
  h=tuple(dot(a,a)*y-dot(a,b)*x for x,y in zip(a,b))
  H=tuple(dot(A,A)*y-dot(A,B)*x for x,y in zip(A,B))
  assert H==ap(g,h)
  assert dot(a,h)==0 and dot(H,A)==0
  assert cross(A,H)==ap(g,cross(a,h))
  assert dot(h,h)==dot(H,H)>0
  nframe+=1
# R131 exact midpoint geometry including both parities and dangling links.
ngeom=nwhisker=0
for N in (4,6):
 def add(x,i,s=1):return tuple((v+s*(j==i))%N for j,v in enumerate(x))
 def step(x,i,d):
  y=add(x,i,d)
  return ((x,i) if d==1 else (y,i)),y
 def face(x,i,j,a=1,b=1):
  edges=[];v=x
  for k,d in [(i,a),(j,b),(i,-a),(j,-b)]:
   e,v=step(v,k,d);edges.append(e)
  assert v==x and len(set(edges))==4
  return set(edges)
 vs=list(product(range(N),repeat=4));tau=3
 def layer(e):return (2*e[0][3]+int(e[1]==3))%(2*N)
 all_e={(x,i) for x in vs for i in range(4)}
 for start in (0,1,2,2*N-1):
  for D in (2,3,4,5):
   labels={(start+j)%(2*N) for j in range(D)}
   B={e for e in all_e if layer(e) in labels}
   deg={}
   complete=set()
   for e in B:
    x,i=e
    for y in (x,add(x,i)):
     deg[y]=deg.get(y,0)+1
    for j in range(4):
     if i==j:continue
     for a in (-1,1):
      for b in (-1,1):
       p=face(x,i,j,a,b)
       if p<=B:complete|=p
   for e in B:
    x,i=e
    if e not in complete:
     assert i==tau and min(deg[x],deg[add(x,i)])==1
     nwhisker+=1
     continue
    j,k=[d for d in range(3) if d!=i][:2]
    P=face(x,j,k,1,1);Q=face(x,j,k,-1,-1)
    assert P<=B and Q<=B and e not in P|Q and P.isdisjoint(Q)
    ngeom+=1
# Literal full original Wilson AP finite stencil, integer-realified.
# Four spacetime axes and N=4, actual 4D Dirac gamma basis,
# all four AP seams retained.
I2=np.eye(2,dtype=complex);X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]],complex);Z=np.diag([1,-1]).astype(complex)
def realify(a):
 b=np.block([[a.real,-a.imag],[a.imag,a.real]])
 assert np.array_equal(b,b.astype(np.int64))
 return b.astype(np.int64)
gs=[realify(g) for g in (np.kron(X,I2),np.kron(Y,I2),np.kron(Z,X),np.kron(Z,Y))]
I=np.eye(8,dtype=np.int64);I24=np.eye(24,dtype=np.int64)
N=4;vs=list(product(range(N),repeat=4));idx={x:i for i,x in enumerate(vs)};M=24*len(vs)
def add(x,i):return tuple((v+int(i==j))%N for j,v in enumerate(x))
def adjint(q):
 a=ad(q);assert all(F(v).denominator==1 for row in a for v in row)
 return np.array(a,dtype=np.int64)
fields={(x,i):rng.choice(pool) for x in vs for i in range(4)}
def assemble(blocks):
 rr=[];cc=[];vv=[]
 for x,y,B in blocks:
  i,j=np.nonzero(B)
  rr.extend((24*idx[x]+i).tolist());cc.extend((24*idx[y]+j).tolist())
  vv.extend(B[i,j].tolist())
 s=coo_matrix((np.array(vv,dtype=np.int64),(rr,cc)),shape=(M,M)).tocsr()
 s.eliminate_zeros();return s
def hop(e,q):
 x,i=e;y=add(x,i); ap=-1 if x[i]==N-1 else 1;R=adjint(q)
 # 2D at m=0: block -(I±gamma_i) times unitary spin/color transport.
 return ((x,y,-ap*np.kron(I-gs[i],R)),(y,x,-ap*np.kron(I+gs[i],R.T)))
def infnorm(a):return int(np.max(np.asarray(abs(a).sum(axis=1))))
def exact_rank(a):
 A=[[F(int(v)) for v in row] for row in a]
 n=len(A);m=len(A[0]);r=0
 for j in range(m):
  q=next((i for i in range(r,n) if A[i][j]),None)
  if q is None:continue
  A[r],A[q]=A[q],A[r]
  for i in range(r+1,n):
   if A[i][j]:
    t=A[i][j]/A[r][j]
    for k in range(j,m):A[i][k]-=t*A[r][k]
  r+=1
  if r==n:break
 return r
def same(a,b):
 c=(a-b).tocsr();c.eliminate_zeros();assert c.nnz==0
D0=assemble([(x,x,8*I24) for x in vs]+[b for e,q in fields.items() for b in hop(e,q)])
nrank=0
for i in range(4):
 for seam in (False,True):
  x=tuple(N-1 if seam and i==j else 0 for j in range(4));e=(x,i);y=add(x,i)
  U=fields[e];V=next(q for q in pool if ad(q)!=ad(U))
  delta=assemble(list(hop(e,V))+[(a,b,-Q) for a,b,Q in hop(e,U)])
  D1=D0+delta
  ix=[24*idx[v]+r for v in (x,y) for r in range(24)]
  rows,cols=delta.nonzero()
  assert set(rows)<=set(ix) and set(cols)<=set(ix)
  # Sharpening: relative SO3 rotations always have a fixed axis,
  # and each native spin projector has rank 2 (complex).
  assert exact_rank(adjint(V)-adjint(U))<=2
  assert exact_rank(I-gs[i])==4 and exact_rank(I+gs[i])==4
  assert exact_rank(delta[ix,:][:,ix].toarray())<=16
  # Each doubled realification row space has complex dimension 12.
  R0=D0[ix,:];R1=D1[ix,:];P=delta[ix,:]
  assert infnorm(D1.T)*infnorm(D1)<2**60
  diff=D1.T@D1-D0.T@D0
  # Q difference is sum of two products each of rank ≤rank(P)≤16
  # real, hence total rank ≤32 real or 16 complex.
  same(diff,R1.T@P+P.T@R0)
  nrank+=1
# Finite rational semiconvex and MH analogy: measure factors [m,M], exact
# comparisons and conditional transition Dirichlet identity. This deliberately
# does not numerically estimate the actual spherical gap.
nvar=nmh=nprod=0
def matmul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def avg(p,v):return dot(p,v)
def var(p,v):return sum(p_i*(x-avg(p,v))**2 for p_i,x in zip(p,v))
def make_kernel(p,Q):
 n=len(p);P=[[F(0) for _ in p] for _ in p]
 for i in range(n):
  for j in range(n):
   if i!=j:
    assert Q[i][j]==Q[j][i]
    P[i][j]=Q[i][j]*min(1,p[j]/p[i])/2
  P[i][i]=1-sum(P[i])
 for i,j in product(range(n),repeat=2):
  assert p[i]*P[i][j]==p[j]*P[j][i]
  if i==j:assert P[i][i]>=F(1,2)
  assert P[i][j]>=0
 return P
def energy(p,P,v):return sum(p[i]*P[i][j]*(v[i]-v[j])**2 for i,j in product(range(len(p)),repeat=2))/2
for _ in range(100):
 n=4;raw=[F(rng.randrange(1,10)) for _ in range(n)];p0=[v/sum(raw) for v in raw]
 w=[F(rng.randrange(1,10),5) for _ in range(n)];B=max(w)/min(w)
 z=dot(p0,w);p=[a*b/z for a,b in zip(p0,w)]
 v=list(map(F,[rng.randrange(-8,9) for _ in range(n)]))
 # Exact Radon-Nikodym/variance factor with only one oscillation after normalizing.
 assert var(p,v)<=max(w)/z*var(p0,v)
 assert min(w)/z*var(p0,v)<=var(p,v)
 # The upper/lower constants have ratio exactly B, independent of Z.
 assert (max(w)/z)/(min(w)/z)==B
 nvar+=1
 Qm=[[F(1,n) for _ in p] for _ in p];P=make_kernel(p,Qm)
 # exact Dirichlet form and rejection/laziness bookkeeping.
 k=energy(p,P,v)
 assert k==dot(p,[v[i]*(v[i]-sum(P[i][j]*v[j] for j in range(n))) for i in range(n)])
 assert k<=var(p,v)
 lb=min(p)/max(p)
 assert k >= lb*sum(p[i]*Qm[i][j]*(v[i]-v[j])**2 for i,j in product(range(n),repeat=2))/4
 P0=make_kernel(p0,Qm)
 k0=energy(p0,P0,v)
 assert k>=min(w)/z*k0
 g0=(min(p0)/max(p0))/(2*n*max(p0))
 assert k0>=g0*var(p0,v)
 assert k>=g0/B*var(p,v)
 nmh+=1
 # Tensor product may be updated all at once without requiring every
 # coordinate accept. A product source has explicit Dirichlet eigen identity.
 f=[x-avg(p,v) for x in v]
 Pf=[sum(a*b for a,b in zip(row,f)) for row in P]
 for g in ([F(1)]*n, f):
  pg=[sum(a*b for a,b in zip(row,g)) for row in P]
  Vp=[f[i]*g[j] for i,j in product(range(n),repeat=2)]
  pp=[p[i]*p[j] for i,j in product(range(n),repeat=2)]
  upd=[Pf[i]*pg[j] for i,j in product(range(n),repeat=2)]
  assert avg(pp,Vp)==0
  E=dot(pp,[a*(a-b) for a,b in zip(Vp,upd)])
  assert E==var(p,f)*dot(p,[a*a for a in g])-dot(p,[a*b for a,b in zip(f,Pf)])*dot(p,[a*b for a,b in zip(g,pg)])
  # positivity and contraction of P implies energy bounded below by
  # first-factor energy times second-factor squared norm.
  assert E>=energy(p,P,f)*dot(p,[a*a for a in g])
  nprod+=1
print(f'PASS {len(pins)} immutable source pins, {nframe} center-blind equivariant frame guards, {ngeom} actual retained-edge/perpendicular-leaf checks and {nwhisker} whisker classifications, {nrank} actual AP Wilson endpoint-rank factor checks, {nvar} weighted-variance, {nmh} exact Metropolis and {nprod} tensor Dirichlet fixtures.')
