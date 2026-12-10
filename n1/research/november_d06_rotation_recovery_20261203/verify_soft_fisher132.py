"""Exact finite parts of R132: native stencil derivative and Gram dual.

Finite small-degree diagnostics on the actual Wilson stencil, not a
simulation or proof of large-N source response/hierarchy.
"""
from fractions import Fraction as F
from itertools import product
from hashlib import sha1
from pathlib import Path
from random import Random
import numpy as np
from scipy.sparse import coo_matrix, diags

here=Path(__file__).resolve().parent
pins={
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
 'soft_response130.md':('r130_research','166c4df2f8e82e7e1467b40d68e73bdcf364ef2f'),
 'soft_strip_quotient131.md':('r131_research','ee6192af574ff36153a6149be9fdf55751875626'),
 'soft_stratified131.md':('r131_research','8bc1b281ea2124c2008916a222205a0f822f16e2')
}
def gitsha(b):return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 assert any(p.is_file() and gitsha(p.read_bytes())==pin
            for p in (here/name,here.parent/folder/name)),name

rng=Random(13242)
nface=nstencil=ngram=0
def qm(a,b):
 w,x,y,z=a;v,X,Y,Z=b
 return (w*v-x*X-y*Y-z*Z,w*X+x*v+y*Z-z*Y,w*Y-x*Z+y*v+z*X,w*Z+x*Y-y*X+z*v)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def n2(q):return sum(x*x for x in q)
unit=(1,0,0,0)
basis=[tuple(int(i==j) for i in range(4)) for j in range(1,4)]
pool=[unit,*basis, *(tuple(F(s,2) for s in v) for v in product((-1,1),repeat=4))]
assert all(n2(q)==1 for q in pool)
def scalar_adj(q):return [[qm(qm(q,a),inv(q))[i+1] for a in basis] for i in range(3)]
def matvec(A,x):return tuple(sum(a*b for a,b in zip(row,x)) for row in A)
def onface(U):
 # Four raw edges: 0->1,1->2,3->2,0->3. Last two read inversely.
 q=unit
 for e,u in enumerate(U):q=qm(q,u if e<2 else inv(u))
 return q[0]
def dface(U,e,a):
 # Partial derivative of the real trace along exp(t*a) U_e; if inverse
 # is read, its derivative is -U_e^-1 a, not a U_e^-1.
 out=[]
 for k,u in enumerate(U):
  if k!=e:out.append(u if k<2 else inv(u))
  elif k<2:out.append(qm(a,u))
  else:out.append(tuple(-x for x in qm(inv(u),a)))
 q=unit
 for u in out:q=qm(q,u)
 return q[0]
def grad(U,e):
 c=onface(U)
 return tuple(-F(8,3)*c*dface(U,e,a) for a in basis)
def lap_plaquette(U,e):
 # Δc=-3c since second derivative of exp(t*i) is -1; all stored link
 # occurrences unique. Chain rule for P=4/3(1-c²).
 c=onface(U)
 dc=[dface(U,e,a) for a in basis]
 assert sum(v*v for v in dc)==1-c*c
 return -F(8,3)*(sum(v*v for v in dc)-3*c*c)
ends=[(0,1),(1,2),(3,2),(0,3)]
for _ in range(256):
 U=[rng.choice(pool) for _ in range(4)]
 gs=[rng.choice(pool) for _ in range(4)]
 Ug=[qm(qm(gs[x],u),inv(gs[y])) for (x,y),u in zip(ends,U)]
 Uc=[tuple(s*v for v in u) for s,u in zip([rng.choice((-1,1)) for _ in U],U)]
 c=onface(U)
 assert onface(Ug)==c
 for e in range(4):
  assert grad(Ug,e)==matvec(scalar_adj(gs[ends[e][0]]),grad(U,e))
  assert grad(Uc,e)==grad(U,e)
  assert lap_plaquette(U,e)==F(8,3)*(4*c*c-1)
  assert lap_plaquette(Uc,e)==lap_plaquette(U,e)
  nface+=4

# Exact integer realification of the original 4D Wilson spin-color stencil.
# Dscale=4D at m=-1/4; the AP seam sign in each orientation retained.
I2=np.eye(2,dtype=np.complex128)
X=np.array(((0,1),(1,0)),dtype=np.complex128)
Y=np.array(((0,-1j),(1j,0)),dtype=np.complex128)
Z=np.diag((1,-1)).astype(np.complex128)
def realify(A):
 z=np.block([[A.real,-A.imag],[A.imag,A.real]])
 assert np.array_equal(z,z.astype(np.int64))
 return z.astype(np.int64)
gam=[realify(g) for g in (np.kron(X,I2),np.kron(Y,I2),np.kron(Z,X),np.kron(Z,Y))]
I=np.eye(8,dtype=np.int64)
for i,G in enumerate(gam):
 assert np.array_equal(G,G.T) and np.array_equal(G@G,I)
 assert np.trace(G)==0
 for sg in (-1,1):
  P=I+sg*G
  assert np.array_equal(P@P,2*P)
  assert int(np.sum(P*P))==16 # scaled rank-two complex projector
  nstencil+=1
shape=(4,3,3,3); sites=list(product(*(range(n) for n in shape)))
index={s:i for i,s in enumerate(sites)}; Ddim=24*len(sites)
def shift(x,mu):
 y=list(x);y[mu]=(y[mu]+1)%shape[mu];return tuple(y)
def cross(a):
 x,y,z=a;return np.array(((0,-z,y),(z,0,-x),(-y,x,0)),dtype=np.int64)
def adjint(q):
 A=scalar_adj(q)
 assert all(F(v).denominator==1 for row in A for v in row)
 return np.array(A,dtype=np.int64)
def frob2(A):return sum(int(v)**2 for v in A.ravel())
def assemble(Amats):
 rr=[];cc=[];vals=[]
 for i,j,A in Amats:
  xs,ys=np.nonzero(A)
  rr.extend((24*i+xs).tolist());cc.extend((24*j+ys).tolist())
  vals.extend(A[xs,ys].tolist())
 out=coo_matrix((np.array(vals,dtype=np.int64),(rr,cc)),shape=(Ddim,Ddim)).tocsr()
 out.eliminate_zeros()
 return out
def infnorm(A):return int(np.max(np.asarray(abs(A).sum(axis=1))))
def mult(A,B):
 # Absolute row norm product bounds each integer output AND every partial
 # row accumulation in a standard sparse product, far below int64.
 assert infnorm(A)*infnorm(B)<2**60
 return A@B
def dot_trace(A,B):
 assert infnorm(A)*infnorm(B)<2**60
 return sum(map(int,A.multiply(B.T).data))
def trace(A):return sum(map(int,A.diagonal()))
edges=[(x,i) for x in sites for i in range(4)]
for trial in range(4):
 U={e:rng.choice(pool) for e in edges}
 # Simultaneous arbitrary direction on many edges, deliberately including
 # seam links. Others frozen. Noncommuting adjoints / skew generators.
 active=set(rng.sample(edges,32)) | {((shape[0]-1,0,0,0),0),((0,shape[1]-1,0,0),1)}
 tangent={e:tuple(rng.randrange(-2,3) for _ in range(3)) for e in active}
 m0=[];m1=[];m2=[];squared=0;seams=0
 ordered=set()
 for e in edges:
  x,mu=e;y=shift(x,mu);i=index[x];j=index[y]
  assert (i,j) not in ordered and (j,i) not in ordered
  ordered.update(((i,j),(j,i)))
  ap=-1 if x[mu]==shape[mu]-1 else 1
  R=adjint(U[e]);assert np.array_equal(R.T@R,np.eye(3,dtype=np.int64))
  A=np.array(tangent.get(e,(0,0,0)),dtype=np.int64)
  a2=int(A@A);squared+=a2;K=2*cross(A)
  R1=K@R;R2=K@K@R
  # Exact Frobenius and trace-norm ingredient: K^2 negative symmetric,
  # eigenvalues are 0,-4|A|²,-4|A|² by the exact cross-product identity.
  assert frob2(R1)==8*a2
  assert np.array_equal(K@K,4*(np.outer(A,A)-a2*np.eye(3,dtype=np.int64)))
  assert -int(np.trace(K@K))==8*a2
  for M,target in ((R,m0),(R1,m1),(R2,m2)):
   forward=-2*ap*np.kron(I-gam[mu],M)
   reverse=-2*ap*np.kron(I+gam[mu],M.T)
   target.extend(((i,j,forward),(j,i,reverse)))
  if a2 and ap==-1:seams+=1
  nstencil+=4
 assert seams>=2
 D0=assemble(m0)+diags(np.full(Ddim,15,dtype=np.int64),dtype=np.int64,format='csr')
 D1=assemble(m1); D2=assemble(m2)
 # 32 S in physical complex norm, x16 from Dscale, x2 realification.
 assert sum(int(v)**2 for v in D1.data)==1024*squared
 assert all(int(v)%2==0 for v in D2.data)
 halfD2=D2.copy();halfD2.data//=2
 # Two independent exact jet constructions for the d=2 actual monotone
 # polynomial, after clearing denominator: 4 B² Q−Q².
 jets=[D0,D1,halfD2]
 Q=[]
 for j in range(3):
  terms=[mult(jets[k].T,jets[j-k]) for k in range(j+1)]
  Q.append(sum(terms[1:],terms[0]))
 Q0,Q1,Qcoef2=Q
 Qprime=mult(D1.T,D0)+mult(D0.T,D1)
 Qsecond=2*mult(D1.T,D1)+mult(D2.T,D0)+mult(D0.T,D2)
 assert (Qprime-Q1).nnz==0 and (Qsecond-2*Qcoef2).nnz==0
 Bsq=1024
 path_trace2=2*(4*Bsq*trace(Qcoef2)-sum(dot_trace(Q[k],Q[2-k]) for k in range(3)))
 polar_trace2=4*Bsq*trace(Qsecond)-2*dot_trace(Q0,Qsecond)-2*dot_trace(Qprime,Qprime)
 assert path_trace2==polar_trace2 and path_trace2!=0
 nstencil+=4

# Non-diagonal Gram dual, centering, and same-law vector error with true
# finite conditional distributions. This is an algebra fixture, not a
# purported finite physical gauge law.
for _ in range(128):
 p0=[rng.randrange(1,30) for n in range(11)]
 p=[F(q,sum(p0)) for q in p0]
 def E(x):return sum(v*q for v,q in zip(x,p))
 score=[]
 for j in range(9):
  ss=[F(rng.randrange(-5,8)) for q in p]
  mu=E(ss);score.append([t-mu for t in ss])
 h=[F(rng.randrange(-5,8)) for q in p]
 g=[F(rng.randrange(-5,8)) for q in p]
 G=[[E([a*b for a,b in zip(s,t)]) for t in score] for s in score]
 # Exact spectral norm upper by row sum, overlaps genuine, G not diagonal.
 K=max(sum(map(abs,row)) for row in G)
 assert K>0 and any(G[i][j] for i in range(9) for j in range(9) if i!=j)
 def pair(f):return [E([a*b for a,b in zip(f,s)]) for s in score]
 c=pair(h);d=pair(g)
 assert c==pair([v-E(h) for v in h])
 var=E([(v-E(h))**2 for v in h])
 assert sum(v*v for v in c)<=K*var
 assert sum((v-w)**2 for v,w in zip(c,d))<=K*E([(v-w)**2 for v,w in zip(h,g)])
 ngram+=3

print('PASS six immutable inputs;',
      nface,'exact gauge/center/face-gradient diagnostics;',
      nstencil,'native AP stencil/adjoint geodesic derivative and trace-jet checks;',
      ngram,'non-diagonal conditional Gram/centering/error checks.')
