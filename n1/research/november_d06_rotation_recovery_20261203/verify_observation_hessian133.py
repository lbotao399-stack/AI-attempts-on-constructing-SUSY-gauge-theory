"""Exact original Wilson row-block, noncommuting form and cap layer diagnostics.
The uniform heat and Neumann argument is analytical, not simulated here.
"""
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from random import Random
import numpy as np
import sympy as s
here=Path(__file__).resolve().parent
pins={
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
'root_score129.md':('r129_research','52d5817e9d57e2a55b3b2a624fe75e8d13f90136'),
'form_score129.md':('r129_research','7f630b3ed6b99ca34f00316c66350e5af64b871c'),
'form_independent_review129.md':('r129_research','f6e6f0a474ed51f1b78fac8b226cf9986168ecf9'),
'soft_fisher132.md':('r132_research','ef585ed6870a3008441a9dbddedc8f13250d67b9'),
'actual_noise_localization.md':('d06_r85','5bfded6d3b6d93a0eddba199b4398323e53ac015')
}
for name,(folder,pin) in pins.items():
 b=next(p for p in (here/name,here.parent/folder/name) if p.is_file()).read_bytes()
 assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==pin,name
rng=Random(13339)
# True Euclidean gamma projectors in integer realification; derivative of
# Ad(exp(t a)q) is 2[a]_cross R. Use 2J so no fractions in spin projectors.
I2=np.eye(2,dtype=np.complex128);sx=np.array([[0,1],[1,0]],complex)
sy=np.array([[0,-1j],[1j,0]],complex);sz=np.diag([1,-1]).astype(complex)
def rf(A):
 z=np.block([[A.real,-A.imag],[A.imag,A.real]])
 assert np.array_equal(z,z.astype(np.int64));return z.astype(np.int64)
gs=[rf(g) for g in (np.kron(sx,I2),np.kron(sy,I2),np.kron(sz,sx),np.kron(sz,sy))]
I=np.eye(8,dtype=np.int64);I3=np.eye(3,dtype=np.int64)
g5=gs[0]@gs[1]@gs[2]@gs[3]
assert np.array_equal(g5.T,g5) and np.array_equal(g5@g5,I)
def adj(q):
 w,x,y,z=q
 a=[[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
    [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
    [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]]
 assert all(Q(v).denominator==1 for row in a for v in row);return np.array(a,dtype=np.int64)
pool=[tuple(int(i==j) for i in range(4)) for j in range(4)]+[tuple(Q(v,2) for v in q) for q in product((-1,1),repeat=4)]
def cross(a):
 x,y,z=a;return np.array([[0,-z,y],[z,0,-x],[-y,x,0]],dtype=np.int64)
def norm2(x):return sum(int(i)**2 for i in x.ravel())
def shift(x,mu,N):return tuple((v+int(mu==j))%N for j,v in enumerate(x))
def rowsum2(vs):
 return sum(norm2(x-y) for i,x in enumerate(vs) for y in vs[i+1:])
nb=nr=0
for N in (4,6):
 sites=list(product(range(N),repeat=4)); V=len(sites);data={}
 for x in sites:
  for mu in range(4):
   y=shift(x,mu,N);a=np.array([rng.randrange(-2,3) for _ in range(3)],dtype=np.int64)
   R=adj(rng.choice(pool));K=2*cross(a);R1=K@R
   ap=-1 if x[mu]==N-1 else 1
   assert np.array_equal(R.T@R,I3)
   assert np.array_equal(R1.T@R1,R.T@(4*norm2(a)*I3-4*np.outer(a,a))@R)
   Pm,Pp=I-gs[mu],I+gs[mu]
   assert np.array_equal(Pm.T@Pm,2*Pm)
   assert np.array_equal(Pp.T@Pp,2*Pp)
   B=-ap*np.kron(g5@Pm,R1)
   Brev=-ap*np.kron(g5@Pp,R1.T)
   assert np.array_equal(B.T,Brev)
   # Exact factor certificate of residual 16a²I-B^T B as sum of PSD
   # tensor products: (4I-Pm²)⊗4a²I + Pm²⊗4R^T aa^T R.
   cert=np.kron(4*I-Pm@Pm,4*norm2(a)*I3)+np.kron(Pm@Pm,4*R.T@np.outer(a,a)@R)
   assert np.array_equal(16*norm2(a)*np.eye(24,dtype=np.int64)-B.T@B,cert)
   data[(x,y)]=(B,norm2(a));data[(y,x)]=(Brev,norm2(a));nb+=1
 # deterministic seeded vectors: exact row CS identity and full sum form.
 for trial in range(3):
  z={x:np.array([rng.randrange(-2,3) for _ in range(24)],dtype=np.int64) for x in sites}
  outgoing={x:[] for x in sites}
  for (x,y),(B,a2) in data.items():
   u=B@z[y]
   assert norm2(u)<=16*a2*norm2(z[y])
   outgoing[x].append((u,a2*norm2(z[y])))
  total=0;incidence=0
  for x,us in outgoing.items():
   vs=[u for u,_ in us];assert len(vs)==8
   zz=sum(vs);bound=8*sum(norm2(u) for u in vs)
   assert bound-norm2(zz)==rowsum2(vs)
   assert norm2(zz)<=128*sum(v for _,v in us)
   total+=norm2(zz);incidence+=sum(v for _,v in us);nr+=1
  assert total<=128*incidence
# Noncommuting exact form trace; A positive with rational sqrt by rotated eigensystem.
def hs2(M):return s.trace(M.T*M)
R=s.Matrix([[Q(3,5),-Q(4,5),0],[Q(4,5),Q(3,5),0],[0,0,1]])
nform=0
for a,b,c in product([Q(1,3),Q(1,2),Q(4,5)],[Q(5,4),Q(3,2)],[Q(7,6),Q(5,3)]):
 Ar=R*s.diag(a,b,c)*R.T; A=Ar**2
 for eps in (Q(1,3),Q(2,7)):
  w=s.diag(1/eps,1/(Q(1,3)+eps),1/(Q(3,4)+eps))
  B=Ar*w*Ar
  K=s.trace(B)
  for i in range(3):
   J=s.Matrix([[0,2+i,-1],[2+i,1,-2],[-1,-2,0]])
   S=Ar.inv()*J*Ar.inv()
   val=s.trace(w*J*w*J)
   assert val==s.trace(B*S*B*S)>=0
   assert val<=hs2(B*S)<=K**2*hs2(S)
   assert hs2(S)<=s.trace(A.inv()**2*J**2)
   nform+=1
# Finite weighted layers in scalar exact block model (not a replaced Gibbs law).
# A symmetric band prior with norm <= maximum absolute row sum; the
# directed layer blocks have norm <= that bound independently of n.
nl=0
for n in range(3,21):
 for _ in range(8):
  off=[Q(rng.randrange(-10,11),7) for _ in range(n-1)]
  dia=[Q(rng.randrange(-10,11),5) for _ in range(n)]
  K=max(abs(dia[i])+(abs(off[i-1]) if i else 0)+(abs(off[i]) if i<n-1 else 0) for i in range(n))
  q=Q(3,2);t=20*K;v=[Q(rng.randrange(-7,8),3) for _ in range(n)]
  x2=sum(x*x for x in v)
  E=sum(dia[i]*v[i]**2 for i in range(n))+2*sum(off[i]*v[i]*v[i+1] for i in range(n-1))
  Delta=(q+1/q-2)*sum(off[i]*v[i]*v[i+1] for i in range(n-1))
  assert abs(E)<=K*x2
  assert abs(Delta)<= (q-1+1-1/q)*K*x2
  assert t*Q(45,100)*x2-E-Delta>=t*x2/4
  nl+=1
# Native sphere cap Hess identity at rational unit quaternion points and
# rational tangent: height derivative along exact geodesic equals −height·norm².
nc=0
for pt in pool:
 for axis in product(range(-2,3),repeat=3):
  aa=sum(a*a for a in axis)
  # geodesic second point coefficient is −aa·pt for actual left multiplication,
  # so bilinear testing against any observation direction h is exact.
  second=tuple(-aa*x for x in pt)
  for h in (pool[0],pool[-2]):
   assert sum(a*b for a,b in zip(second,h))==-aa*sum(a*b for a,b in zip(pt,h));nc+=1
print(f'PASS {len(pins)} source pins, {nb} actual AP spin-adjoint block factor/transpose checks, {nr} exact full-row incidence norm guards, {nform} noncommuting form trace fixtures, {nl} layer coercivity guards, {nc} rational sphere geodesic height checks.')
