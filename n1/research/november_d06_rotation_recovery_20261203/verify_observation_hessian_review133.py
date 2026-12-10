"""Independent finite algebra guards for R133's all-field gauge Hessian.

Integer realification of the native AP Wilson derivative; exact weighted
quadratic trace and layer conjugation; rational S^3 observation Hessian
and cap second fundamental form. No claim to verify Neumann PDE,
conditional Gibbs mixing, or the physical continuum limit by fixtures.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
import sympy as s
here=Path(__file__).resolve().parent
pins={
 'form_score129.md':('r129_research','7f630b3ed6b99ca34f00316c66350e5af64b871c'),
 'root_score129.md':('r129_research','52d5817e9d57e2a55b3b2a624fe75e8d13f90136'),
 'soft_fisher132.md':('r132_research','ef585ed6870a3008441a9dbddedc8f13250d67b9'),
 'soft_coherent_shift132.md':('r132_research','71fafcafa0c4f2c379ba549f4ad796552355ec0f'),
 'actual_noise_localization.md':('d06_r85','5bfded6d3b6d93a0eddba199b4398323e53ac015'),
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
}
def blob(f):
 b=f.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 assert any(f.is_file() and blob(f)==pin for f in (here/name,here.parent/folder/name)),name
rng=Random(133129)
def qm(a,b):
 w,x,y,z=a;v,X,Y,Z=b
 return (w*v-x*X-y*Y-z*Z,w*X+x*v+y*Z-z*Y,w*Y-x*Z+y*v+z*X,w*Z+x*Y-y*X+z*v)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
bas=[tuple(int(i==j) for i in range(4)) for j in (1,2,3)]
pool=[(1,0,0,0),*bas,*(tuple(F(sg,2) for sg in ss) for ss in product((-1,1),repeat=4))]
def adj(q):
 return s.Matrix([[qm(qm(q,a),qi(q))[j+1] for a in bas] for j in range(3)])
def cross(a):
 x,y,z=a;return s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
def eq(A,B):return A==B
I2=s.eye(2);X=s.Matrix([[0,1],[1,0]]);Y=s.Matrix([[0,-s.I],[s.I,0]]);Z=s.diag(1,-1)
gamma=[s.kronecker_product(X,I2),s.kronecker_product(Y,I2),
       s.kronecker_product(Z,X),s.kronecker_product(Z,Y)]
g5=gamma[0]*gamma[1]*gamma[2]*gamma[3]
assert g5.H*g5==s.eye(4)
def realify(M):
 R=s.re(M);I=s.im(M)
 return R.row_join(-I).col_join(I.row_join(R))
# All four original Clifford projectors in both AP orientations.
# For a positive stored link whose covariant hop uses R=Ad(U), Dscale=4D
# has forward derivative -2*AP*(I-gamma) ⊗ (2[a]_cross R),
# reverse derivative -2*AP*(I+gamma) ⊗ transpose.
nedge=0
for mu,ap,case in product(range(4),(-1,1),range(8)):
 R=adj(rng.choice(pool));assert R.T*R==s.eye(3)
 a=s.Matrix([rng.randrange(-2,3) for _ in range(3)]);a2=(a.T*a)[0];A=2*cross(a)
 assert A*A==4*(a*a.T-a2*s.eye(3))
 R1=A*R
 b=R.T*a
 for orient in (1,-1):
  P=s.eye(4)-orient*gamma[mu];assert P.H==P and P*P==2*P
  Rp=R1 if orient==1 else R1.T
  d1=-2*ap*s.kronecker_product(P,Rp)
  J=s.kronecker_product(g5,s.eye(3))*d1
  # Exact native block bound: its deficiency is a sum of two PSD
  # tensor products; coefficient 64 comes from the x4 Wilson scaling.
  bb=b if orient==1 else a
  deficiency=64*a2*s.eye(12)-J.H*J
  assert deficiency==32*a2*s.kronecker_product(2*s.eye(4)-P,s.eye(3))+32*s.kronecker_product(P,bb*bb.T)
  assert (2*s.eye(4)-P)**2==2*(2*s.eye(4)-P)
  assert deficiency.H==deficiency
  nedge+=1
 # Reverse block is the conjugate after multiplying by gamma5.
 Jf=-2*ap*s.kronecker_product(g5*(s.eye(4)-gamma[mu]),R1)
 Jr=-2*ap*s.kronecker_product(g5*(s.eye(4)+gamma[mu]),R1.T)
 assert Jr==Jf.H
# A realification sample showing the sparse row-degree argument really
# controls simultaneous stencil contributions. Four incoming/outgoing
# link pairs; use actual noncommuting native blocks, no independent rows
# assumption or dropping cross terms. Row-degree Cauchy inequality exact.
nrows=0
for _ in range(40):
 vectors=[];weights=[]
 for mu in range(4):
  for sg in (1,-1):
   a=s.Matrix([rng.randrange(-2,3) for _ in range(3)])
   R=adj(rng.choice(pool));r1=2*cross(a)*R
   if sg==-1:r1=r1.T
   J=-2*rng.choice((-1,1))*s.kronecker_product(g5*(s.eye(4)-sg*gamma[mu]),r1)
   v=s.Matrix([rng.randrange(-2,3)+s.I*rng.randrange(-2,3) for _ in range(12)])
   z=J*v
   assert (z.H*z)[0].expand()<=64*(a.T*a)[0]*(v.H*v)[0].expand()
   vectors.append(z);weights.append((a.T*a)[0]*(v.H*v)[0].expand())
 z=sum(vectors,s.zeros(12,1))
 assert (z.H*z)[0].expand()<=512*sum(weights)
 nrows+=1
# Independent noncommuting H and A weighted trace (rational A^(-1/2))
# with a genuinely off-diagonal selfadjoint J. Compare to incidence
# weighted local diagonal; no commutation with the covariant A is used.
ntrace=0
for _ in range(32):
 U=s.Matrix([[s.Rational(3,5),s.Rational(4,5),0],[-s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])
 Ar=U*s.diag(*[s.Rational(rng.randrange(1,11),5) for j in range(3)])*U.T
 A=Ar**2;H=s.diag(-s.Rational(1,3),0,s.Rational(2,3))
 eps=s.Rational(1,rng.randrange(2,10));w=s.diag(*[1/(abs(H[i,i])+eps) for i in range(3)])
 B=Ar*w*Ar;K=max(sum(abs(B[i,j]) for j in range(3)) for i in range(3))
 # exact nearest-neighbor chain
 a,b=[rng.randrange(-3,4) for j in range(2)]
 J=s.Matrix([[0,a,0],[a,0,b],[0,b,0]])
 D=2*s.diag(a*a,a*a+b*b,b*b)
 # Exact PSD certificate D−J² = sum rank-one outer products,
 # namely endpoints vector (a,0,-b) and diagonal nonnegative at center.
 v=s.Matrix([a,0,-b]);assert D-J**2==v*v.T+s.diag(0,a*a+b*b,0)
 S=Ar.inv()*J*Ar.inv();assert S==S.T
 hs=lambda T:s.trace(T.T*T)
 lhs=s.trace(w*J*w*J)
 assert lhs==s.trace(B*S*B*S)>=0
 assert lhs<=hs(B*S)<=K*K*hs(S)
 assert hs(S)<=s.trace(A.inv()**2*J**2)<=s.trace(A.inv()**2*D)
 ntrace+=1
# Layer block conjugation with exact nearest-layer decomposition.  Every
# subblock restriction has norm ≤ global K; unlike entrywise row Schur,
# disconnected blocks do not cause a factor equal to layer multiplicity.
nlayer=0
for sizes in ((2,1,3),(1,3,2,2),(3,2,1,2)):
 levels=sum(([j]*d for j,d in enumerate(sizes)),[])
 n=len(levels)
 for _ in range(12):
  H=s.zeros(n)
  for i,j in product(range(n),repeat=2):
   if i>j or abs(levels[i]-levels[j])>1:continue
   H[i,j]=H[j,i]=rng.randrange(-4,5)
  K=max(sum(abs(H[i,j]) for j in range(n)) for i in range(n))
  if K==0:continue
  plus=H.applyfunc(lambda z:z) # build the two orthogonal layer shifts
  plus=s.Matrix(n,n,lambda i,j:H[i,j] if levels[i]==levels[j]+1 else 0)
  minus=plus.T
  W=s.diag(*[s.Rational(3,2)**j for j in levels])
  defect=W*H*W.inv()-H
  assert defect==s.Rational(1,2)*plus-s.Rational(1,3)*minus
  # norm test on exact deterministic vectors; row/column norm upper
  # follows via the per-layer restrictions, independent of n.
  for _ in range(3):
   v=s.Matrix([rng.randrange(-3,4) for i in range(n)])
   norm=lambda x:(x.T*x)[0]
   assert norm(plus*v)<=K*K*norm(v)
   assert norm(minus*v)<=K*K*norm(v)
   assert 36*norm(defect*v)<=25*K*K*norm(v)
   # Add a factor-diagonal field Hessian and choose worst case lower
   # d−K−5K/6≥K for d=3K. This is just the finite energy guard.
   D=s.diag(*[(3+rng.randrange(0,2))*K for i in range(n)])
   assert (v.T*(D-W*H*W.inv())*v)[0]>=K*norm(v)
   nlayer+=1
# Rational S^3 cap fixture. Radius with c=cos r=4/5, s=sin r=3/5.
# Outward unit normal n=(c x-v)/sin r at cap point x; tangent b at
# boundary has x·b=v·b=0. Its normal differential is c/sin r * b.
# Gauge-coordinate geodesic acceleration x''=-|a|²x for a imaginary
# quaternion yields Hess(-j·x)[a,a]=(j·x)|a|² including each mixed
# direction after polarization.
ncap=0
def dot(a,b):return sum(x*y for x,y in zip(a,b))
for v in pool:
 for d0 in bas:
  d=qm(d0,v);x=tuple(F(4,5)*u+F(3,5)*w for u,w in zip(v,d));assert dot(x,x)==1 and dot(v,x)==F(4,5)
  outward=tuple((F(4,5)*u-w)/F(3,5) for u,w in zip(x,v));assert dot(outward,x)==0 and dot(outward,outward)==1
  for d1 in bas:
   if d1==d0:continue
   b=qm(d1,v);assert dot(x,b)==dot(v,b)==0
   dn=tuple(F(4,3)*z for z in b)
   assert dot(dn,b)==F(4,3)*dot(b,b)>=0
  for _ in range(4):
   a=(0,)+tuple(rng.randrange(-2,3) for j in range(3))
   dd=qm(a,qm(a,x));assert dd==tuple(-dot(a,a)*u for u in x)
   j=tuple(rng.randrange(-3,4) for k in range(4))
   assert -dot(j,dd)==dot(j,x)*dot(a,a)
   ncap+=1
print(f'PASS {len(pins)} actual source pins; {nedge} native AP Wilson derivative blocks and gamma5 adjunctions; {nrows} simultaneous degree-8 row inequalities; {ntrace} noncommuting weighted incidence trace fixtures; {nlayer} layer-energy guards; {ncap} rational cap/geodesic Hessians. Finite component checks only.')
