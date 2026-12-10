"""Exact finite source-interface diagnostics; not an all-depth RG replay.
Uses native one-direction Wilson hopping blocks (fixed even AP period),
rectangular true Gram windows, and realification of complex determinants.
Pass --upstream /path/to/pinned/QCD for all five external source pins.
"""
from pathlib import Path
from hashlib import sha1
from random import Random
from itertools import product
from fractions import Fraction as F
import argparse
import sympy as s
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser();parser.add_argument('--upstream',type=Path)
arg=parser.parse_args()
pins={
'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
'lift_score129.md':('r129_research','ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671'),
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43')}
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,sha) in pins.items():
 assert any(p.is_file() and blob(p)==sha for p in (here/name,here.parent/folder/name)),name
up={
'proof/YM/AnalyticBridge/RELATIVE_LOGDET_TRACE/Walls.lean':'a038db09c1acc7a89020d244e1c4211d05346726',
'proof/YM/AnalyticBridge/RELATIVE_LOGDET_TRACE/Series.lean':'c8685f11c286b82fca75a4ed6041daae4240d57d',
'proof/YM/AnalyticBridge/RELATIVE_LOGDET_TRACE/Alphabet.lean':'ac5e66ca8081a51c4a1f4ad8db9c6dac150e2d74',
'proof/YM/AnalyticBridge/RELATIVE_LOGDET_TRACE/Resolvent.lean':'5d4fca74a6e1d6918d5d9f7458c36f1782937f06',
'proof/YM/Push/FREE_RESOLVENT/Inverse.lean':'64ce38e6ef10a1e2a6543044bb980a2ff7544389'}
if arg.upstream:
 for p,h in up.items(): assert blob(arg.upstream/p)==h,p
 else_msg=f'{len(up)} actual upstream full file pins'
else:else_msg='upstream pins named but not replayed without --upstream'
Q=s.Rational;rng=Random(13352)
def adj(q):
 w,x,y,z=q
 return s.Matrix([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
                  [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
                  [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]])
pool=[(1,0,0,0),(0,1,0,0),(Q(1,2),)*4,
      (Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0)]
def schur(A,weights=None):
 if weights is None:weights=s.ones(A.rows,A.cols)
 C=A.multiply_elementwise(weights)
 return max([sum(abs(C[i,j]) for j in range(C.cols)) for i in range(C.rows)]
            +[sum(abs(C[i,j]) for i in range(C.rows)) for j in range(C.cols)])
def d(x,y,N):return min((x-y)%N,(y-x)%N)
nrect=nass=njets=npos=0
# Directional Wilson spin P± blocks with full adjoint colors; representative
# spin pair suffices for this directional fixture. Time AP sign retained.
N=4;dim=6*N;sites=[i//6 for i in range(dim)]
pts=s.eye(dim)
for trial in range(3):
 D=s.zeros(dim)
 for x in range(N):
  R=adj(pool[(x+trial)%len(pool)]);sg=-1 if x==N-1 else 1
  y=(x+1)%N
  # spin plus takes forward, spin minus backward, D scaled unambiguously.
  D[6*x:6*x+3,6*y:6*y+3]=-sg*R
  D[6*y+3:6*y+6,6*x+3:6*x+6]=-sg*R.T
 m=Q(5+trial,1)
 D+=m*pts
 A=D.T*D
 assert A==A.T
 G=A.inv()
 for radius in (0,1,2):
  for u in (Q(0),Q(3,5)):
   Pi=s.zeros(dim)
   AU=A+u*pts
   for ox in range(N):
    W=[i for i,x in enumerate(sites) if d(x,ox,N)<=radius]
    R=D[:,W]
    AW=R.T*R
    assert AW==A.extract(W,W)
    if radius==0: assert AW!=D.extract(W,W).T*D.extract(W,W)
    Iw=s.eye(len(W))
    RR=(AW+u*Iw).inv()
    # Actual root distance weight on full rows, including far rows.
    M=s.diag(*(Q(9,8)**d(x,ox,N) for x in sites))
    MW=M.extract(W,W); Mi=M.inv(); MW_i=MW.inv()
    Dp=M*R*MW_i;Dm=Mi*R*MW
    assert Dm.T*Dp==MW*AW*MW_i
    assert (Dm.T*Dp+u*Iw)*MW*RR*MW_i==Iw
    J=R.T*(Dp-R)+(Dm-R).T*R+(Dm-R).T*(Dp-R)
    assert Dm.T*Dp-AW==J
    js=[j for j,x in enumerate(sites) if x==ox]
    for j in js:
     assert j in W
     for i in W:Pi[i,j]=RR[W.index(i),W.index(j)]
    nrect+=1
   E=AU*Pi-pts;G_u=AU.inv()
   assert Pi-G_u==G_u*E
   for i,j in product(range(dim),repeat=2):
    if d(sites[i],sites[j],N)<=radius:assert E[i,j]==0
   assert (Pi.T+Pi)/2-G_u==(G_u*E+(G_u*E).T)/2
   C=(Pi+Pi.T)/2
   # S=A*clouded−I at u=0; positive if assembled error satisfies actual guard.
   if u==0:
    assert A*C-pts==A*(C-G)
    err=schur(C-G);LB=1/schur(A)
    if err<LB:
     # exact Hermitian positivity by leading principal minor test
     assert all(C[:k,:k].det()>0 for k in range(1,dim+1));npos+=1
   nass+=1
 # Held real mass direction: exact first and second log determinant trace
 # identities, including nonconstant site weights, without assuming D normal.
 h=s.diag(*(Q(rng.randrange(-2,3),5) for _ in range(dim)))
 Ap=D.T*h+h*D;App=2*h*h
 Di=D.inv()
 assert s.trace(G*Ap)==2*s.trace(Di*h)
 assert s.trace(G*App-G*Ap*G*Ap)==-2*s.trace(Di*h*Di*h)
 njets+=2
# True complex Gram realification determinant in exact real arithmetic.
nreal=0
for k in range(1,5):
 D=s.Matrix(k,k,lambda i,j: (6 if i==j else 0)+rng.randrange(-2,3)+s.I*rng.randrange(-2,3))
 A=D.conjugate().T*D
 Re=A.applyfunc(s.re);Im=A.applyfunc(s.im)
 Ar=Re.row_join(-Im).col_join(Im.row_join(Re))
 assert Ar==Ar.T
 da=s.simplify(A.det());assert s.simplify(Ar.det()-da**2)==0 and da>0
 nreal+=1
# Exact coupon aggregation and inverse relative bracket guards.
nq=0
for g,k in product((Q(1,5),Q(1,11),Q(1,31)),(1,2,4,8)):
 gam=g/(16*k);x=k*gam/g
 assert 2*x+x*x<Q(1,2)
 for u in (Q(0),Q(1,7),Q(5,2)):
  assert 1/(g*g+u)<=1/(g*g)/(1+u);nq+=1
print(f'PASS {len(pins)} original held-lift pins, {else_msg}; {nrect} exact rectangular windows/tilts, {nass} actual assembled columns/defects, {npos} positive-clouded guarded fixtures, {njets} native held-mass trace derivatives, {nreal} realification determinant checks, {nq} coupon arithmetic guards.')
