"""Exact finite checks of the new source-specific algebra, no continuum proof.
The rational ramp is an independent surrogate with the proved shape bounds;
the authored companion checks the actual angular mollifier/truncation.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as Q
from itertools import product
import sympy as s
from sympy.polys.matrices import DomainMatrix

here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
root=here.parents[2] if here.name=='november_d06_rotation_recovery_20261203' else here.parent
pins={
'compressed_gibbs_heatbath.md': '69cec95f49d52927e6a12e564e7cd27e2de68d43',
'actual_scalar_source_entropy.md': 'ef917c7b875f30f4472b435d31505faea48424c1',
'root_score129.md': '52d5817e9d57e2a55b3b2a624fe75e8d13f90136',
'form_score129.md': '7f630b3ed6b99ca34f00316c66350e5af64b871c',
'lift_score129.md': 'ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671',
'observation_hessian133.md': '3d25529a605e121e014d93266f109938d5c48ca5',
}
def blob(p):
 b=p.read_bytes(); return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for p,z in pins.items():
 paths=[here/p,here.parent/'r129_research'/p,here.parent/'r133_research'/p,here.parent/'r133_leads/replay_repo'/scope/p]
 assert any(x.is_file() and blob(x)==z for x in paths),p

# Exact actual directional Wilson AP block in spin Pauli representation.
# Q=adjoint rotation of rational unit quaternion on each stored forward link;
# Wilson W=(2I-T-T*)/2, kinetic gamma(T-T*)/2, gamma5 anticommutes gamma.
# The 2x2 spin block is an invariant directional fixture, not full 4d law.
def adj(q):
 w,x,y,z=q
 return s.Matrix([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
                  [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
                  [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]])
I=s.I; R=s.Rational
pool=[(1,0,0,0),(R(1,2),)*4,(R(3,5),R(4,5),0,0),(R(5,13),0,R(12,13),0)]
N=4; tt=s.zeros(3*N)
for j in range(N):
 jj=(j+1)%N
 tt[3*j:3*j+3,3*jj:3*jj+3]=(-1 if j==N-1 else 1)*adj(pool[j])
assert tt*tt.T==s.eye(3*N)
W=s.kronecker_product(s.eye(2),2*s.eye(3*N)-tt-tt.T)/2
K=s.kronecker_product(s.Matrix([[0,1],[1,0]]),tt-tt.T)/2
G5=s.kronecker_product(s.diag(1,-1),s.eye(3*N))
assert W*G5==G5*W and K*G5==-G5*K
# Mild inhomogeneity in physical onsite real mass. Exact shifted resolvent
# derivation checked without assuming D invertible at zero shift.
M=s.kronecker_product(s.eye(2),s.diag(*[R(-1-j%3,19) for j in range(3*N)]))
D=W+K+M; H=G5*D; assert H==H.T
nmat=0
for u,delta in [(R(1,7),R(3,7)),(R(1,5),R(2,5))]:
 B0=D+I*u*G5; Bplus=B0+delta*s.eye(6*N)
 dm=lambda A: DomainMatrix.from_Matrix(A).convert_to(s.QQ_I).to_dense()
 db0=dm(B0); dbp=dm(Bplus); di=dm(s.eye(6*N)); dc=s.QQ_I.convert(delta)
 G0=db0.inv(); Gp=dbp.inv(); RR=dm(H+I*u*s.eye(6*N)).inv()
 assert G0==RR*dm(G5)
 assert G0==Gp+(Gp*Gp).scalarmul(dc)+(Gp*G0*Gp).scalarmul(dc*dc)
 # Rational divided difference on actual Hermitian matrices can be used
 # for a general actual link/onsite selfadjoint direction; exact derivative
 # identity has ordered two factors and complex Hermitian part.
 assert dbp*Gp==di
 nmat+=3

# Exact shape guard for the smoothstep surrogate in one variable.  Bounds
# obtained by rational checks only; the text proves all s,t analytically.
def fg(x,u):
 y=abs(x)/u
 if y<=Q(1,4):chi=Q(0);cprime=Q(0)
 elif y>=1:chi=Q(1);cprime=Q(0)
 else:
  z=(y-Q(1,4))/Q(3,4); chi=3*z*z-2*z*z*z
  cprime=6*z*(1-z)*Q(4,3)/u * (1 if x>0 else -1)
 r=x/(x*x+u*u); rp=(u*u-x*x)/(x*x+u*u)**2
 f=chi/x if x else Q(0); fp=cprime/x-chi/(x*x) if x else Q(0)
 return f-r,fp-rp
ns=nd=0
for u in [Q(1,3),Q(1,7),Q(2,11)]:
 vals=[u*Q(i,9) for i in range(-36,37)]+[u*Q(j) for j in [-32,-16,-8,8,16,32]]
 def w(x):return 1/(abs(x)+u)
 def z(x):return u*u*w(x)**3
 for x in vals:
  g,gp=fg(x,u)
  assert abs(g)<=64*z(x) and abs(gp)<=128*u*u*w(x)**4
  ns+=2
 for x,y in product(vals,repeat=2):
  gx,gpx=fg(x,u); gy,_=fg(y,u)
  dd=gpx if x==y else (gx-gy)/(x-y)
  assert abs(dd)<=512*(z(x)*w(y)+w(x)*z(y))
  nd+=1

# Actual variational scalar optimization finite guards and both branches.
ne=0
for B,c,x in product([Q(1,5),Q(1),Q(3)], [Q(1,19),Q(2,9),Q(1)], [Q(j,13) for j in range(40)]):
 h=min(x/(2*B),c); p=h*x-B*h*h
 assert p>=min(x*x/(4*B),c*x/2)
 for j in range(10):
  th=c*Q(j,9); assert p>=th*x-B*th*th;ne+=1
print(f'PASS: {len(pins)} source pins, {nmat} actual AP directional complex matrix identities, {ns} correction bounds, {nd} divided differences, {ne} exact constrained entropy optimizer guards')
