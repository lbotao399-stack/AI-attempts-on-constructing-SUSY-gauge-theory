"""Independent finite guards for a gap-matched scalar clipping and exact
imaginary resolvent identity on a native directional AP Wilson spin pair.
The angular Fourier approximation, analytic trace bound, posterior
Neumann argument and physical conclusion are not proved by these tests.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s

here=Path(__file__).resolve().parent
pins={
 'actual_scalar_source_entropy.md':('d06_r87','ef917c7b875f30f4472b435d31505faea48424c1'),
 'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
 'root_score129.md':('r129_research','52d5817e9d57e2a55b3b2a624fe75e8d13f90136'),
 'form_score129.md':('r129_research','7f630b3ed6b99ca34f00316c66350e5af64b871c'),
 'lift_score129.md':('r129_research','ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671'),
 'observation_hessian133.md':('r133_research','3d25529a605e121e014d93266f109938d5c48ca5'),
 'actual_noise_localization.md':('d06_r85','5bfded6d3b6d93a0eddba199b4398323e53ac015'),
 'soft_local_metropolis133.md':('r133_research','3b39bc2036915279c7445c176004fd62b2eca09a'),
 'soft_local_metropolis_review133.md':('r133_research','71f7e59d62115c84a04ce5b96ba039559bab16fc'),
}
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for name,(folder,pin) in pins.items():
 assert any(p.is_file() and blob(p)==pin for p in (here/name,here.parent/folder/name)),name

# An exact rational smoothstep variant in the same supported interval.
# Not the angular mollifier itself: these tests discriminate the two
# different resolvent weights, including opposite signs and diagonal DD.
def chi(s,u):
 z=abs(s)/u
 if z<=F(1,3):return F(0),F(0)
 if z>=F(2,3):return F(1),F(0)
 z=3*z-1
 return z*z*(3-2*z),6*z*(1-z)*3/u*(1 if s>0 else -1)
def g(s,u):
 c,cp=chi(s,u)
 f=c/s if s else F(0)
 fp=cp/s-c/(s*s) if s else F(0)
 return f-s/(s*s+u*u),fp-(u*u-s*s)/(s*s+u*u)**2
def weights(s,u):
 return 1/(abs(s)+u),u*u/(abs(s)+u)**3
scalars=dd=0
for u in map(F, [1,F(1,7),F(1,19)]):
 vals=sorted(set(u*s for s in (F(k,18) for k in range(-54,55))) |
     {F(0),-F(7),F(7),u/3,2*u/3,-u/3,-2*u/3})
 for x in vals:
  gx,gp=g(x,u); w,v=weights(x,u)
  assert abs(gx)<=100*v and abs(gp)<=100*v*w
  scalars+=2
 for x,y in product(vals,repeat=2):
  gx,gp=g(x,u); gy,_=g(y,u);w,v=weights(x,u);z,b=weights(y,u)
  r=(gx-gy)/(x-y) if x!=y else gp
  assert abs(r)<=100*(v*z+w*b)
  dd+=1

Q=s.Rational;I=s.I
def adj(q):
 w,x,y,z=q
 return s.Matrix([[w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)],
                  [2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)],
                  [2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z]])
def simp(x):return x.applyfunc(s.expand)
pool=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(Q(1,2),)*4,(Q(3,5),Q(4,5),0,0)]
gamma=s.diag(1,-1)
gamma5=s.Matrix([[0,1],[1,0]])
Pp=(s.eye(2)+gamma)/2; Pm=(s.eye(2)-gamma)/2
N=4;dim=6*N;E=s.eye(dim)
G5=s.kronecker_product(s.eye(N),gamma5,s.eye(3))
ninv=0
for k in range(2):
 T=s.zeros(3*N)
 for x in range(N):
  y=(x+1)%N;sg=-1 if x==N-1 else 1
  R=adj(pool[(x+k)%len(pool)])
  T[3*x:3*x+3,3*y:3*y+3]=sg*R
 assert T.T*T==s.eye(3*N)
 D=s.zeros(dim);W=s.zeros(dim)
 for x,y in product(range(N), repeat=2):
  R=T[3*x:3*x+3,3*y:3*y+3];Rr=T.T[3*x:3*x+3,3*y:3*y+3]
  dxy=(Q(1) if x==y else Q(0))*s.eye(6)-s.kronecker_product(Pm,R)-s.kronecker_product(Pp,Rr)
  wxy=s.kronecker_product(s.eye(2), (Q(1) if x==y else Q(0))*s.eye(3)-(R+Rr)/2)
  D[6*x:6*x+6,6*y:6*y+6]=dxy
  W[6*x:6*x+6,6*y:6*y+6]=wxy
 mdiag=s.diag(*[Q(-1,21)+Q(x%2,60) for x in range(N) for _ in range(6)])
 D+=mdiag
 assert simp((D+D.H)/2)==W+mdiag
 assert W*G5==G5*W
 H=G5*D
 assert H.H==H
 b=Q(1,20);delta=b+Q(1,21);A=W+b*E
 for uu in [Q(1,20),Q(1,19)]:
  C=D+I*uu*G5
  Cplus=C+delta*E
  # Shift only Hermitian part with no accidental gamma5 sign.
  assert simp((Cplus+Cplus.H)/2-A)==mdiag+Q(1,21)*E
  R=C.inv(method='DM');Rp=Cplus.inv(method='DM')
  Rh=(H+I*uu*E).inv(method='DM')
  assert simp(R*G5-Rh)==s.zeros(dim)
  assert simp(R-Rp-delta*Rp*Rp-delta**2*Rp*R*Rp)==s.zeros(dim)
  assert simp(Rp+Rp.H-2*Rp.H*A*Rp-2*Rp.H*(mdiag+Q(1,21)*E)*Rp)==s.zeros(dim)
  assert simp((Rh+Rh.H)/2-H*(H*H+uu*uu*E).inv(method='DM'))==s.zeros(dim)
  ninv+=4

# Finite posterior variational transfer test on the same observation
# kernel with TWO changed normalized priors and source marks. Exact
# pair endpoint bracket via total covariance, not abs-integrand TV.
rng=Random(13473)
npost=0
for _ in range(120):
 pr=[]; qs=[]
 for i in range(2):
  vals=[F(rng.randrange(1,13)) for _ in range(3)];tot=sum(vals)
  pr.append([a/tot for a in vals])
  qs.append([[F(rng.randrange(-8,9),4) for _ in range(3)] for _ in range(2)])
 kernel=[[F(rng.randrange(1,5)) for _ in range(3)] for _ in range(2)]
 for z in range(3):
  t=sum(kernel[j][z] for j in range(2))
  for j in range(2):kernel[j][z]/=t
 tv=sum(abs(a-b) for a,b in zip(*pr))/2
 l1=[sum(pr[0][i]*abs(qs[0][j][i]-qs[1][j][i]) for i in range(3)) for j in range(2)]
 def means(k,j):
  p=pr[k];f=qs[k][j];P=[sum(p[z]*kernel[y][z] for z in range(3)) for y in range(2)]
  r=[sum(p[z]*kernel[y][z]*f[z] for z in range(3))/P[y] for y in range(2)]
  return P,r
 for j in range(2):
  a,b=means(0,j);c,d2=means(1,j)
  m0=sum(x*y*y for x,y in zip(a,b));m1=sum(x*y*y for x,y in zip(c,d2))
  assert abs(m0-m1)<=24*tv+4*l1[j]
  npost+=1
print(f'{len(pins)} source pins; {scalars} rational clipping bounds, {dd} same/opposite DD, {ninv} AP complex resolvent identities, {npost} finite projection moment tests.')

# Accepted flux and conditional variance comparison with a genuinely
# uniform Radon-Nikodym max/min ratio (not its squared value).
nflux=0
for _ in range(120):
 p0=[F(rng.randrange(1,16)) for _ in range(4)]
 p0=[a/sum(p0) for a in p0]
 w=[F(rng.randrange(4,13),4) for _ in p0]
 a,b=min(w),max(w)
 assert b/a<=3
 Z=sum(a*b for a,b in zip(p0,w))
 p=[a*b/Z for a,b in zip(p0,w)]
 v=[F(rng.randrange(-12,13),3) for _ in p0]
 E0=E=F(0)
 for i,j in product(range(4),repeat=2):
  m0=min(p0[i],p0[j]);m=min(p[i],p[j])
  assert m>=a/Z*m0
  E0+=m0*(v[i]-v[j])**2/16
  E+=m*(v[i]-v[j])**2/16
 var=lambda q:sum(t*z*z for t,z in zip(q,v))-sum(t*z for t,z in zip(q,v))**2
 assert var(p)<=b/Z*var(p0)
 assert E>=a/Z*E0
 assert E*var(p0)*b>=E0*var(p)*a
 nflux+=19
print(f'{nflux} independent exact accepted-flux / one-factor comparison guards.')
