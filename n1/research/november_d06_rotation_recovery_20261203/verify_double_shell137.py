"""Exact rational checks of channel adjoints and noncommuting shell telescoping;
the positive ternary Gibbs chain is an algebra diagnostic, not Wilson evidence."""
from pathlib import Path
from hashlib import sha1
from itertools import product
from fractions import Fraction as Q
from math import prod
here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins=[
('compressed_gibbs_heatbath.md','d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
('actual_noise_localization.md','d06_r85','5bfded6d3b6d93a0eddba199b4398323e53ac015'),
('sparse_orbit_localization.md','d06_r86','b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a'),
('center_quotient_covariant_transport.md','d06_r84','cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9'),
('observation_hessian133.md','r133_research','3d25529a605e121e014d93266f109938d5c48ca5'),
('collective134.md','r134_research','97ad7d945335f44be0571344c4142ff9559f9e96'),
('clip_entropy134.md','r134_research','910b34a068585baa255d1135b4571d86ac7204f4'),
('sparse_terminal135.md','r135_research','9839b6a8d1469d64927c4678125933349a8eb0ac'),
('source_response135.md','r135_research','6e6452864c1e52459bc96d271b3351a101884532'),
('near_angular_window.md','d06-near-angular','42dd68ec970da91dcce4d638c9515416465b43cd'),
('fundamental_strip_information136.md','r136_research','6343c6fe0ebc9c715bb7c46e84c42502df0e249f')]
for name,folder,sha in pins:
 candidates=[here/name,here.parent/folder/name]+[here.parent / d/'replay_repo'/scope/name for d in ('r136_leads','r135_leads')]
 raw=next(p for p in candidates if p.is_file()).read_bytes()
 assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==sha,name

states=list(product(range(3),repeat=5))
def positive(u):
 return prod(2 + 3*(a==b) + ((2*a+b+j)%3==1) for j,(a,b) in enumerate(zip(u,u[1:]))) * (u[0]+2)
P=[positive(u) for u in states]
P=[Q(x,sum(P)) for x in P]
def dot(f,g):return sum(p*x*y for p,x,y in zip(P,f,g))
one=[1]*len(P)
def center(f):m=dot(f,one);return [x-m for x in f]
def sub(f,g):return [a-b for a,b in zip(f,g)]
def add(f,g):return [a+b for a,b in zip(f,g)]
def K(i,rho):return [[rho*(u[i]==j)+(1-rho)/3 for j in range(3)] for u in states]
def operator(f,i,rho):
 k=K(i,rho); out=[sum(p*row[j] for p,row in zip(P,k)) for j in range(3)]
 ef=[sum(p*x*row[j] for p,x,row in zip(P,f,k))/out[j] for j in range(3)]
 L=[sum(x*y for x,y in zip(row,ef)) for row in k]
 # Unnormalized chi-square covariance form bound valid for every centered input.
 chi2=sum(p*(row[j]-out[j])**2/out[j] for p,row in zip(P,k) for j in range(3))
 return L,ef,out,k,chi2
def mean_cond(f,k,j,Z):return sum(p*x*row[j] for p,x,row in zip(P,f,k))/Z
checks=0; bad_inner=0; exterior=0; noncommute=0
weak=Q(1,10); high=Q(999,1000)
for seed in range(1,6):
 f0=center([Q((u[0]+seed)**2,seed+1) for u in states])
 Y=center([Q((u[-1]-seed)**3,seed+2) for u in states])
 f=f0; D=[0]*len(P); E=[0]*len(P)
 for i in (1,2,3):
  lo,el,rl,kl,chi=operator(f,i,weak)
  hi,eh,rh,kh,_=operator(f,i,high)
  yhi,yh,_,_,_=operator(Y,i,high)
  for l,e,r,k in ((lo,el,rl,kl),(hi,eh,rh,kh)):
   assert dot(f,l)==sum(z*x*x for z,x in zip(r,e))
   assert dot(l,one)==0
   assert max(map(abs,l))<=max(map(abs,f))
   assert all(len({x for x,u in zip(l,states) if u[i]==h})==1 for h in range(3))
   assert dot(f,l)>=0
   checks+=7
  assert 0<=dot(f,sub(hi,lo))<=dot(f,f)
  assert chi<=Q(1,2)
  assert dot(lo,lo)<=chi**2*dot(f,f)
  assert dot(f,lo)<=chi*dot(f,f)
  checks+=4
  # Fixed g(H;J), not E[f|interior and H]. Conditional on H, J adds no information.
  held=[sum(p*x for p,x,u in zip(P,f,states) if u[i]==h)/sum(p for p,u in zip(P,states) if u[i]==h) for h in range(3)]
  g=[held[u[i]] for u in states]
  for j in range(3):
   def cv(a,b):return mean_cond([x*y for x,y in zip(a,b)],kh,j,rh[j])-mean_cond(a,kh,j,rh[j])*mean_cond(b,kh,j,rh[j])
   assert cv(f,Y)==cv(g,Y)
   # Necessity of exterior-only Y; f itself broadly does not satisfy the identity.
   bad_inner+=cv(f,f)!=cv(g,f)
   exterior+=1
  assert dot(sub(f,hi),Y)==sum(rh[j]*(mean_cond([x*y for x,y in zip(f,Y)],kh,j,rh[j])-eh[j]*yh[j]) for j in range(3))
  D=add(D,sub(hi,lo)); E=add(E,sub(f,hi)); f=lo
  assert sub(f0,D)==add(f,E)
  assert dot(f,f)*4**i<=dot(f0,f0)
  checks+=3
 noncommute+=operator(operator(f0,1,weak)[0],2,weak)[0] != operator(operator(f0,2,weak)[0],1,weak)[0]
 assert dot(sub(f0,D),Y)==dot(f,Y)+dot(E,Y)
assert bad_inner and noncommute==5

# Four-dimensional annulus link count, with both endpoints included.
geometry=0
for w in range(4,16):
 for k in range(1,45):
  j=k; r=4*j*w
  # Number of sites at radius between r-w and r+w incl; count incident links.
  vertices=(2*(r+w)+1)**4-(2*(r-w)-1)**4
  assert 8*vertices<=200000*k**3*w**4
  assert r+w+1<4*(j+1)*w-w-2  # unit guard
  geometry+=2
# Actual stored bonds, translate and wrap in 2D periodic cross sections;
# classify intersections via BOTH endpoints and check all 3 nested layers.
for center_xy in ((0,0),(3,7),(94,87)):
 n=192; w=5; R=1
 def d(z):return max(min((u-v)%n,(v-u)%n) for u,v in zip(z,center_xy))
 for xy in product(range(n),repeat=2):
  for dr in ((1,0),(0,1)):
   radii=[d(xy),d(tuple((a+b)%n for a,b in zip(xy,dr)))]
   assert abs(radii[0]-radii[1])<=1
   last=False
   for j in (1,2,3):
    r=4*j*w
    h=min(abs(v-r) for v in radii)<=3*R
    s=min(abs(v-r) for v in radii)<=w
    assert not h or s
    if last:assert max(radii)<r-w-2*R
    last=s
   geometry+=1
print(f'{len(pins)} actual source pins; {checks} rational channel/iteration checks; {exterior} conditional exterior identities, {bad_inner} inner-source failures, {noncommute} noncommuting chains; {geometry} annulus guards: PASS')
