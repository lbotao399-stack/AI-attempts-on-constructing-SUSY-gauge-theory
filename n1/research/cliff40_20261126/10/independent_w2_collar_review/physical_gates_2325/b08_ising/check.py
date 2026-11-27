from pathlib import Path
from fractions import Fraction as F
from itertools import product
from hashlib import sha256
import json
pkg=Path(__file__).parent
pins={'check_mixed.py':'93aea5de934367004ec77acf59fff00685adf2665db89c2231b974624c26ada3',
      'receipt.json':'b79ddf2ae3c8856022dc57ca0b196e7d8cf0a658b23ad68c02694b8f72604fa2'}
for f,h in pins.items(): assert sha256((pkg/f).read_bytes()).hexdigest()==h
exec(compile((pkg/'check_mixed.py').read_text().split('out=[]\n',1)[0],'pinned-helpers','exec'))
qbase=link
chosen=()
def sign(t): return -1 if t%n in chosen else 1
def link(x,mu):
 u=qbase(x,mu)
 return scq(u,sign(x[0])) if mu==2 and x[1]%2 else u
def scq(u,s): return (s*u[0],s*u[1])
def pla(t,x1,a,b):
 return path(t,[(a,1),(b,1),(a,-1),(b,-1)],x1)
for chosen in [(11,13),(21,23),(1,2,5,6,16,17,21)]:
 for t in range(n):
  for x1 in (0,1,2,3,35):
   assert clov3(t,1,2,x1)==2*sign(t)
   assert clov3(t,0,2,x1)==0
   assert pla(t,x1,1,2)==(0,F(sign(t)))
   assert pla(t,x1,0,2)==(F(sign(t)*sign(t+1)) if x1%2 else F(1),F(0))
 assert n**3//2*sum(1-pla(t,1,0,2)[0] for t in range(n))==n**3*sum(sign(t)!=sign(t+1) for t in range(n))
chosen=()
E2=F(16,25);M2=F(4); u=F(1,1000); r=(1-u)/(1+u)
def C(d): return (r**d+r**(n-d))/(1+r**n)
assert C(11)>C(12)>C(13)>0
Dmargin=16*E2*(M2*(1-12*F(2,1001))-E2)*F(49,100)**2
assert Dmargin>8
def Y(a,t):
 x,y=(a**(n-1-t),a**(t-1))
 return ((x-y)/(2*(1+a**n)), (x+y)/(2*(1+a**n)))
def endpoints(m,c11,c12,c13):
 a=1+m
 a0,a1=Y(a,11); b0,b1=Y(a,12); z0,z1=Y(a,13)
 c1=4*(E2+M2*c12)*b0;c2=4*(M2*c12-E2)*b1
 t1=2*E2*(z1+a1);t2=-2*E2*(z0+a0)
 s1=-t1+2*M2*(c13*z1-c11*a1)
 s2=-t2+2*M2*(c13*z0-c11*a0)
 return (c1,c2,t1,t2,s1,s2)
def PD(v):
 c1,c2,t1,t2,s1,s2=v
 return (s2*t1-s1*t2,c1*t2-c2*t1)
rows=[]
ref=json.loads((pkg/'receipt.json').read_text())
for refrow in ref['endpoints']:
 m=F(refrow['m']); general=endpoints(m,1,1,1);opp=endpoints(m,-1,1,-1)
 assert general==tuple(F(v) for v in refrow['physical_marks_exact'])
 ga,da=PD(general);gb,db=PD(opp)
 assert ga==-gb and da==db and PD([(x+y)/2 for x,y in zip(opp,general)])==(0,da)
 orb=endpoints(m,C(11),C(12),C(13)); p,d=PD(orb)
 assert d<-8 and abs(p)>=C(13)*abs(ga)
 assert (p>0 if m<0 else p<0 if m>0 else p==0)
 rows.append(dict(m=str(m),native_P=float(ga),opposite_same_action_P=float(gb),paired_P='0',same_D=float(da),
                  exact_ising_boundary_u_fraction='1/1000', orbit_mark_vector=list(map(str,orb)),
                  orbit_P=float(p),orbit_D=float(d)))
# Exact transfer identity against enumeration for nonhomogeneous positive 2-state kernels.
As=[[[F(3+j),F(1+j)],[F(2+j),F(5+j)]] for j in range(5)]
def trace(A): return sum(A[i][i] for i in range(len(A)))
def tmprod(ks):
 M=eye(2)
 for K in ks:M=mul(M,K)
 return trace(M)
for S in [(),(0,), (1,4),(1,2,3,4)]:
 Ks=[[[((-1)**i if j in S else 1)*x for x in row] for i,row in enumerate(A)] for j,A in enumerate(As)]
 nums=0
 from math import prod
 for w in product(range(2),repeat=len(As)):
  nums+=(-1)**sum(w[j] for j in S)*prod(A[w[j]][w[(j+1)%len(w)]] for j,A in enumerate(As))
 assert nums==tmprod(Ks)
print(json.dumps(dict(scope='exact physical Haar-center finite orbit, no population estimate; original Pf constant under involution',
 beta_physical_range='fixed original beta_W>=4 implies u=e^(-beta_W*46656)<=1/1000',uniform_D_margin=str(Dmargin),
 matched_negative_sigma_sets=[[11,13],[21,23]],action_wall_count=4,wall_cost=n**3,
 diagnostics=rows,generic_ising_transfer_exact_fixture_checks=4),indent=2))
