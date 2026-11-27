from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from itertools import product
import json
p=Path(__file__).parent
pins={'current.md':'4b5a941cc7548e8b244b2679e7d980d17f0ef4074dd65ede4ad51128a52b771e',
'boundary.md':'4c9edde331c89a889dc235e0963b2a290614afae04bac08ee0ce5c687c359a0b',
'compat.md':'7f19453568c437c36a0aaac38290764ddd7e4c3f5772f10f05c30b27b151ae7a'}
for f,h in pins.items():assert sha256((p/f).read_bytes()).hexdigest()==h
N=4;vs=N**3; I=(1,0,0,0);r=(0,0,0,1);powers=(I,r,(-1,0,0,0),(0,0,0,-1))
def qmul(a,b):
 w,x,y,z=a;f,g,h,i=b
 return (w*f-x*g-y*h-z*i,w*g+x*f+y*i-z*h,w*h-x*i+y*f+z*g,w*i+x*h-y*g+z*f)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
def link(x,k):return powers[x[0]%4] if k==1 else I
def sh(x,i,t):v=list(x);v[i]=(v[i]+t)%N;return tuple(v)
def plaq(x,i,j,variant):
 dirs=([ (i,1),(j,1),(i,-1),(j,-1)],[(j,1),(i,-1),(j,-1),(i,1)],
       [(i,-1),(j,-1),(i,1),(j,1)],[(j,-1),(i,1),(j,1),(i,-1)])[variant]
 y=x;v=I
 for a,d in dirs:
  if d<0:y=sh(y,a,-1)
  u=link(y,a);v=qmul(v,u if d>0 else qi(u))
  if d>0:y=sh(y,a,1)
 assert y==x
 return v
sites=list(product(range(N),repeat=3));ix={x:i for i,x in enumerate(sites)}
assert all(all(plaq(x,0,1,v)==r for v in range(4)) for x in sites)
assert all(plaq(x,i,2,0)==I for x in sites for i in (0,1))
A={}
eps_sig=[[[1,0],[0,-1]],[[1j,0],[0,1j]],[[0,-1],[-1,0]]]
for x in sites:
 for j in range(3):
  for t in (-1,1):
   y=sh(x,j,t)
   ul=link(x,j) if t>0 else qi(link(y,j))
   R=(1,1,1) if ul[0] else (-1,-1,1)
   for c in range(3):
    for s in range(2):
     for v in range(2):
      a=0.5j*eps_sig[j][s][v]*R[c]*t
      if a:
       l=(6*ix[x]+2*c+s,6*ix[y]+2*c+v)
       assert l not in A;A[l]=a
assert sum(a.real*a.real+a.imag*a.imag for a in A.values())==9*vs
assert all(A.get((j,i),0)==-a for (i,j),a in A.items())
for j in range(6*vs):
 for s in (0,1):
  assert sum(a for (i,k),a in A.items() if i==j and k%6==4+s)==0
assert any(abs(a)==.5 for a in A.values())
def D(a):return [[F(x if i==j else 0) for j in range(4)] for i,x in enumerate(a)]
def M(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)]for a in A]
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
NN=D((0,1,1,2))
create=[[F(0) for _ in range(4)]for i in range(4)]
create[1][0]=F(432);create[3][2]=F(432)
assert sub(M(NN,create),M(create,NN))==create
records=[]
for m in [-F(1,20155392),F(0),F(1,20155392)]:
 b=1+m;T=D((b*b,b,b,1));S=M(M(T,create),T);T2=M(T,T)
 gap=T2[1][1]-T2[0][0];contact=S[1][0]
 assert contact==432*b**3
 if m==0: assert gap==0 and contact==432
 if m: assert contact/gap==432*b/(1-b*b)
 records.append(dict(m=str(m),contact=str(contact),squared_path_gap=str(gap),
                   necessary_frozen_Q_element_abs=None if m==0 else float(abs(contact/gap))))
big=36**3
assert big==216**2
print(json.dumps(dict(scope='true fixed original magnetic path and analytic full-T number-charge obstruction, no interacting commutator recovery',
 pins=pins,field_stencil_check_N=4,field_native_clover12_color3='2',
 exact_gauss_top_pair_hole_norm2_at_N36=9*big//2,
 exact_gauss_top_number_commutator_density_two_hole_norm2_N36=18*big,
 physical_transfer_signed_overlap_prefix='-2 lambda0^(B/2) (lambda2 lambda0^(B-1))^(1/2) · (9 V_s/2) ∫v(U)dU',
 fixed_path_neutral_zero_mode_masses=records),indent=2))
