from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
pins={'cut.json':'6987fece81f7e16da3671a972fdbdc087fed6969917885010674cb5dc916724d',
      'flux.md':'49d8e824a7ba295b3c7e03e5957d02cd9471c36e886e49c4b1eac6ffee850014'}
for f,h in pins.items(): assert sha256((p/f).read_bytes()).hexdigest()==h
size=5
def ident():return [[F(i==j) for j in range(size)] for i in range(size)]
def sc(A,a):return [[a*x for x in row] for row in A]
def add(A,B,w=1):return [[x+w*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def tr(A):return list(map(list,zip(*A)))
def mult(A,B):return [[sum(x*y for x,y in zip(a,b) if x and y) for b in tr(B)] for a in A]
def inprod(A,B):return sum(x*y for a,b in zip(A,B) for x,y in zip(a,b))
Q=ident()
for i,j in ((0,1),(2,4)):
 Q[i][i]=Q[j][j]=F(3,5);Q[i][j]=F(4,5);Q[j][i]=F(-4,5)
assert mult(Q,tr(Q))==ident()
lams=(F(1),F(999999,1000000),F(1,3),F(3,80),F(1,50))
X=[[lams[i] if i==j else F(0) for j in range(size)] for i in range(size)]
T=mult(mult(Q,X),tr(Q)); N=36; Z=sum(v**N for v in lams)
A=[[F(i*i-j*3+i*j+1,13) for j in range(size)] for i in range(size)]
P=mult(mult(tr(Q),A),Q)
eta=F(1,8);a=eta;tail=(a*a/4)**8
L=lambda v:mult(T,v)
R=lambda v:mult(v,T)
D=lambda v:add(L(v),R(v),-1)
S=lambda v:add(add(L(v),R(v)),v,eta)
def powLR(v,a,b):
 for _ in range(a):v=L(v)
 for _ in range(b):v=R(v)
 return v
def E(v):return (inprod(powLR(v,7,1),powLR(v,7,1))+inprod(powLR(v,1,7),powLR(v,1,7)))/(2*Z)
def Fsl(v):
 d=add(L(L(v)),R(R(v)),-1)
 return sum(inprod((t:=powLR(d,5-j,j)),L(R(t))) for j in range(6))/(4*Z)
V=powLR(A,4,4)
# exact polynomial coefficients for residual p64(s)=T64(1+eta-s)/T64(1+eta),
# because spectrum of S lies in [eta,2+eta]; no spectral decomposition used as solver.
def bump(coeff,base):
 z=[F(0)]*(len(coeff)+1)
 for j,c in enumerate(coeff): z[j]+=2*base*c;z[j+1]-=2*c
 return z
b=1+eta
prev=[F(1)];curr=[b,F(-1)]
for _ in range(2,65):
 nxt=bump(curr,b)
 for j,u in enumerate(prev):nxt[j]-=u
 prev,curr=curr,nxt
q=[-x/curr[0] for x in curr[1:]]
Y=sc(V,q[-1])
for z in q[-2::-1]:Y=add(S(Y),V,z)
res=add(V,S(Y),-1)
bound=16*F(5,8)**64
assert bound<F(1,10**11) and inprod(res,res)*64 <=bound*bound*inprod(V,V)
W=D(Y)
refQ=[[P[i][j]*(x*y)**4*(x-y)/(x+y+eta) for j,y in enumerate(lams)] for i,x in enumerate(lams)]
err=add(W,mult(mult(Q,refQ),tr(Q)),-1)
assert inprod(err,err)<=64*inprod(res,res)
E0,Es=E(V),E(A);F0,Fs=Fsl(V),Fsl(A)
Eq,Fq=E(W),Fsl(W)
def raw(x,y):return (x**22*y**10+x**10*y**22)/(2*Z)
def slope(x,y):return ((x*x-y*y)*(x**21*y**9-x**9*y**21))/(4*Z)
direct_s=direct_f=near=far=eq=fq=F(0);xis=F(1,199)
for i,x in enumerate(lams):
 for j,y in enumerate(lams):
  c=P[i][j]**2;v=raw(x,y);u=slope(x,y);r=abs(x-y)/(x+y)
  direct_s+=c*v;direct_f+=c*u
  q0=(x-y)/(x+y+eta)
  eq+=c*q0*q0*v;fq+=c*q0*q0*u
  if r<=xis:near+=c*r*v
  else:far+=c*u
assert E0==direct_s and F0==direct_f
assert max(near-tail*Es,F(0))**2<=4*E0*eq
assert far<=min(F0,4*fq/(xis*xis)+tail*Fs)
assert tail==F(1,2**64)
print(json.dumps(dict(scope='auxiliary exact rational non-diagonal matrix-free test; actual source/transfer work unexecuted',
 near_low_sum_relative_factor='2^-64',regularization='1/8',cheb_degree=64,per_source_residual_bound_relative=float(bound),
 test_matrix_dim=size,physical_source_spin_ports=12,transfer_applies_solves_only=1536,
 transfer_applies_conservative_with_powers=3864,
 exact_double_trace_moments_agree=True,near_far_dominance_tests_pass=True,
 raw_actual_chi_source_error_available=False),indent=2))
