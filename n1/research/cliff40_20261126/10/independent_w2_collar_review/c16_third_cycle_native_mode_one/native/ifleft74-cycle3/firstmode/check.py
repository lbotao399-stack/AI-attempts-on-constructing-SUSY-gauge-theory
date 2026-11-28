from pathlib import Path
from fractions import Fraction as Q
from math import comb,prod
from hashlib import sha256
import json,csv
D=Path('ifleft74-cycle3/firstmode'); R=D.parent
s=Path('ifleft74-tilt-tensor/verify.py').read_text()
exec(s[s.index('source='):s.index('R={}')])
def read(p):
 q={}
 with p.open() as f:
  for i,j,*w in csv.reader(f):
   a=list(map(Q,w));q[int(i),int(j)]=tuple(a[:2]),tuple(a[2:]);assert a[0]>0
 assert len(q)==49*73
 return q
def pair(paths):
 A,B=map(read,paths);assert set(A)==set(B)
 return {k:[common(x,y)for x,y in zip(A[k],B[k])] for k in A}
P=pair([D/f'prof{n}.csv' for n in (145,151)])
A=pair([R/f'profile{n}.csv' for n in (145,151)])
absup=lambda x:max(map(abs,x))
sc=lambda v,k:mul(v,(k,k))
def plus(xs):
 z=(Q(0),)*2
 for p in xs:z=add(z,p)
 return z
bc=lambda n,x:[Q(comb(n,j))*x**j*(1-x)**(n-j) for j in range(n+1)]
count=0
for j in (-1,0,1):
 p=(1+Q(j))/2;t=(1+p)/3;u=(t*t-1)/(t*t+1)
 xs=bc(48,p)
 with (D/f'direct{j}.csv').open() as f:
  for tag,*q in csv.reader(f):
   if tag!='direct':continue
   v=Q(3*int(q[0]),5)
   fact={-1:Q(4,5),0:Q(1),1:Q(4,5)}[int(q[0])]*(2*t/(1+t*t))/(1+t*t)**24
   ys=bc(72,(1+v)/2)
   for z in (0,1):
    h=plus(sc(P[a,b][z],xs[a]*ys[b]) for a in range(49)for b in range(73)if xs[a]*ys[b])
    common(sc(h,fact),tuple(map(Q,q[1+2*z:3+2*z])))
    count+=1
assert count==18
S=[div(v[1],v[0])for v in A.values()]
lo,hi=min(a[0]for a in S),max(a[1]for a in S)
b=(lo+hi)/2;dr=(hi-lo)/2
k1=[];q1=[]
for x,y in A.items():
 L,Lk=P[x];V,M=y
 q1.append(div(L,V))
 k1.append(div(sub(Lk,sc(L,b)),V))
qmax=max(y[1]for y in q1)+Q('1e-11')
kmax=max(map(absup,k1))+qmax*dr+Q('1e-10')
# Restore physical r_p2 and r_V; largest r_p2<.924 through this band,
# and r_V<=1. The actual value mode in angular addition carries 3.
rho=Q('.924');assert rho*rho>1-Q(5,13)**2
one=3*rho*qmax;one_k=3*rho*kmax
df=lambda l:Q(1,prod(range(1,2*l+2,2)))
a2=Q('.0009452')
def wgt(j):
 a=(a2 if j==2 else df(j)**2)
 return (2*j+1)*a**3*df(j)
eps=one+sum(wgt(j) for j in range(2,7))+2*wgt(7)
epk=one_k+sum(wgt(j)*(226+7*j) for j in range(2,7))+2*wgt(7)*(226+7*7)
ll=eps/(1-eps);gt=epk/(1-eps)
E,A,Ak,U,Uk=map(Q,[289,1,5,5,Q(257,8)])
allow=Uk*ll+U*E*(2*ll+ll*ll)+U*gt+2*A*ll*(Ak+A*E)+2*A*(Ak*ll+A*E*(2*ll+ll*ll)+A*gt)
old=json.loads((R/'product/verified.json').read_text())
new=Q(old['finite_upper_outward'])+Q(old['three_transfer_costs_outward'][0])+Q(old['three_transfer_costs_outward'][2])+allow
assert allow<Q('.48425666475') and new<Q(old['physical_upper_outward'])
print(json.dumps(dict(scope='true 12-odd third cycle, entire existing two-radial and direction chart; 62 held; replaces generic first angular ratio bound by physical projected first mode',ratio_reduced_mode_1_max=ul(qmax),ratio_reduced_mode_1_k_max=ul(kmax),first_mode_only_amplitude=ul(one),first_mode_only_k_amplitude=ul(one_k),all_nonzero_modes_epsilon=ul(eps),all_nonzero_modes_epsilon_k=ul(epk),all_angle_transfer_upper=ul(allow),true_mixed_upper=ul(new),independent_145_151_value_k_coefficient_rows=len(P),native_direct_anchor_jet_comparisons=count,sha256={str(p):sha256(p.read_bytes()).hexdigest()for p in [D/'first.inc',D/'direct.cpp',R/'profile-verified.json',R/'product/verified.json',*[D/f'prof{n}.csv' for n in (145,151)],*[D/f'direct{j}.csv'for j in(-1,0,1)]]}),indent=2))
