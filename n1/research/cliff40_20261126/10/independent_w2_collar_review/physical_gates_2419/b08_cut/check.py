from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
p=Path(__file__).parent
pins={'physical.md':'aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a',
'psd.json':'cbfafd8b526641418324c0361a7127aefe4800389b9d4d858ec60e8581efa454'}
for f,h in pins.items():assert sha256((p/f).read_bytes()).hexdigest()==h
N=36;t=12;d=N-2*t;cut=F(99,100)
xi_star=(1-cut)/(1+cut);KN=2/(1-xi_star**2);KF=(1+cut**d)/(1-cut**d)
L=(F(1),F(999999,1000000),F(99,100),F(7,8),F(7,8),F(1,2))
Z=sum(a**N for a in L)
def w(a,b,t):
 return a**(N-t-2)*b**(t-2)/Z
def h(a,b,t):
 return a**(N-t-3)*b**(t-3)*(b*b-a*a)/(2*Z)
def item(a,b):
 u=w(a,b,t);v=w(b,a,t);ws=(u+v)/2;wa=(u-v)/2
 u=h(a,b,t);v=h(b,a,t);hs=(u+v)/2;ha=(u-v)/2
 r=min(a,b)/max(a,b);xi=(1-r)/(1+r)
 assert abs(ha)==ws*(1-r*r)/(2*r)
 assert abs(wa)==ws*(1-r**d)/(1+r**d)
 assert -hs==abs(ha)*(1-r**d)/(1+r**d)
 if r>=cut:
  assert abs(ha)<=KN*xi*ws
  assert abs(wa)<=d*xi*ws
 else:
  assert abs(ha)<=KF*(-hs)
  assert abs(wa)<=ws
 return (ws,wa,hs,ha,r,xi)
R={(i,j):item(a,b) for i,a in enumerate(L) for j,b in enumerate(L)}
# Check actual symmetry *rule* in an auxiliary exact parity-compatible matrix.
# Real source transfer amplitudes aren't assumed individually parity paired;
# source reflection identities apply at each lag to complete projected sums.
Fodd={(i,j): F(i-j,7) for i,j in R}
Feven={(i,j):F(i*i+j*j-i*j,9) for i,j in R}
for i,j in R:
 assert h(L[i],L[j],N-t)==-h(L[j],L[i],t)
for ff,odd in ((Fodd,True),(Feven,False)):
 raw=sum(h(L[i],L[j],t)*v for (i,j),v in ff.items())
 even=sum(R[i,j][2]*v for (i,j),v in ff.items())
 anti=sum(R[i,j][3]*v for (i,j),v in ff.items())
 assert (even==0 and raw==anti) if odd else (anti==0 and raw==even)
# Scalar exact source-overlap control, chosen to be non-antisymmetric pointwise.
A={(i,j):F(1+i+2*j,11) for i,j in R}
B={(i,j):F(1+i*i-j,7) for i,j in R}
near=[z for z in R if R[z][4]>=cut]
far=[z for z in R if R[z][4]<cut]
nw={z:R[z][0]*R[z][5] for z in near}
fw={z:-R[z][2] for z in far}
def check_bound(q,weight,K):
 val=sum(R[z][3]*A[z]*B[z] for z in q)
 e1=sum(weight[z]*A[z]**2 for z in q);e2=sum(weight[z]*B[z]**2 for z in q)
 assert abs(val)**2<=K*K*e1*e2
 direct=sum(R[i,j][3]*(A[i,j]*B[i,j]-A[j,i]*B[j,i])/2 for i,j in q)
 assert val==direct # anti-overlap can be exactly zero without small source norms
 return float(val)
assert all(R[z][2]==R[z][3]==0 for z in R if R[z][4]==1)
outN=check_bound(near,nw,KN);outF=check_bound(far,fw,KF)
e=F(1,40_000_000) # 2.5e-8 each underlying ∂χ_E/∂χ allocation
print(json.dumps(dict(scope='exact spectral arithmetic replay, native transfer theorem pinned; no original eigenvalues or ambient matrix elements supplied',
 N=N,t=t,ratio_cut=str(cut),xi_star=str(xi_star),near_first_moment_factor=float(KN),far_slope_factor=float(KF),
 near_far_auxiliary_antisym_values=[outN,outF],
 equal_split_derivative_epsilon=str(e),normalized_required_near_sqrt_source_moment_product=float(e/(4*KN)),
 normalized_required_far_sqrt_source_moment_product=float(e/(4*KF)),
 required_original_anti=['chi_E derivative projection1 (tau2)','chi derivative projection1 (s2+2tau2)','undifferentiated chi projection1 (c1)'],
 unchanged_sym=['chi_E derivative projection2 (tau1)','chi derivative projection2 (s1+2tau1)','undifferentiated chi projection2 (c2)'],
 actual_native_overlap_receipts_present=False),indent=2))
