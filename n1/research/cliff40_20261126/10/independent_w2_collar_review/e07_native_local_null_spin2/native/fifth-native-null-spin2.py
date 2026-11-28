from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-dominant-source-spins.py')
assert sha256(p.read_bytes()).hexdigest()=='9dd2cfcee7e37cc2c533f7614b9f9ef26a9705899697d12c5d78bbaa656e005b'
src_text=p.read_text()
exec(compile(src_text[:src_text.index('c=iv.sqrt(I(70))')],str(p),'exec'),globals())
val=iv.sqrt(I(30))
aa=iv.sqrt((15-2*val)/35);bb=iv.sqrt((15+2*val)/35)
mu=[-bb,-aa,aa,bb]
W=[1/((1-m*m)*((140*m**3-60*m)/8)**2) for m in mu]
assert sum(W).a<=1<=sum(W).b
H=[]
for j,m in enumerate(mu):
 for k in range(7):
  ph=2*iv.pi*k/7;rho=iv.sqrt(1-m*m)
  n=[m*lev[i]+rho*(iv.cos(ph)*bv[i]+iv.sin(ph)*cv[i]) for i in range(3)]
  h=[x]+[rh0*z for z in n]
  H.append((j,k,n,h,delta(h)))
t=src_text[src_text.index('def Tboth('):src_text.index('Pmarks=[];')]
exec(compile(t,str(p),'exec'),globals())
N=Path('fifth-Spatial45-null.json');assert sha256(N.read_bytes()).hexdigest()=='12ff9eecef82118096288663617f2ac2029dc5ff392277238341d25a03b0143e'
ne=json.loads(N.read_text())
V=list(map(F,ne['mode_coefficient_L1_one_exact']))
assert sum(map(abs,V))==1
r_m=rad(1,ivf(32))/rad(0,ivf(32))-rad(3,ivf(32))/rad(0,ivf(32))
def qnull2(n):
 out=I(0)
 for v,(a,A,b,B,c,Cc) in zip(V,ne['mode_definitions']):
  if not (A+B+Cc):continue
  assert A+B+Cc==2
  l=q if A else s if B else w
  cphi=sum(z*zz for z,zz in zip(l[1:],n))**2-sum(z*z for z in l[1:])/3
  out+=ivf(v)*q[0]**a*s[0]**b*w[0]**c*cphi
 return r_m*q[0]*(1-q[0]**2)*out
C=d((0,0));L=d((0,0));P2=d((0,0));SP=d((0,0))
for g,(j,k,n,h,dh) in enumerate(H):
 Wg=ivD(W[j]/7)
 Psi=ivD(qnull2(n))
 C=C+Wg*Psi*Ms[g]
 L=L+Wg*Psi*Psi
 P2=P2+Wg*ivD(Leg(2,mu[j])*5)*Psi
 SP=SP+Wg*ivD(Leg(2,mu[j])*5)*Ms[g]
assert L.l>0
assert C.l>0 or C.h<0
assert SP.l>0 or SP.h<0
# Analytic projection norm cross-check from trace-free real tensor Ψ2(n)=nᵀTn.
Tn=[[I(0)for _ in range(3)]for _ in range(3)]
for v,(a,A,b,B,c,Cc) in zip(V,ne['mode_definitions']):
 if not (A+B+Cc):continue
 l=q if A else s if B else w
 fac=r_m*q[0]*(1-q[0]**2)*ivf(v)*q[0]**a*s[0]**b*w[0]**c
 tr=sum(z*z for z in l[1:])/3
 for i in range(3):
  for j in range(3):Tn[i][j]+=fac*(l[i+1]*l[j+1]-(tr if i==j else I(0)))
aN=ivD((I(2)/15)*sum(u*u for row in Tn for u in row))
assert olap(aN,L)
print(json.dumps(dict(status='ACTUAL_LOCAL_NATIVE_ORIENTATION_PROJECTION_ON_CUMULATIVE_NULL_SPIN2',fixed_qsw_bank=0, fixed_h0_dominant=True,
 reduced_native_reads=sum(counts),full_direct60_controls=direct,h_direction_nodes=len(H),tilted_r_points_each=36,
 exact_pointwise_spin2_null_inner_product=enc(C),pointwise_spin2_null_inner_product_display=fl(C),
 actual_null_direction_shape_sq_norm=fl(L),orthogonal_projection_coefficient_display=fl(C.div(L)),
 null_spin2_true_Wilson_axis_projection_coefficient=fl(P2),
 actual_native_spin2_true_Wilson_axis_projection_coefficient=fl(SP),
 original_spins_above4_eliminated_exactly=True,
 full_qsw_null_function_projection_unknown=True,
 no_new_full_mark_sign=True)))
