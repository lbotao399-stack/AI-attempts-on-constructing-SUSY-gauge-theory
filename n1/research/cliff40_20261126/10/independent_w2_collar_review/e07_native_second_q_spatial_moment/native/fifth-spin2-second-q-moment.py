from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-spin2-first-q-moment.py')
assert sha256(p.read_bytes()).hexdigest()=='6e2e590f6af0f2e0720ecc25a8194210eeff91a8ba0c6ed73d8bf3aec33028ec'
txt=p.read_text();exec(compile(txt[:txt.index('src=scalecomb(R,pack(q[1:]))')],str(p),'exec'),globals())
src=scalecomb(R,pack(q[1:]));Z=[d((0,0))for _ in range(4)];ct=0
def sc(z,a):
 return z*d((a,0))
def marked_deriv(P,X):
 return diagmark(A(B(np.zeros((4,4))),M(P,X),-1))
for i,(r,dr,_) in enumerate(rr0):
 n=(i//12)+3;Wm=ivD((weight(n)-weight(5-n))/12)
 Pn=scalecomb(P,pack(r[1:]))
 fs=[scalecomb((F0[0][k],F0[1][k]),pack(q[1:])) for k in range(3)]
 direct=scalecomb(tuple(np.array([z[k] for z in fs]) for k in range(2)),pack(r[1:]))
 for j,dh in enumerate(HH):
  ct+=1;coef=ivD(5*wg[j]*(3*mu[j]**2-1)/2)*Wm
  d0=DB([zeroQ,zeroQ,dr,zeroQ,dh]);M0=A(idem(60),M(d0,K));f,pf,_,_=fact(M0);pf=d(pf)
  X=f(M(d0,src));Tsrc=A(src,M(K,X),-1);obs=diagmark(A(direct,M(Pn,X),-1))
  Bm=[f(a) for a in Mdq];L=[trI(z) for z in Bm]
  X1=[f(M(a,Tsrc))for a in Msp];O1=[marked_deriv(Pn,z) for z in X1]
  for k in range(3):
   X2=M(Bm[k],X1[k]);O2=sc(marked_deriv(Pn,X2),-1)
   p2=sc(L[k]*L[k],F(1,8))+sc(trI(M(Bm[k],Bm[k])),F(-1,4))
   Z[k]=Z[k]+coef*pf*(O2+sc(L[k]*O1[k],F(1,2))+p2*obs)
  Xsa=A(M(Bm[0],X1[1]),M(Bm[1],X1[0]))
  Osa=sc(marked_deriv(Pn,Xsa),-1)
  psa=sc(L[0]*L[1],F(1,4))+sc(trI(M(Bm[0],Bm[1])),F(-1,2))
  Z[3]=Z[3]+coef*pf*(Osa+sc(L[0]*O1[1]+L[1]*O1[0],F(1,2))+psa*obs)
assert ct==144 and Z[0].l<=0<=Z[0].h and Z[1].l<=0<=Z[1].h
assert olap(Z[2],Z[3])
gamma2=Z[3].div(ivD((I(2)/3)*q[0]*(1-q[0]**2)**2))
ch=4*rad(2,ivf(40))/rad(0,ivf(40))-1
q24=rad(0,ivf(24))
M24=(rad(1,ivf(24))-3*rad(3,ivf(24))+3*rad(5,ivf(24))-rad(7,ivf(24)))/q24
fact2=ivD(ch**2*I(2)/27*M24);assert fact2.l>0
moment2=gamma2*fact2
p=Path('fifth-spin2-first-q-moment.json')
assert sha256(p.read_bytes()).hexdigest()=='1cb5718dedc4271b8da1131dabf96fcbe3a0f28e0c989e0f95940f1c689a123e'
old=json.loads(p.read_text());M1=DI(*map(F,old['full_qsw_k0_native_linear_q_term_signed_exact']))
ratio=moment2.div(sc(M1,-1))
combined=moment2+M1
assert moment2.l>0 or moment2.h<0
print(json.dumps(dict(status='EXACT_PURE_SYMMETRIC_AND_PURE_ANTISYMMETRIC_Q_SECOND_ORDER_ZERO__MIXED_NATIVE_FULL_MOMENT',
 true_r_h_axial_controls=ct,condition='q-only lambda_q^2 sector with delta_s,delta_w kinetic exponent zero',
 exact_vanishing_components=['delta_q_sym × delta_q_sym','delta_q_anti × delta_q_anti'],
 numerical_sym_sym_P2_control_display=fl(Z[0]),numerical_anti_anti_P2_control_display=fl(Z[1]),
 independent_full_delta_qq_P2_display=fl(Z[2]),isolated_mixed_delta_q_P2_display=fl(Z[3]),
 native_gamma2_display=fl(gamma2),native_gamma2_exact=intv(gamma2),
 full_qsw_k0_native_second_q_moment_exact=intv(moment2),full_qsw_k0_native_second_q_moment_display=fl(moment2),
 second_q_over_abs_first_q_k0_display=fl(ratio),sum_first_and_second_q_k0_display=fl(combined),
 full_physical_higher_and_s_w_mixed_remainder_unknown=True)))
