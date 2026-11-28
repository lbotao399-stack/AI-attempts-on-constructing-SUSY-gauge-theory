from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-base36-tilted-r.py')
assert sha256(p.read_bytes()).hexdigest()=='291c79344930ce507e227e91ed148474000b6274c36cb200506507cba7e892f9'
t=p.read_text();exec(compile(t[:t.index('Kca=')],str(p),'exec'),globals())
P0=Path('fifth-positive-spatial9.json')
assert sha256(P0.read_bytes()).hexdigest()=='14365df73d08095e47b76d8aac67d1c69ece838a4dab609aa4bc633d9b80f914'
x=ivf(F(json.loads(P0.read_text())['h0_exact']))
rh=iv.sqrt(1-x*x);qnorm=iv.sqrt(1-q[0]**2);u=[v/qnorm for v in q[1:]];v,_,_=trans(u)
r0=iv.sqrt(I(30));l=iv.sqrt((15-2*r0)/35);g=iv.sqrt((15+2*r0)/35)
mu=[-g,-l,l,g];wg=[1/((1-m*m)*((140*m**3-60*m)/8)**2) for m in mu]
assert sum(wg).a<=1<=sum(wg).b
HH=[]
for a in mu:
 nn=[a*w+iv.sqrt(1-a*a)*z for w,z in zip(u,v)]
 hh=[x]+[rh*z for z in nn]
 HH.append(delta(hh))
zeroQ=delta([I(1),I(0),I(0),I(0)])
dqFull=DB([qdelta,zeroQ,zeroQ,zeroQ,zeroQ])
sym=M(B(np.eye(60)*0.5),A(dqFull,tr(dqFull)));anti=A(dqFull,sym,-1)
Mdq=[M(g,K)for g in (sym,anti,dqFull)]
Msp=[sym,anti,dqFull]
def trI(M):
 V,E=M
 a=float(np.trace(V).real)
 u=float(inflate(np.sum(np.diag(E))+2.**-48*np.sum(ab0(np.diag(V)))))
 return d((a,u))
src=scalecomb(R,pack(q[1:]))
z=[d((0,0)) for _ in range(4)]
counts=0
for i,(r,dr,_) in enumerate(rr0):
 n=(i//12)+3; Wm=ivD((weight(n)-weight(5-n))/12)
 Pn=scalecomb(P,pack(r[1:]))
 fs=[scalecomb((F0[0][k],F0[1][k]),pack(q[1:])) for k in range(3)]
 direct=scalecomb(tuple(np.array([z[k] for z in fs]) for k in range(2)),pack(r[1:]))
 for j,dh in enumerate(HH):
  pol=(3*mu[j]**2-1)/2
  u=ivD(5*wg[j]*pol)*Wm
  d0=DB([zeroQ,zeroQ,dr,zeroQ,dh]);M0=A(idem(60),M(d0,K))
  f,pf,rinv,rdet=fact(M0);pf=d(pf)
  X=f(M(d0,src));Tsrc=A(src,M(K,X),-1)
  obs=diagmark(A(direct,M(Pn,X),-1));Y=pf*obs
  z[0]=z[0]+u*Y;counts+=1
  for k,Dd in enumerate(Msp):
   dX=f(M(Dd,Tsrc))
   dObs=diagmark(A(B(np.zeros((4,4))),M(Pn,dX),-1))
   ell=trI(f(Mdq[k]))*d((F(1,2),0))
   z[k+1]=z[k+1]+u*pf*(dObs+ell*obs)
assert counts==144 and z[0].l<=0<=z[0].h and z[1].l<=0<=z[1].h
assert olap(z[2],z[3])
gamma=z[2].div(ivD((I(2)/3)*q[0]*(1-q[0]**2)))
# Under actual scalar tilts, E[U_vec U_vec^t|q]
# = c1 I + (c0-c1) q_vec q_vec^t, with c0-c1=chi2(tilt40)^2/9.
R40=rad(0,ivf(40));ch=4*rad(2,ivf(40))/R40-1
R24=rad(0,ivf(24));rMom=(rad(1,ivf(24))-2*rad(3,ivf(24))+rad(5,ivf(24)))/R24
factor=ivD(ch**2*I(2)/27*rMom)
assert factor.l>0
moment=gamma*factor
c3=(8*rad(3,ivf(40))-4*rad(1,ivf(40)))/R40
qmom1=(rad(2,ivf(24))-2*rad(4,ivf(24))+rad(6,ivf(24)))/R24
factor1=ivD(c3*c3*qmom1/24)
assert factor1.l>0
moment1=gamma*factor1
assert moment.h<0 and moment1.h<0
print(json.dumps(dict(status='TRUE_NATIVE_FIRST_Q_KINETIC_INSERTION_FULL_QSW_SIGNED_SPIN2_MOMENT',
 q0_reference_display=mid(q[0]),original_fifth_h0_display=mid(x),complete_native_r_h_exact_axial_points=counts,
 native_zero_order_P2_control_display=fl(z[0]),native_linear_symmetric_delta_q_P2_control_display=fl(z[1]),
 native_linear_antisymmetric_delta_q_P2_display=fl(z[2]),native_linear_full_delta_q_P2_display=fl(z[3]),
 native_gamma_exact=intv(gamma),native_gamma_display=fl(gamma),positive_exact_full_qsw_factor_display=fl(factor),
 full_qsw_k0_native_linear_q_term_signed_exact=intv(moment),full_qsw_k0_native_linear_q_term_signed_display=fl(moment),
 full_qsw_k1_native_linear_q_term_signed_exact=intv(moment1),full_qsw_k1_native_linear_q_term_signed_display=fl(moment1),
 k0_term_scope='signed Taylor coefficient of native mark, delta_s=delta_w=0; all higher/mixed actual taylor sectors of complete physical moment remain',
 no_full_unscaled_g_inferred=True)))
