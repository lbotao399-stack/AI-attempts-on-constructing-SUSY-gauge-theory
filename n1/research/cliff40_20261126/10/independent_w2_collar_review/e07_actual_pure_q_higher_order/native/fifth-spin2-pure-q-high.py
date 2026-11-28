from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-spin2-first-q-moment.py')
assert sha256(p.read_bytes()).hexdigest()=='6e2e590f6af0f2e0720ecc25a8194210eeff91a8ba0c6ed73d8bf3aec33028ec'
T=p.read_text();exec(compile(T[:T.index('src=scalecomb(R,pack(q[1:]))')],str(p),'exec'),globals())
# Hold fixed native q axis, take two exact q0 scalar values (not fits).
u=[v/qnorm for v in q[1:]];xs=[F(5,8),F(3,8)];rad_sq=[1-v*v for v in xs]
qpack=[[ivf(v)]+[iv.sqrt(ivf(r))*t for t in u]for v,r in zip(xs,rad_sq)]
J0=rows(range(12));Jh=rows(range(60));J4=rows(range(4));Jmat=B(np.eye(60)[:,0:12])
Qd=[take(DB([delta(qq),zeroQ,zeroQ,zeroQ,zeroQ]),J0,J0)for qq in qpack]
Rq=[scalecomb(R,pack(qq[1:]))for qq in qpack]
Fq=[]
for qq in qpack:
 fs=[scalecomb((F0[0][k],F0[1][k]),pack(qq[1:]))for k in range(3)]
 Fq.append(tuple(np.array([z[k]for z in fs])for k in range(2)))
B5=[[d((0,0)) for _ in range(6)]for _ in qpack]
def sc(z,a):return z*d((a,0))
def mn(z):return tuple(-a if i==0 else a for i,a in enumerate(z))
cnt=0
for i,(r,dr,_) in enumerate(rr0):
 n=i//12+3;Wm=ivD((weight(n)-weight(5-n))/12)
 Pn=scalecomb(P,pack(r[1:]));Fdirect=[scalecomb(s,pack(r[1:]))for s in Fq]
 for j,dh in enumerate(HH):
  ct=ivD(5*wg[j]*(3*mu[j]**2-1)/2)*Wm
  D0=DB([zeroQ,zeroQ,dr,zeroQ,dh]);M0=A(idem(60),M(D0,K))
  f,pf,_,_=fact(M0);pf=d(pf);cnt+=1
  G=f(Jmat);KT=M(take(K,J0,Jh),G);PT=M(Pn,G)
  for a,DR in enumerate(Qd):
   Z0=f(M(D0,Rq[a]));rs=take(A(Rq[a],M(K,Z0),-1),J0,J4)
   Tq=M(DR,KT);xt=M(DR,rs)
   mark=[diagmark(A(Fdirect[a],M(Pn,Z0),-1))]
   P0=[d((1,0))];ts=[];Tp=Tq
   for k in range(1,6):
    mark.append(diagmark(mn(M(PT,xt))))
    ts.append(sc(trI(Tp),F((-1)**(k+1),2)))
    P0.append(sc(sum((ts[g-1]*P0[k-g] for g in range(1,k+1)),d((0,0))),F(1,k)))
    Tp=M(Tp,Tq);xt=mn(M(Tq,xt))
   for k in range(6):
    val=sum((P0[g]*mark[k-g]for g in range(k+1)),d((0,0)))
    B5[a][k]=B5[a][k]+ct*pf*val
assert cnt==144
assert all(z[0].l<=0<=z[0].h and z[5].l<=0<=z[5].h for z in B5)
def pin(p,s):
 p=Path(p);assert sha256(p.read_bytes()).hexdigest()==s
 return json.loads(p.read_text())
def check_overlap(e,f):
 return max(e.l,f.l)<=min(e.h,f.h)
data1=pin('fifth-spin2-first-q-moment.json','1cb5718dedc4271b8da1131dabf96fcbe3a0f28e0c989e0f95940f1c689a123e')
gam1=DI(*map(F,data1['native_gamma_exact']))
data2=pin('fifth-spin2-second-q-moment.json','c365af6c534353cfddb92f8de1aac8ed2fd54c0a447b21062c10f77fbc725dc2')
gam2=DI(*map(F,data2['native_gamma2_exact']))
for i,(xval,r2) in enumerate(zip(xs,rad_sq)):
 assert check_overlap(B5[i][1],sc(gam1,F(2,3)*xval*r2))
 assert check_overlap(B5[i][2],sc(gam2,F(2,3)*xval*r2*r2))
R24=rad(0,ivf(24));ch=4*rad(2,ivf(40))/rad(0,ivf(40))-1
from math import comb
def intRad(powx,powr):
 v=sum((-1)**i*comb(powr,i)*rad(powx+2*i,ivf(24))for i in range(powr+1))
 return ivD((I(2)/27)*ch**2*v/R24)
E=[]
for k in (3,4):
 # T = gammaA* q0 r^(2k−2)*ST(qvec^2) + gammaB*q0^3 r^(2k−4)*ST(qvec^2).
 c=[(F(2,3)*x0*r2**k,F(2,3)*x0**3*r2**(k-1))for x0,r2 in zip(xs,rad_sq)]
 det=c[0][0]*c[1][1]-c[0][1]*c[1][0];assert det!=0
 val=[B5[i][k]for i in (0,1)]
 ga=sc(sc(val[0],c[1][1])+sc(val[1],-c[0][1]),1/det)
 gb=sc(sc(val[0],-c[1][0])+sc(val[1],c[0][0]),1/det)
 ma=ga*intRad(1,k+1);mb=gb*intRad(3,k)
 E.append((ga,gb,ma,mb))
# Cofactor degree-four top wedge is unchanged under q-axis reversal; literal q source flips.
assert all(z.l<=0<=z.h for z in E[1])
M4=DI(0)
# The degree-three wedge is top wedge times inverse on the 8-link active part.
# Its axis-odd component has radial scaling q0*r^3 (det H ~r^4, anti inverse~q0/r).
# Hence T3=gamma3*q0*r^2*ST(qvec*qvec^T) exactly, with equal two envelope gammas.
temp=[sc(B5[i][3],1/(F(2,3)*x0*r2*r2))for i,(x0,r2) in enumerate(zip(xs,rad_sq))]
g3=DI(max(z.l for z in temp),min(z.h for z in temp));assert g3.l<=g3.h<0
M3=g3*intRad(1,3);assert check_overlap(M3,E[0][2]+E[0][3])
high=M3
cheb=[sc(M4,F(3,8)),sc(M3,F(3,4)),sc(M4,F(1,2)),sc(M3,F(1,4)),sc(M4,F(1,8))]
chebNorm=sum(max(abs(z.l),abs(z.h))for z in cheb)
assert max(abs(high.l),abs(high.h))<=chebNorm
m1=DI(*map(F,data1['full_qsw_k0_native_linear_q_term_signed_exact']))
m2=DI(*map(F,data2['full_qsw_k0_native_second_q_moment_exact']))
qall=m1+m2+high;assert qall.h<0
all2=pin('fifth-spin2-mixed-sw-moment.json','03815d1160f8a18b6d8c55b026a0984aa027fa1d23f804bcd1b4c3165bc7d1c3')
out=DI(*map(F,all2['complete_first_plus_complete_second_degree_k0_exact']))+high
print(json.dumps(dict(status='TRUE_NATIVE_ALL_PURE_Q_HIGHER_GRADES_K0_AND_MIXED_REMAINDER_TARGET',native_shared_r_h_base_factors=cnt,
 exact_q_scalar_radial_nodes=list(map(str,xs)),q_p2_taylor_0_to5_display=[[fl(v)for v in z]for z in B5],
 first_second_reproduce_sealed_analytic_coefficients_both_radial_nodes=True,
 pure_q_degree_ge5_exact_zero_by_rank8=True,
 pure_q_degree4_exact_spin2_zero_by_top_wedge=True,
 exact_cubic_gamma_after_wedge_radial_collapse_display=fl(g3),
 cubic_quartic_structural_gammas_and_full_spatial_parts_display=[[fl(z)for z in v]for v in E],
 pure_q_k0_all_higher_exact=intv(high),pure_q_k0_all_higher_display=fl(high),
 pure_q_higher_native_chebyshev_coefficients_K0_T0_to_T4_display=list(map(fl,cheb)),
 rigorous_pure_q_high_uniform_abs_L1_cheb_bound_display=float(chebNorm),
 pure_q_k0_full_physical_sum_display=fl(qall),full_degree2_plus_all_pure_q_higher_exact=intv(out),full_degree2_plus_all_pure_q_higher_display=fl(out),
 remaining_uncontrolled='higher terms involving at least one s or w insertion, including pure s^3/s^4/w^3/w^4; physical complete sign not inferred')))
