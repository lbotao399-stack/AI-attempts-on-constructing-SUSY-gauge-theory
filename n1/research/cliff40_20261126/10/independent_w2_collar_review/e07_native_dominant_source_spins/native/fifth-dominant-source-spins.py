from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
import numpy as np
p=Path('fifth-base36-tilted-r.py')
assert sha256(p.read_bytes()).hexdigest()=='291c79344930ce507e227e91ed148474000b6274c36cb200506507cba7e892f9'
t=p.read_text();exec(compile(t[:t.index('Hdeck=[]')],str(p),'exec'),globals())
D=Path('fifth-angle-gauss15.json');assert sha256(D.read_bytes()).hexdigest()=='30f36c3396e26867e892637e5256daacf15456574404d353ea49b38fb1c77a0e'
x=ivf(F(json.loads(D.read_text())['theta_node_parameter_x_exact'][12]))
rh0=iv.sqrt(1-x*x)
# Native shared exponent Re(w s h^-1 q^-1)=(q^-1*w*s) dot h.
U=bm(bm(conj(q),w),s);alpha=iv.sqrt(sum(u*u for u in U[1:]));assert alpha.a>0
lev=[v/alpha for v in U[1:]];bv,cv,_=trans(lev)
kappa=8*rh0*alpha;shared0=8*U[0]*x
def Leg(n,x):
 if n==0:return I(1)
 a,b=I(1),x
 for j in range(1,n):a,b=b,((2*j+1)*x*b-j*a)/(j+1)
 return b
c=iv.sqrt(I(70))
aa=iv.sqrt((35-2*c)/63);bb=iv.sqrt((35+2*c)/63)
mu=[-bb,-aa,I(0),aa,bb]
W=[1/((1-m*m)*((315*m**4-210*m*m+15)/8)**2) for m in mu]
assert sum(W).a<=1<=sum(W).b
H=[]
for j,m in enumerate(mu):
 for k in range(5):
  ph=2*iv.pi*k/5;rho=iv.sqrt(1-m*m)
  n=[m*lev[i]+rho*(iv.cos(ph)*bv[i]+iv.sin(ph)*cv[i]) for i in range(3)]
  h=[x]+[rh0*z for z in n]
  H.append((j,k,n,h,delta(h)))
def Tboth(ax,hh):
 br,cr,_=trans(ax);bh,ch,_=trans(hh)
 t=[[I(0) for _ in range(16)] for _ in range(24)]
 for m,(b,c) in enumerate([(br,cr),(bh,ch)]):
  for k in range(4):
   for j in range(3):
    t[m*12+k*3+j][m*8+2*k]=b[j]
    t[m*12+k*3+j][m*8+2*k+1]=c[j]
 return pack(t)
def enc(x):return list(map(str,[x.l,x.h]))
def fl(x):return list(map(float,[x.l,x.h]))
def mul(X,Y):return X*Y
Ms=[d((0,0)) for _ in H];Ps=[d((0,0)) for _ in H]
counts=[0]*len(H);direct=0;max_q=0;max_R=0
Eweights=d((0,0))
for l,(r,dr,_) in enumerate(rr0):
 n=(l//12)+3; Wm=ivD((weight(n)-weight(5-n))/12);Wp=ivD((weight(n)+weight(5-n))/12)
 Eweights=Eweights+Wp
 Pn=scalecomb(P,pack(r[1:]));Pr=take(Pn,all4,Aidx)
 Pd=A(take(Pn,all4,Cidx),M(Pr,Jfull),-1)
 foo=[scalecomb((F0[0][k],F0[1][k]),pack(q[1:])) for k in range(3)]
 fn=scalecomb(tuple(np.array([z[k] for z in foo]) for k in range(2)),pack(r[1:]))
 fd=A(fn,M(Pr,Xa),-1)
 for g,(j,k,n,h,dh) in enumerate(H):
  T=Tboth(dirs[l%12],n);T0=tr(T)
  KK=M(M(T0,EE),T);Rb=M(T0,RR);PP=M(Pd,T)
  Db=M(M(T0,take(DB([qdelta,sdelta,dr,wdelta,dh]),Cidx,Cidx)),T)
  f,pb,pres,qr=fact(A(idem(16),M(Db,KK)))
  pn=d(pa)*d(pb); Z=pn*diagmark(A(fd,M(PP,f(M(Db,Rb))),-1))
  Ms[g]=Ms[g]+Wm*Z;Ps[g]=Ps[g]+Wp*pn;counts[g]+=1;max_q=max(max_q,qr);max_R=max(max_R,pres)
  if k==0:
   raw,e,_,_,pv,pe=cert(q,s,r,w,h,qdelta,sdelta,dr,wdelta,dh)
   assert olap(Z,d((raw,e))) and olap(pn,d((pv,pe)));direct+=1
assert Eweights.l<=1<=Eweights.h and all(n==36 for n in counts)
Pmarks=[];Ppfs=[];direct_m=d((0,0));direct_p=d((0,0))
def et(L):
 # Tilted E[P_L(mu)] E w.r.t. uniform [-1,1], Taylor exact via moment of mu
 out=I(0);term=I(1)
 def LM(n,k):
  if n==0:return F(1,k+1) if k%2==0 else F(0)
  if n==1:return LM(0,k+1)
  return (F(2*n-1)*LM(n-1,k+1)-F(n-1)*LM(n-2,k))/n
 for j in range(95):
  out+=term*ivf(LM(L,j));term*=kappa/(j+1)
 rad=term/(1-kappa/96)
 return ivD(out+I([-rad.b,rad.b]))
J=[et(l) for l in range(5)]
for l in range(5):
 NN=d((0,0));DD=d((0,0))
 for g,(j,k,n,h,dh) in enumerate(H):
  v=ivD(W[j]*Leg(l,mu[j])*(2*l+1)/5)
  NN=NN+v*Ms[g];DD=DD+v*Ps[g]
 Pmarks.append(NN);Ppfs.append(DD)
parts=[a*b for a,b in zip(Pmarks,J)];pP=[a*b for a,b in zip(Ppfs,J)]
N=sum(parts,d((0,0)));Z=sum(pP,d((0,0)));assert Z.l>0
assert any((p.l>0 or p.h<0) for p in parts[1:])
print(json.dumps(dict(status='NATIVE_SOURCE_SPIN0_TO4_CONTRACTION_EXACT_R_AND_H_DIRECTION_FIXED_QSW_AND_H0',
 fixed_qsw_bank_index=0,h_radial_scalar_display=mid(x),shared_h_direction_kappa=fl(ivD(kappa)),shared_common_factor_dropped='exp(8 U0 h0), cancels in normalized ratio',
 r_points=36,h_orientations=25,small_native_tests=sum(counts),independent_direct60_verified=direct,
 native_mark_Legendre_coeff_exact=list(map(enc,Pmarks)),native_pf_Legendre_coeff_exact=list(map(enc,Ppfs)),
 native_mark_spin_contributions_exact=list(map(enc,parts)),native_pf_spin_contributions_exact=list(map(enc,pP)),
 native_mark_spin_contributions_display=list(map(fl,parts)),native_pf_spin_contributions_display=list(map(fl,pP)),
 unknown_outer_spatial_and_radial_measure=True,conditional_true_tilted_spin_normalized_interval=fl(N.div(Z)),
 max_reduced_inverse_residual=max_R,max_reduced_determinant_residual=max_q)))
