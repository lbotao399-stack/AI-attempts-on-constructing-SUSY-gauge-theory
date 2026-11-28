from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
import json
p=Path('fifth-spin2-first-sw-moments.py')
assert sha256(p.read_bytes()).hexdigest()=='d450e22f6b1d96d4dc5424a1ea478694b7cb30d848a6205a1cefcc0d9f7fea70'
src=p.read_text();exec(compile(src[:src.index('D=[]')],str(p),'exec'),globals())
H=[]
for i in range(3):
 for e in (-1,1):
  v=[I(e if j==i else 0)for j in range(3)];H.append((v,F(1,21)))
for i in range(3):
 for e,f in product((-1,1),repeat=2):
  v=[I(0)]*3;v[(i+1)%3]=I(e)/iv.sqrt(I(2));v[(i+2)%3]=I(f)/iv.sqrt(I(2));H.append((v,F(4,105)))
for sign in product((-1,1),repeat=3):
 H.append(([I(e)/iv.sqrt(I(3))for e in sign],F(9,280)))
HH=[(n,w,delta([x]+[rh*z for z in n]))for n,w in H]
drivers=[]
for slot in (1,3):
 b=[zz]*5;b[slot]=di;full=DB(b)
 sym=M(B(np.eye(60)*0.5),A(full,tr(full))); anti=A(full,sym,-1)
 drivers += [[sym,anti]]
KD=[[M(v,K)for v in pair]for pair in drivers]
Q=[[xq,pq,I(0),I(0)],[xq,I(0),pq,I(0)]]
Rs=[scalecomb(R,pack(q[1:]))for q in Q]
Fson=[]
for q in Q:
 fs=[scalecomb((F0[0][k],F0[1][k]),pack(q[1:]))for k in range(3)]
 Fson.append(tuple(np.array([z[k] for z in fs])for k in range(2)))
def sc(z,a):return z*d((a,0))
def om(P,X):return diagmark(A(B(np.zeros((4,4))),M(P,X),-1))
def mat0():
 return [[d((0,0))for _ in range(3)]for _ in range(2)]
obs=[[mat0()for _ in range(2)]for _ in range(2)]
ct=0
for i,(r,dr,_) in enumerate(rr0):
 k=(i//12)+3;Wm=ivD((weight(k)-weight(5-k))/12)
 Pn=scalecomb(P,pack(r[1:]));fs=[scalecomb(f,pack(r[1:])) for f in Fson]
 for n,w,dh in HH:
  ct+=1
  probes=[(n[0]*n[1]),(n[1]*n[2]),(n[1]**2-I(1)/3)]
  wg=[ivD(z*ivf(w*F(15,2)))*Wm for z in probes]
  base=DB([zz,zz,dr,zz,dh]);f,pf,_,_=fact(A(idem(60),M(base,K)));pf=d(pf)
  YY=[[f(t)for t in D]for D in KD]
  TT=[[trI(t)for t in y]for y in YY]
  pSS=[[sc(L[j]*L[j],F(1,8))+sc(trI(M(Y[j],Y[j])),F(-1,4))for j in range(2)] for L,Y in zip(TT,YY)]
  pSA=[sc(L[0]*L[1],F(1,4))+sc(trI(M(Y[0],Y[1])),F(-1,2))for L,Y in zip(TT,YY)]
  for iq,R0 in enumerate(Rs):
   X=f(M(base,R0));Tsrc=A(R0,M(K,X),-1);O0=diagmark(A(fs[iq],M(Pn,X),-1))
   for j,D in enumerate(drivers):
    Y=YY[j];L=TT[j];xx=[f(M(v,Tsrc))for v in D];O=[om(Pn,v)for v in xx]
    vals=[pf*(sc(om(Pn,M(Y[l],xx[l])),-1)+sc(L[l]*O[l],F(1,2))+pSS[j][l]*O0)for l in range(2)]
    vals.append(pf*(sc(om(Pn,A(M(Y[0],xx[1]),M(Y[1],xx[0]))),-1)+sc(L[0]*O[1]+L[1]*O[0],F(1,2))+pSA[j]*O0))
    for m in range(2 if iq==0 else 1):
     ind=m if iq==0 else 2
     for k in range(3):obs[j][iq][m][k]=obs[j][iq][m][k]+wg[ind]*vals[k]
assert ct==936
R40=rad(0,ivf(40));R24=rad(0,ivf(24))
chi=4*rad(2,ivf(40))/R40-1; qmom=(rad(1,ivf(24))-rad(3,ivf(24)))/R24
r6=(R40-3*rad(2,ivf(40))+3*rad(4,ivf(40))-rad(6,ivf(40)))/R40
ar4=(rad(2,ivf(40))-2*rad(4,ivf(40))+rad(6,ivf(40)))/R40
fac_ss=ivD((-I(2)/3)*(chi/3)*qmom*r6)
fac_aa=ivD((-I(2)/3)*(chi/3)*qmom*ar4)
fac_sa=ivD(-(chi/3)*qmom*ar4)
allparts=[];summary=[]
for j in range(2):
 qper,qpar=obs[j]
 # qper[0] measures T12; qper[1] T23; qpar[0] T22.
 assert all(z.l<=0<=z.h for z in qper[0][:2]+qper[1][2:]+qpar[0][:2])
 betaSS=qper[1][0].div(ivD(pq*ps**4/2))
 betaAA=qper[1][1].div(ivD(xs*xs*pq*ps**2/2))
 alpha=qper[0][2].div(ivD(xs*pq*ps**3/2))
 eta=qpar[0][2].div(ivD((I(2)/3)*xs*pq*ps**3))+sc(alpha,-1)
 summary.append(list(map(fl,[betaSS,betaAA,alpha,eta])))
 allparts.append([fac_ss*betaSS,fac_aa*betaAA,fac_sa*(sc(alpha,F(10,9))+sc(eta,F(4,9)))])
sum_terms=[sum(z,d((0,0)))for z in allparts]
assert all(z.l>0 or z.h<0 for z in sum_terms)
P0=Path('fifth-spin2-mixed-qw-moment.json')
assert sha256(P0.read_bytes()).hexdigest()=='c2ffb676ade24e8020f7c24d24903790783e2f7fbcc54a9814dd0283b65a3d53'
cur=DI(*map(F,json.loads(P0.read_text())['full_degree1_plus_q2_qs_qw_exact']))
out=cur+sum(sum_terms,d((0,0)));assert out.h<0
print(json.dumps(dict(status='NATIVE_TRUE_S2_W2_K0_COMPLETE_SPATIAL_MOMENTS',
 r_h_base_factors=ct,shared_q_orth_and_parallel_actual_source=True,
 kinetic_links=['spatial_s_slot1','temporal_w_slot3'],
 exact_inferred_tensor_coordinates_betaSS_betaAA_alpha_eta=summary,
 genuine_zero_cross_controls_display=[[fl(z)for z in a[0][0][:2]+a[0][1][2:]+a[1][0][:2]]for a in obs],
 exact_SS_AA_SA_subcolumns_display=[[fl(a)for a in z]for z in allparts],
 full_spatial_s2_w2_moments_exact=list(map(intv,sum_terms)),full_spatial_s2_w2_moments_display=list(map(fl,sum_terms)),
 full_degree1_plus_five_quadratic_partial_exact=intv(out),full_degree1_plus_five_quadratic_partial_display=fl(out),
 remaining_quadratic=['s*w'],all_higher_unknown=True,needed_positive_remainder_for_cancellation_gt=str(-out.h))))
