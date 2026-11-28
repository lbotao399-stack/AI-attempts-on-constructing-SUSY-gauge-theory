from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
p=Path('fifth-spin2-square-sw-moments.py')
assert sha256(p.read_bytes()).hexdigest()=='b543cfd493904dce700f68d84b8afa2a7398cca50ce0987984067a06b54f23f9'
T=p.read_text();exec(compile(T[:T.index('drivers=[]')],str(p),'exec'),globals())
unit=[[I(int(j==i))for j in range(3)]for i in range(3)]
Q=[[xq]+[pq*t for t in e]for e in unit]
Rs=[scalecomb(R,pack(q[1:]))for q in Q]
Fson=[]
for q in Q:
 fs=[scalecomb((F0[0][j],F0[1][j]),pack(q[1:]))for j in range(3)]
 Fson.append(tuple(np.array([z[k]for z in fs])for k in range(2)))
def split(slot,var):
 b=[zz]*5;b[slot]=delta(var);full=DB(b)
 Sx=M(B(np.eye(60)*0.5),A(full,tr(full)))
 return [Sx,A(full,Sx,-1)]
def sc(z,a):return z*d((a,0))
def om(P,X):return diagmark(A(B(np.zeros((4,4))),M(P,X),-1))
def dot(v,w):return sum(a*b for a,b in zip(v,w))
def cross(v,w):return [v[(j+1)%3]*w[(j+2)%3]-v[(j+2)%3]*w[(j+1)%3]for j in range(3)]
def test(n,a,b):return dot(n,a)*dot(n,b)-dot(a,b)/3
R40=rad(0,ivf(40));R24=rad(0,ivf(24))
RA=(R40-2*rad(2,ivf(40))+rad(4,ivf(40)))/R40
RB=(rad(2,ivf(40))-rad(4,ivf(40)))/R40
qtilt=(rad(1,ivf(24))-rad(3,ivf(24)))/R24
D_s=split(1,[xs,ps,I(0),I(0)]);SK=[M(t,K)for t in D_s]
cube=[[0,0],[0,1],[1,0],[1,1]]
Hcases=[]
for t,wr in [(-iv.sqrt(ivf(F(3,5))),F(5,18)),(I(0),F(4,9)),(iv.sqrt(ivf(F(3,5))),F(5,18))]:
 v=iv.sqrt(1-t*t);e=unit[0];ff=[t,v,I(0)];c=cross(ff,e)
 ww=[xs]+[ps*r for r in ff];W=split(3,ww);WK=[M(d,K)for d in W]
 Proj=[[None for _ in HH]for _ in unit]
 sex=[ps**2,xs*ps]
 for iq,k in enumerate(unit):
  ex,fx,cx=[cross(k,z)for z in (e,ff,c)]
  for j,(n,w,_) in enumerate(HH):
   u=lambda a,b:test(n,a,b)
   a0=RA*RA*(-t*u(c,k)+u(c,cx))+RA*RB*(u(e,ex)+u(ff,fx))
   a1=RB*RB*u(ff,k)+RA*RB*(-t*u(e,k)+u(e,cx)+u(c,ex))
   a2=RB*RB*u(e,k)+RA*RB*(-t*u(ff,k)+u(ff,cx)+u(c,fx))
   a3=RB*RB*(u(c,k)+u(e,fx)+u(ff,ex))
   Proj[iq][j]=[ivD(ivf(w*wr*F(-5,1))*qtilt*z/(pq*sex[i]*sex[l]))for z,(i,l) in zip([a0,a1,a2,a3],cube)]
 Hcases.append((W,WK,Proj))
total=[d((0,0))for _ in cube];ct=0
for i,(r,dr,_) in enumerate(rr0):
 m=i//12+3;Wm=ivD((weight(m)-weight(5-m))/12)
 Pn=scalecomb(P,pack(r[1:]));fs=[scalecomb(g,pack(r[1:]))for g in Fson]
 for j,(_,_,dh) in enumerate(HH):
  ct+=1;delta0=DB([zz,zz,dr,zz,dh]);f,pf,_,_=fact(A(idem(60),M(delta0,K)));pf=d(pf)
  Ys=[f(a)for a in SK];Ls=list(map(trI,Ys))
  prepare=[]
  for R0,fs0 in zip(Rs,fs):
   X=f(M(delta0,R0));T0=A(R0,M(K,X),-1);O0=diagmark(A(fs0,M(Pn,X),-1))
   Xs=[f(M(d,T0))for d in D_s];Os=[om(Pn,z)for z in Xs]
   prepare.append((T0,O0,Xs,Os))
  for W,WK,PW in Hcases:
   Yw=[f(a)for a in WK];Lw=list(map(trI,Yw))
   pp=[sc(Ls[a]*Lw[b],F(1,4))+sc(trI(M(Ys[a],Yw[b])),F(-1,2))for a,b in cube]
   for iq,(T0,O0,Xs,Os) in enumerate(prepare):
    Xw=[f(M(d,T0))for d in W];Ow=[om(Pn,x)for x in Xw]
    for k,(a,b) in enumerate(cube):
     Xsw=A(M(Ys[a],Xw[b]),M(Yw[b],Xs[a]))
     raw=pf*(sc(om(Pn,Xsw),-1)+sc(Ls[a]*Ow[b]+Lw[b]*Os[a],F(1,2))+pp[k]*O0)
     total[k]=total[k]+Wm*PW[iq][j][k]*raw
assert ct==936
sw=sum(total,d((0,0)));assert sw.l>0 or sw.h<0
p=Path('fifth-spin2-square-sw-moments.json')
assert sha256(p.read_bytes()).hexdigest()=='407aa5d336bab736f4b839f5a119dc3b7a0e8b79e078cb92ce71e170a6b85262'
Cprev=DI(*map(F,json.loads(p.read_text())['full_degree1_plus_five_quadratic_partial_exact']))
all2=Cprev+sw;assert all2.h<0
print(json.dumps(dict(status='NATIVE_MIXED_S_W_FULL_SPATIAL_K0_AND_COMPLETE_DEGREE2_SIGN',
 true_shared_r_h_base_factors=ct,exact_q_source_axes=3,exact_sw_relative_cosines=3,
 ordered_components=['SS','SA','AS','AA'],components_exact=list(map(intv,total)),components_display=list(map(fl,total)),
 native_full_spatial_s_times_w_k0_exact=intv(sw),native_full_spatial_s_times_w_k0_display=fl(sw),
 complete_first_plus_complete_second_degree_k0_exact=intv(all2),complete_first_plus_complete_second_degree_k0_display=fl(all2),
 all_higher_degree_ge3_needs_positive_cancellation_at_least_exact=str(-all2.h),
 native_full_kinetic_unscaled_sign_not_inferred=True)))
