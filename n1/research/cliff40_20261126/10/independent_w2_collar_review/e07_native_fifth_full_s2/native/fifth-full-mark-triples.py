from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
import json
p=Path('middle-cert-nodes.py')
assert sha256(p.read_bytes()).hexdigest()=='aaea11973ee556bc0eda72c54aeaab0ea039db1db75e00d719e5da4bbacb6578'
s=p.read_text()
s=s[:s.index("\nd=json.loads(Path('middle-reduction.json')")]
s=s.replace("B0=raw['B0'];B3=raw['B3'];I=c['I'];C=c['C'];iv=c['iv']; exact=c['exact']","""B0=raw['B0'];B3=raw['B3'];I=c['I'];C=c['C'];iv=c['iv']; exact=c['exact']
g=c['env']; h0=int(g['plus'][int(g['src'][0]),1]);h1=int(g['plus'][h0,0]);J=list(map(int,g['I']))
assert g['x'][h0].tolist()==[0,1,0,0] and h0 in J and h1 in J
for f,(u,v) in enumerate([(h0,h1),(h1,h0)]):
 for spin in ([2,3] if f==0 else [0,1]):
  for co in range(3):
   ll.append([(12*J.index(u)+3*spin+co,C(1))])
   rr.append([(12*J.index(v)+3*spin+co,C(1))])""")
s=s.replace('E48=np.eye(48)','E48=np.eye(60)').replace('np.zeros((48,48)','np.zeros((60,60)').replace('np.arange(48)','np.arange(60)')
s=s.replace('def cert(q,s,r,w,d_q,d_s,d_r,d_w):','def cert(q,s,r,w,h,d_q,d_s,d_r,d_w,d_h):').replace('DB([d_q,d_s,d_r,d_w])','DB([d_q,d_s,d_r,d_w,d_h])')
s=s.replace('24*qdet/(1-24*qdet)','30*qdet/(1-30*qdet)').replace('return z,float(e),float(qdet),float(eX)','return z,float(e),float(qdet),float(eX),float(pf),float(rpf)')
exec(compile(s,str(p),'exec'),globals())
from check import I as DI
def bm(q,v):
 a,b,c,d=q;x,y,z,t=v
 return [a*x-b*y-c*z-d*t,a*y+b*x+c*t-d*z,a*z-b*t+c*x+d*y,a*t+b*z-c*y+d*x]
def conj(q):return [q[0],-q[1],-q[2],-q[3]]
def rad(k,T):
 P=I(0);a=I(1)
 for j in range(182):
  P+=a*ivf(haar(k+j))
  a*=T/(j+1)
 er=a/(1-T/183)
 return P+I([0,er.b])
def getkap(q,s,w):
 u=bm(bm(conj(q),w),s)
 H=[3+u[0]]+u[1:];hh=iv.sqrt(sum(x*x for x in H))
 assert hh.a>1 and hh.b<5
 return [x/hh for x in H],8*hh
Y=[F(0),F(1,4),F(1)]
def coef_rad(T):
 a=rad(0,T);b=rad(2,T)/a;c=rad(4,T)/a;out=[]
 for j,y in enumerate(Y):
  P=[F(1)]
  for k,t in enumerate(Y):
   if k==j:continue
   h=[F(0)]*(len(P)+1)
   for i,z in enumerate(P):h[i]-=t*z/(y-t);h[i+1]+=z/(y-t)
   P=h
  out.append(ivf(P[0])+ivf(P[1])*b+ivf(P[2])*c)
 assert sum(out).a<=1<=sum(out).b
 return out
def d(k):
 z,e=k
 return DI(F(z)-F(e),F(z)+F(e))
def ivD(k):return DI(exact(k.a),exact(k.b))
def radmean(A):
 return sum(A,DI(0))*DI(F(1,len(A)))
Bpath=Path('allw-bank.jsonl')
assert sha256(Bpath.read_bytes()).hexdigest()=='dedac4073d3d759760a4716e21820e0153336618660f443c5a5d3f33aece3d49'
bank={b['index']:b for b in [json.loads(l) for l in Bpath.read_text().splitlines()]}
for j,z,sgn in [(0,F(3,5),1),(1,F(3,5),1),(7,F(3,5),-1),(3,F(7,25),1),(9,F(7,25),-1)]:
 row=bank[j]; x=row['point_numerators_den16']; q,ss=sample_qs(x);s=ss[0 if sgn>0 else 1]
 t=F(4,5) if z==F(3,5) else F(24,25);w=[ivf(z),ivf(t),I(0),I(0)]
 axis,T=getkap(q,s,w); wr=coef_rad(T)
 qs=[delta(v) for v in [q,s,w]]
 vmark=[];vden=[];num=0;max_rad=0
 for u,ng in [(F(0),dirs[6:]),(F(1,2),dirs),(F(1),[[I(0)]*3])]:
  # dirs have ordering j=0..2 then sign z then sign t. At y=0
  # select first/second pairs per cyclic block, not arbitrary duplicate antipodes.
  if u==0:ng=[dirs[i] for i in [0,1,4,5,8,9]]
  raw=[];den=[]
  for ang in ng:
   un=ivf(u);rad0=iv.sqrt(1-un*un)
   v=bm(axis,[un]+[rad0*g for g in ang]);dh=delta(v)
   s0=DI(0);d0=DI(0)
   for r,dr,(rw,re) in rr0:
    mr,me,_,_,pf,pe=cert(q,s,r,w,v,qs[0],qs[1],dr,qs[2],dh)
    rho=d((2*float(rw.real),2*float(re)))
    s0=s0+rho*d((mr,me));d0=d0+rho*d((pf,pe));num+=1
    max_rad=max(max_rad,me,pe)
   raw.append(s0);den.append(d0)
  vmark.append(radmean(raw));vden.append(radmean(den))
 H=sum((ivD(w0)*a for w0,a in zip(wr,vmark)),DI(0))
 Z=sum((ivD(w0)*a for w0,a in zip(wr,vden)),DI(0))
 out=H.div(Z)
 theta=[str(z),str(t)]
 idx=row['w_nodes'].index(theta)
 old=row['by_angle_raw_branch_dyadic_center_radius'][idx][0][0 if sgn>0 else 1]
 old=d((F(old[0]),F(old[1])))
 def s0(x):return [str(x.l),str(x.h)]
 def f0(x):return [float(x.l),float(x.h)]
 stat='positive' if H.l>0 else 'negative' if H.h<0 else 'unresolved'
 print(json.dumps(dict(status='TRUE_COMPLETE_H_SU2_MARKED_AT_PINNED_ACTIVE_Q_S_W_TRIPLE_ONLY',original_bank_idx=j,
 physical_qs_numerators_den16=x,w_rational_pair=theta,c_branch=sgn,
 pole_reference_h_plus_I_mark_display=f0(old),true_h_tilt_kappa_display=f0(ivD(T)),
 h_direction_count=19,r_nodes_per_direction=36,total_directed_60_port_points=num,
 full_conditional_r_h_marked_raw_exact=s0(H),full_conditional_r_h_marked_raw_display=f0(H),
 full_conditional_r_h_unmarked_exact=s0(Z),full_conditional_r_h_unmarked_display=f0(Z),
 same_law_conditional_normalized_exact=s0(out),same_law_conditional_normalized_display=f0(out),
 mark_radial_averaged3_exact=[s0(v) for v in vmark],unmarked_radial_averaged3_exact=[s0(v) for v in vden],
 original_h_radial_weights_exact=[s0(ivD(v)) for v in wr],
 sign=stat,all_other_q_s_w_integrated_sign_not_decided=True)),flush=True)
