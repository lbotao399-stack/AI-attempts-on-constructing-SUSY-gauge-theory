from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
import json
p=Path('fifth-spin2-first-q-moment.py')
assert sha256(p.read_bytes()).hexdigest()=='6e2e590f6af0f2e0720ecc25a8194210eeff91a8ba0c6ed73d8bf3aec33028ec'
txt=p.read_text();exec(compile(txt[:txt.index('qnorm=')].rsplit('rh=',1)[0],str(p),'exec'),globals())
# Exact Cartesian q and s radial representatives; polar t = cos(e,f) integrated exactly.
xq=ivf(F(5,8));xs=ivf(F(9,16));pq=iv.sqrt(1-xq*xq);ps=iv.sqrt(1-xs*xs)
q=[xq,pq,I(0),I(0)];rh=iv.sqrt(1-x*x)
zt=delta([I(1),I(0),I(0),I(0)])
def split(j,g):
 ds=[zt]*5;ds[j]=delta(g); full=DB(ds)
 sym=M(B(np.eye(60)*0.5),A(full,tr(full)));return sym,A(full,sym,-1)
DQ=split(0,q)
def slo(Y):
 V,E=Y; value=float(np.trace(V).real)
 er=float(inflate(np.sum(np.diag(E))+2.**-48*np.sum(ab0(np.diag(V)))))
 return d((value,er))
def sc(x,a):return x*d((a,0))
def obs1(P,X):return diagmark(A(B(np.zeros((4,4))),M(P,X),-1))
src=scalecomb(R,pack(q[1:]))
# Genuine exact degree-six Lebedev moments.
for a,b,c in product(range(4),repeat=3):
 if a+b+c>3:continue
 def df(n):return 1 if n<1 else (2*n-1)*df(n-1)
 raw=(F(2,21)*sum(int(all(v==0 for j,v in enumerate((a,b,c)) if j!=i))for i in range(3))+
      F(16,105*2**(a+b+c))*sum(int(i==0)for i in (a,b,c))+F(72,280*3**(a+b+c)))
 assert raw==F(df(a)*df(b)*df(c),df(a+b+c+1))
U=[]
for i in range(3):
 for sign in (-1,1):
  n=[I(sign if j==i else 0)for j in range(3)];U.append((n,F(1,21)))
for i in range(3):
 for a,b in product((-1,1),repeat=2):
  n=[I(0)]*3;n[(i+1)%3]=I(a)/iv.sqrt(I(2));n[(i+2)%3]=I(b)/iv.sqrt(I(2));U.append((n,F(4,105)))
for a in product((-1,1),repeat=3):
 U.append(([I(w)/iv.sqrt(I(3))for w in a],F(9,280)))
H=[(v,w,delta([x]+[rh*z for z in v])) for v,w in U]
G=[];sqrt35=iv.sqrt(ivf(F(3,5)))
# Channel lineage list = kinetic part indices q,s; b_i,b_j among f,e,cross=e×f.
spec=[(0,0,0,2),(0,1,0,1),(1,0,0,0),(1,0,1,1),(1,0,2,2),(1,1,1,2)]
R40=rad(0,ivf(40));R24=rad(0,ivf(24))
Rqa=(rad(1,ivf(24))-2*rad(3,ivf(24))+rad(5,ivf(24)))/R24
Rqb=(rad(3,ivf(24))-rad(5,ivf(24)))/R24
Rsa=(rad(2,ivf(40))-rad(4,ivf(40)))/R40
Rsb=(R40-2*rad(2,ivf(40))+rad(4,ivf(40)))/R40
ch=4*rad(2,ivf(40))/R40-1
radials=[-2*Rqa*Rsb,-2*Rqa*Rsa,Rqb*Rsb,Rqa*Rsa,Rqa*Rsb,2*Rqa*Rsa]
scaleq=[pq**3,xq*pq**2];scales=[ps**2,xs*ps]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
for t,tw in [(-sqrt35,F(5,18)),(I(0),F(4,9)),(sqrt35,F(5,18))]:
 p=iv.sqrt(1-t*t);unit=[[t,p,I(0)],[I(1),I(0),I(0)],[I(0),I(0),p]]
 sv=[xs,ps*t,ps*p,I(0)];DS=split(1,sv)
 weights=[]
 for h,w,_ in H:
  wts=[]
  for spec_idx,(i,j,k,l) in enumerate(spec):
   value=(dot(h,unit[k])*dot(h,unit[l])-dot(unit[k],unit[l])/3)*ivf(w*tw*F(15,2))
   wts.append(ivD(value*radials[spec_idx]*(ch/3)/(scaleq[i]*scales[j])))
  weights.append(wts)
 G.append((DS,[M(d,K)for d in DS],weights))
QD=[M(d,K)for d in DQ]
total=[d((0,0))for _ in spec];ct=0
def intro(f,D,KD,t):
 z=f(M(D,t));Y=f(KD);return z,Y,slo(Y)
for l,(r,dr,_) in enumerate(rr0):
 m=(l//12)+3;Wm=ivD((weight(m)-weight(5-m))/12)
 Pn=scalecomb(P,pack(r[1:]))
 fs=[scalecomb((F0[0][j],F0[1][j]),pack(q[1:]))for j in range(3)]
 direct=scalecomb(tuple(np.array([z[j] for z in fs]) for j in range(2)),pack(r[1:]))
 for h,(_,_,dh) in enumerate(H):
  ct+=1
  d0=DB([zt,zt,dr,zt,dh]);M0=A(idem(60),M(d0,K))
  f,pf,_,_=fact(M0);pf=d(pf)
  X=f(M(d0,src));T=A(src,M(K,X),-1)
  o=diagmark(A(direct,M(Pn,X),-1))
  Q=[intro(f,ds,kd,T)for ds,kd in zip(DQ,QD)]
  for DS,SD,W in G:
   Slist=[intro(f,ds,kd,T)for ds,kd in zip(DS,SD)]
   vals={}
   for k,(i,j,_,_) in enumerate(spec):
    if (i,j) not in vals:
     Xq,Yq,Lq=Q[i];Xs,Ys,Ls=Slist[j]
     XSQ=A(M(Yq,Xs),M(Ys,Xq))
     op=sc(obs1(Pn,XSQ),-1)
     pp=sc(Lq*Ls,F(1,4))+sc(slo(M(Yq,Ys)),F(-1,2))
     vals[i,j]=pf*(op+sc(Lq*obs1(Pn,Xs)+Ls*obs1(Pn,Xq),F(1,2))+pp*o)
    total[k]=total[k]+W[h][k]*Wm*vals[i,j]
assert ct==936
sm=sum(total,d((0,0)))
assert sm.l>0 or sm.h<0
p=Path('fifth-spin2-first-sw-moments.json')
assert sha256(p.read_bytes()).hexdigest()=='0beb3fd97c3623f55ce379dd00a4396fb7892281ec006b3393e2d6bc1952275c'
first=DI(*map(F,json.loads(p.read_text())['full_qsw_k0_all_first_q_s_w_sum_exact']))
p=Path('fifth-spin2-second-q-moment.json')
assert sha256(p.read_bytes()).hexdigest()=='c365af6c534353cfddb92f8de1aac8ed2fd54c0a447b21062c10f77fbc725dc2'
second=DI(*map(F,json.loads(p.read_text())['full_qsw_k0_native_second_q_moment_exact']))
out=first+second+sm
print(json.dumps(dict(status='NATIVE_TRUE_MIXED_Q_S_KINETIC_COMPLETE_SPATIAL_K0',
 physical_r_h_base_factors=ct,exact_polar_cos_qs_nodes=3,reused_native_mixed_cell_groups=ct*3,
 component_labels=['qS_sS_fc','qS_sA_fe','qA_sS_ff','qA_sS_ee','qA_sS_cc','qA_sA_ec'],
 native_mixed_qs_6_components_display=list(map(fl,total)),native_mixed_qs_6_components_exact=list(map(intv,total)),
 full_qsw_k0_mixed_qs_exact=intv(sm),full_qsw_k0_mixed_qs_display=fl(sm),
 first_plus_second_q_plus_mixed_qs_display=fl(out),
 other_degree2_sectors_and_ge3_still_unpaid=True)))
