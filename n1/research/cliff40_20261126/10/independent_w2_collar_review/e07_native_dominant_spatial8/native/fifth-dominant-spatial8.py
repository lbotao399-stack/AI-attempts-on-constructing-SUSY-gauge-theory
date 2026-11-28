from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json,time
import numpy as np
p=Path('fifth-base36-pilot.py')
assert sha256(p.read_bytes()).hexdigest()=='c84cd54bfcb2a53ebbf25e7898ab863b872d5c33bd6086d3087f518e75581cf3'
t=p.read_text();exec(compile(t[:t.index('row=bank[0]')],str(p),'exec'),globals())
p=Path('fifth-base36-tilted-r.py')
assert sha256(p.read_bytes()).hexdigest()=='291c79344930ce507e227e91ed148474000b6274c36cb200506507cba7e892f9'
t=p.read_text();exec(compile(t[t.index('def tr(z):'):t.index('Kca=')],str(p),'exec'),globals())
def positive_qs(xx):
 x,a,y,b,d=map(lambda j:F(j,16),xx)
 qrad=1-x*x-a*a;srad=1-y*y-b*b
 assert qrad>0 and srad>0 and qrad*srad>d*d
def wquat(v):
 n=sum(x*x for x in v);return [(1-n)/(1+n)]+[2*x/(1+n) for x in v]
deck=[
 ('a0',[10,10,9,9,-3],1,[F(1,2),0,0]),
 ('a1',[-10,8,10,7,-5],-1,[0,F(1,2),0]),
 ('n0',[9,5,-4,6,3],1,[F(1,4),F(1,3),0]),
 ('n1',[-6,2,5,-3,4],-1,[0,F(1,3),F(1,4)]),
 ('n2',[7,-7,4,8,-4],1,[F(-1,2),F(1,3),0]),
 ('n3',[13,2,6,3,4],-1,[F(3,8),0,F(1,5)]),
 ('n4',[-8,11,-6,-2,1],1,[F(3,4),F(1,8),F(-1,3)]),
 ('n5',[4,-1,9,-10,2],-1,[F(-1,4),F(4,5),F(1,3)]),
]
assert len({tuple(a[1]) for a in deck})==8
assert all(tuple(a[1]) not in {tuple(b['point_numerators_den16']) for b in bank.values()} for a in deck[2:])
def rank_seed():
 basis=[]
 for tag,v,par,U in deck:
  x,a,y,b,_=[F(j,16) for j in v];w=wquat(U);z,h=w[0:2]
  basis.append([x*(1-x*x)*k for k in (1,x*x,a*a,y*y,b*b,z*z,h*h,z*h)])
 n=len(basis);Q=[r+[F(j==i) for j in range(n)] for i,r in enumerate(basis)]
 vol=F(1); piv=[]
 for i in range(n):
  j=max(range(i,n),key=lambda t:abs(Q[t][i]));assert Q[j][i]!=0
  if j!=i:Q[i],Q[j]=Q[j],Q[i];vol=-vol
  z=Q[i][i];vol*=z;piv.append(z);Q[i]=[u/z for u in Q[i]]
  for j in range(n):
   if j!=i:Q[j]=[a-Q[j][i]*b for a,b in zip(Q[j],Q[i])]
 R=[x[n:] for x in Q]
 assert all(sum(a*b for a,b in zip(row,col))==int(i==j) for i,row in enumerate(basis) for j,col in enumerate(zip(*R)))
 m=max(sum(map(abs,row)) for row in basis);p=max(sum(map(abs,row)) for row in R)
 return dict(status='EXACT_SHARED_SPATIAL_RANK8_CALIBRATION_NOT_FULL_BASIS',det_exact=str(vol),pivots_exact=list(map(str,piv)),
 matrix=[[str(a) for a in v] for v in basis],inverse_inf_exact=str(p),condition_inf_exact=str(m*p),condition_inf_display=float(m*p),
 basis=['q0*(1-q0²) times '+k for k in ['1','q0²','q_axis²','s0²','s_axis²','w0²','w_axis²','w0*w_axis']])
D=Path('fifth-angle-gauss15.json');assert sha256(D.read_bytes()).hexdigest()=='30f36c3396e26867e892637e5256daacf15456574404d353ea49b38fb1c77a0e'
xx=F(json.loads(D.read_text())['theta_node_parameter_x_exact'][12]);x=ivf(xx)
h=[x,iv.sqrt(1-x*x),I(0),I(0)];dh=delta(h)
Aidx=rows([i for j in (0,1,3) for i in range(12*j,12*j+12)])
Cidx=rows([i for j in (2,4) for i in range(12*j,12*j+12)])
all4=rows(range(4))
id4=delta([I(1),I(0),I(0),I(0)])
Kca=take(K,Cidx,Aidx)
def run(row):
 tag,ind,par,v=row;positive_qs(ind)
 q,ss=sample_qs(ind);s=ss[0 if par==1 else 1];wf=wquat(v); assert sum(a*a for a in wf)==1;w=list(map(ivf,wf))
 qdelta,sdelta,wdelta=map(delta,(q,s,w))
 Q=DB([qdelta,sdelta,id4,wdelta,id4]);Da=take(Q,Aidx,Aidx)
 Fa,pa,b_R,b_Q=fact(A(idem(36),M(Da,take(K,Aidx,Aidx))))
 Jfull=Fa(M(Da,take(K,Aidx,Cidx)));EE=A(take(K,Cidx,Cidx),M(Kca,Jfull),-1)
 ra=scalecomb(R,pack(q[1:]));Xa=Fa(M(Da,take(ra,Aidx,all4)));RR=A(take(ra,Cidx,all4),M(Kca,Xa),-1)
 ms,ps,md,pd=[d((0,0)) for _ in range(4)]
 Qmax=0;Rmax=0;C=0
 fs=[scalecomb((F0[0][k],F0[1][k]),pack(q[1:])) for k in range(3)]
 fn0=tuple(np.array([z[k] for z in fs]) for k in range(2))
 for l,(r,dr,_) in enumerate(rr0):
  n=(l//12)+3; Wm=ivD((weight(n)-weight(5-n))/12); Wp=ivD((weight(n)+weight(5-n))/12)
  T,kaxis=basis(dirs[l%12]);T0=tr(T)
  KK=M(M(T0,EE),T);Rb=M(T0,RR)
  Pn=scalecomb(P,pack(r[1:]));Pr=take(Pn,all4,Aidx)
  pdr=M(A(take(Pn,all4,Cidx),M(Pr,Jfull),-1),T)
  fn=scalecomb(fn0,pack(r[1:])); fd=A(fn,M(Pr,Xa),-1)
  Db=M(M(T0,take(DB([qdelta,sdelta,dr,wdelta,dh]),Cidx,Cidx)),T)
  f,pb,sm_R,sm_Q=fact(A(idem(16),M(Db,KK)))
  pn=d(pa)*d(pb);Z=pn*diagmark(A(fd,M(pdr,f(M(Db,Rb))),-1))
  raw,rade,_,_,pp,prad=cert(q,s,r,w,h,qdelta,sdelta,dr,wdelta,dh)
  N=d((raw,rade));D=d((pp,prad));assert olap(Z,N) and olap(pn,D) and pn.l>0
  C+=1;Qmax=max(Qmax,sm_Q);Rmax=max(Rmax,sm_R)
  ms=ms+Wm*Z;ps=ps+Wp*pn;md=md+Wm*N;pd=pd+Wp*D
 assert C==36 and olap(ms,md) and olap(ps,pd) and ps.l>0
 return dict(status='TRUE_DOMINANT_H_ONE_QSW_COMPLETE_TILTED_R',tag=tag, q_s_numerators_den16=ind,c_branch=par,w_exact=list(map(str,wf)),h0_exact=str(xx),
 points_verified=36,mark_reduced_exact=intv(ms),mark_reference_exact=intv(md),pf_reduced_exact=intv(ps),pf_reference_exact=intv(pd),
 mark_reduced_display=fl(ms),pf_reduced_display=fl(ps),normalized_conditional_display=fl(ms.div(ps)),
 sign='+' if ms.l>0 else '-' if ms.h<0 else '?',max_small16_inverse_residual=Rmax,max_small16_det_residual=Qmax)
seed=rank_seed()
print(json.dumps(seed),flush=True)
for row in deck:print(json.dumps(run(row)),flush=True)
