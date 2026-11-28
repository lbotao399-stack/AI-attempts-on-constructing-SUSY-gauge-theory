from pathlib import Path
from hashlib import sha256
import numpy as np
import json
p=Path('fifth-base36-pilot.py')
assert sha256(p.read_bytes()).hexdigest()=='c84cd54bfcb2a53ebbf25e7898ab863b872d5c33bd6086d3087f518e75581cf3'
txt=p.read_text();exec(compile(txt[:txt.index('for axis in (0,1):')],str(p),'exec'),globals())
def tr(z):
 return tuple(v.T for v in z)
def trans(e):
 j=min(range(3),key=lambda i:abs(mid(e[i])))
 det=1-e[j]**2
 assert det.a>=I(F(1,2).numerator)/F(1,2).denominator
 b=[(int(k==j)-e[j]*e[k])/iv.sqrt(det) for k in range(3)]
 c=[e[(k+1)%3]*b[(k+2)%3]-e[(k+2)%3]*b[(k+1)%3] for k in range(3)]
 return b,c,j
def basis(e):
 b,c,j=trans(e)
 t=[[I(0) for _ in range(16)] for _ in range(24)]
 for k in range(4):
  for i in range(3):
   t[k*3+i][2*k]=b[i];t[k*3+i][2*k+1]=c[i]
  t[13+3*k][8+2*k]=I(1)
  t[14+3*k][9+2*k]=I(1)
 return pack(t),j
def intv(x):return list(map(str,[x.l,x.h]))
def fl(x):return list(map(float,[x.l,x.h]))
def olap(x,y):return max(x.l,y.l)<=min(x.h,y.h)
Kca=take(K,Cidx,Aidx);EE=A(take(K,Cidx,Cidx),M(Kca,Jfull),-1)
RR=A(take(ra,Cidx,all4),M(Kca,Xa),-1)
def gap(q):return q.h-q.l
Hdeck=[]
for j in range(5):
 t=iv.pi*j/5;Hdeck.append([iv.cos(t),iv.sin(t),I(0),I(0)])
deck=Path('fifth-angle-gauss15.json');assert sha256(deck.read_bytes()).hexdigest()=='30f36c3396e26867e892637e5256daacf15456574404d353ea49b38fb1c77a0e'
x=ivf(F(json.loads(deck.read_text())['theta_node_parameter_x_exact'][12]));Hdeck.append([x,iv.sqrt(1-x*x),I(0),I(0)])
mark=[d((0,0)) for _ in Hdeck];pf=[d((0,0)) for _ in Hdeck]
dir_mark=[d((0,0)) for _ in Hdeck];dir_pf=[d((0,0)) for _ in Hdeck]
TotalE=d((0,0));TotalO=d((0,0))
counts=[0]*6
recs=[]
for l,(r,dr,_) in enumerate(rr0):
 n=(l//12)+3;assert n in (3,4,5)
 Wm=ivD((weight(n)-weight(5-n))/12)
 Wp=ivD((weight(n)+weight(5-n))/12)
 TotalE=TotalE+Wp;TotalO=TotalO+Wm
 T,kaxis=basis(dirs[l%12]);T0=tr(T)
 KK=M(M(T0,EE),T);Rb=M(T0,RR)
 Pn=scalecomb(P,pack(r[1:]));Pr=take(Pn,all4,Aidx)
 pdr=M(A(take(Pn,all4,Cidx),M(Pr,Jfull),-1),T)
 fs=[scalecomb((F0[0][k],F0[1][k]),pack(q[1:])) for k in range(3)]
 fn=scalecomb(tuple(np.array([z[k] for z in fs]) for k in range(2)),pack(r[1:]))
 fd=A(fn,M(Pr,Xa),-1)
 for j,h in enumerate(Hdeck):
  dh=delta(h);Db=M(M(T0,take(DB([qdelta,sdelta,dr,wdelta,dh]),Cidx,Cidx)),T)
  f,pb,sm_R,sm_Q=fact(A(idem(16),M(Db,KK)))
  pn=d(pa)*d(pb);Z=pn*diagmark(A(fd,M(pdr,f(M(Db,Rb))),-1))
  raw,rade,_,_,pp,prad=cert(q,s,r,w,h,qdelta,sdelta,dr,wdelta,dh)
  N=d((raw,rade));D=d((pp,prad))
  assert olap(Z,N) and olap(pn,D) and pn.l>0
  counts[j]+=1
  mark[j]=mark[j]+Wm*Z;pf[j]=pf[j]+Wp*pn
  dir_mark[j]=dir_mark[j]+Wm*N;dir_pf[j]=dir_pf[j]+Wp*D
  recs.append(dict(status='R_H_ORIGINAL_NATIVE_POINT_RECEIPT',r_id=l,h_id=j,noncartesian_frame_choice=kaxis,
    narrow_raw=intv(Z),direct60_raw=intv(N),narrow_pf=intv(pn),direct60_pf=intv(D),residual_inverse=sm_R,residual_det=sm_Q))
assert TotalE.l<=1<=TotalE.h and counts==[36]*6
assert all(olap(m,n) for m,n in zip(mark,dir_mark))
assert all(olap(m,n) for m,n in zip(pf,dir_pf))
dm=d((0,0));dp=d((0,0))
for j in range(5):
 u=iv.cos(2*iv.pi*j/5)*(2*x*x-1)+iv.sin(2*iv.pi*j/5)*(2*x*Hdeck[5][1])
 Cj=ivD((4*u*u+2*u-1)/5)
 dm=dm+Cj*mark[j];dp=dp+Cj*pf[j]
assert olap(dm,dir_mark[5]) and olap(dp,dir_pf[5])
for z in recs: print(json.dumps(z))
print(json.dumps(dict(status='ONE_TRUE_QSW_COMPLETE_TILTED32_R_ORIGINAL_6_H_NATIVE_RECEIPT',
 qsw_bank=0,exact_r_nodes_per_h=counts,shared_base36_factors=1,verified_native_direct60_comparisons=len(recs),
 actual_r_odd_mark_wts_sum=intv(TotalO),actual_r_even_pf_wts_sum=intv(TotalE),
 raw_marks_reduced16_exact=list(map(intv,mark)),raw_marks_direct60_exact=list(map(intv,dir_mark)),
 pf_reduced16_exact=list(map(intv,pf)),pf_direct60_exact=list(map(intv,dir_pf)),
 max_mark_interval_width=float(max(map(gap,mark))),max_pf_interval_width=float(max(map(gap,pf))),
 dominant_actual_h_id=5,dominant_mark_display=fl(mark[5]),dominant_pf_display=fl(pf[5]),
 dominant_mark_DFT_display=fl(dm),dominant_pf_DFT_display=fl(dp),
 dominant_normalized_qsw_r_only_display=fl(mark[5].div(pf[5])),
 max_small16_inverse_residual=max(q['residual_inverse'] for q in recs),max_small16_det_residual=max(q['residual_det'] for q in recs))))
