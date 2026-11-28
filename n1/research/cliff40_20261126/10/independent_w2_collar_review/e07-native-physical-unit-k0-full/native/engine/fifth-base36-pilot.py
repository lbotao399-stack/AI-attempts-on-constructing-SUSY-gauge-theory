from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json
import numpy as np
from scipy.linalg import lu_factor,lu_solve
p=Path('fifth-full-mark-triples.py')
assert sha256(p.read_bytes()).hexdigest()== '0f11393d46fe39645a4b2b964a63d1e76c0b2343eacda6cf00da2f405c6e7076'
txt=p.read_text()
exec(compile(txt[:txt.index("for j,z,sgn in")],str(p),'exec'),globals())
def take(X,rows,cols):
 return tuple(v[np.ix_(rows,cols)] for v in X)
def idem(n):return B(np.eye(n))
def mid(a):
 return (float(exact(a.a))+float(exact(a.b)))/2
def fact(J):
 T,n=J;L=J[0].shape[0]
 fac,pv=lu_factor(T,check_finite=False)
 inv=lu_solve((fac,pv),np.eye(L),check_finite=False)
 nx=normrows(A(idem(L),M(B(inv),J),-1))
 assert nx<1/20
 cap=inflate(normrows(B(inv))/(1-nx))
 Lu=np.tril(fac,-1)+np.eye(L);Up=np.triu(fac)
 perm=np.arange(L)
 for j,p in enumerate(pv):perm[[j,p]]=perm[[p,j]]
 Pm=(J[0][perm],J[1][perm])
 rw=normrows(A(Pm,M(B(Lu),B(Up)),-1))
 q=inflate(cap*rw/(1-cap*rw))
 assert q<2.**-18
 val=np.prod(Up.diagonal())*(-1)**np.count_nonzero(pv!=np.arange(L))
 assert val.real>0 and abs(val.imag)<abs(val.real)*2.**-35
 detp=np.sqrt(val.real)
 dper=inflate(detp*((L/2)*q/(1-(L/2)*q)+2.**-43))
 def solve(rhs):
  z=lu_solve((fac,pv),rhs[0],check_finite=False)
  err=inflate(cap*normrows(A(rhs,M(J,B(z)),-1)))
  return z,np.full(z.shape,err)
 return solve,(detp,dper),nx,q
def diagmark(corr):
 T,E=corr
 v=-float(np.sum(sg*T.diagonal().real))/216
 e=float(inflate((np.sum(E.diagonal())+2.**-48*np.sum(ab0(T.diagonal())))/216))
 return d((v,e))
def rows(a):
 return np.array(a,int)
row=bank[0];q,ss=sample_qs(row['point_numerators_den16']);s=ss[0]
w=[ivf(F(3,5)),ivf(F(4,5)),I(0),I(0)]
Aidx=rows([i for j in (0,1,3) for i in range(12*j,12*j+12)])
Cidx=rows([i for j in (2,4) for i in range(12*j,12*j+12)])
all4=rows(range(4))
Q=DB([delta(q),delta(s),delta([I(1),I(0),I(0),I(0)]),delta(w),delta([I(1),I(0),I(0),I(0)])])
Da=take(Q,Aidx,Aidx)
Fa,pa,ba_R,ba_Q=fact(A(idem(36),M(Da,take(K,Aidx,Aidx))))
Jfull=Fa(M(Da,take(K,Aidx,Cidx)))
ra=scalecomb(R,pack(q[1:]))
Xa=Fa(M(Da,take(ra,Aidx,all4)))
qdelta=delta(q);sdelta=delta(s);wdelta=delta(w)
for axis in (0,1):
 r=[ivf(F(3,5))]+[ivf(F(4,5)) if k==axis else I(0) for k in range(3)]
 Pn=scalecomb(P,pack(r[1:]))
 pr=take(Pn,all4,Aidx)
 fs=[scalecomb((F0[0][k],F0[1][k]),pack(q[1:])) for k in range(3)]
 fn=scalecomb(tuple(np.array([z[k] for z in fs]) for k in range(2)),pack(r[1:]))
 direct=A(fn,M(pr,Xa),-1)
 history=[]
 for j in range(6):
  if j<5:
   t=iv.pi*j/5;h=[iv.cos(t),iv.sin(t),I(0),I(0)]
  else:
   deck=Path('fifth-angle-gauss15.json')
   assert sha256(deck.read_bytes()).hexdigest()=='30f36c3396e26867e892637e5256daacf15456574404d353ea49b38fb1c77a0e'
   x=ivf(F(json.loads(deck.read_text())['theta_node_parameter_x_exact'][12]))
   h=[x,iv.sqrt(1-x*x),I(0),I(0)]
  Bidx=rows([24+3*i+k for i in range(4) for k in range(3) if k!=axis]+[48+3*i+k for i in range(4) for k in range(3) if k!=0])
  m=rows([int(np.where(Cidx==v)[0][0]) for v in Bidx])
  Jin=take(Jfull,rows(range(36)),m)
  Kba=take(K,Bidx,Aidx)
  Kbb=A(take(K,Bidx,Bidx),M(Kba,Jin),-1)
  rd=A(take(ra,Bidx,all4),M(Kba,Xa),-1)
  pd=A(take(Pn,all4,Bidx),M(pr,Jin),-1)
  rdlt=delta(r);hdlt=delta(h)
  Dfull=DB([qdelta,sdelta,rdlt,wdelta,hdlt])
  Db=take(Dfull,Bidx,Bidx)
  Sq,pb,sm_R,sm_Q=fact(A(idem(16),M(Db,Kbb)))
  X=Sq(M(Db,rd))
  pfOut=d(pa)*d(pb)
  mOut=diagmark(A(direct,M(pd,X),-1))
  N=pfOut*mOut
  markOld,eOld,_,_,pfOld,pfErOld=cert(q,s,r,w,h,qdelta,sdelta,rdlt,wdelta,hdlt)
  geoN=d((markOld,eOld));geoP=d((pfOld,pfErOld))
  assert max(N.l,geoN.l)<=min(N.h,geoN.h)
  assert max(pfOut.l,geoP.l)<=min(pfOut.h,geoP.h)
  def enc(w):
   return list(map(str,[w.l,w.h]))
  extra={}
  if j==5:
   dft_N=d((0,0));dft_P=d((0,0))
   for jj,(z,pf) in enumerate(history):
    u=iv.cos(2*iv.pi*jj/5)*(2*h[0]**2-1)+iv.sin(2*iv.pi*jj/5)*(2*h[0]*h[1])
    a=ivD((4*u*u+2*u-1)/5)
    dft_N=dft_N+a*z; dft_P=dft_P+a*pf
   assert max(dft_N.l,geoN.l)<=min(dft_N.h,geoN.h)
   assert max(dft_P.l,geoP.l)<=min(dft_P.h,geoP.h)
   extra=dict(dominant_h_node_independent_holdout=True,marked_DFT_interval_exact=enc(dft_N),pf_DFT_interval_exact=enc(dft_P))
  else:
   history.append((N,pfOut))
  print(json.dumps(dict(status='ACTUAL_NATIVE_N6_SHARED_36_BASE_PLUS_REDUCED_16_WITH_MARKING_SCHUR_BORDER',
   original_qsw_bank_index=0,r_cartesian_axis=axis,h_theta_index_j=j,h_grid='pi*j/5',
   original_qsw_native_mark_direct60=[float(geoN.l),float(geoN.h)],original_qsw_native_mark_reduced16=[float(N.l),float(N.h)],
   original_pf_direct60=[float(geoP.l),float(geoP.h)],original_pf_reduced16=[float(pfOut.l),float(pfOut.h)],
   positive_pf_and_mark_enclosures_overlap=True,base36_inverse_residual=ba_R,base36_ratdet_residual=ba_Q,
   small16_inverse_residual=sm_R,small16_ratdet_residual=sm_Q,
   native_direct60_raw_interval_exact=enc(geoN),native_reduced16_raw_interval_exact=enc(N),
   native_direct60_pf_interval_exact=enc(geoP),native_reduced16_pf_interval_exact=enc(pfOut),**extra)))
