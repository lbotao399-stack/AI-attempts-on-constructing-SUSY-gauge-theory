"""Deterministic same-field only: timing harness; no Markov updates."""
import time,hashlib,json,statistics,sys
from pathlib import Path
from fractions import Fraction as F
from argparse import Namespace
import numpy as np
import pivot as A,neighbor as B,third as C
from gram import grams,positive,edge_audit
from interval import ad,pf,independent_det,enclosure,cp,cn
from scipy import sparse
from scipy.sparse.linalg import cg,LinearOperator
f,n,a,b,c=map(Path,sys.argv[1:6])
iters=int(sys.argv[6]) if len(sys.argv)>6 else 7
pins=["1b02b4fefd4779eb016af173aaf2b8bc1298b4dc81221319b7bd0a27121a7a52","eeb0042a207f7dea18cfd009a559e59f8cc2028cc74d9f4799aac09fa0fff402","2077352a27aa23570e199a8f048e179657eb4928b17ea74b6b86c460e9357db9"]
sys.path.insert(0,str(n.resolve()))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(reuse):
 q=A.pins(f,n)
 if reuse:
  for p,h in zip([a,b,c],pins):assert sha(p)==h
  return q,[np.load(p,allow_pickle=False).reshape(A.DIM,12) for p in (a,b,c)]
 return q,[]
# Verify native bytes before first import, then every benchmark iteration (cold process startup excluded alike).
load(False)
from wilson_gauge import geometry
from ward_sample import shifts,PROJECTORS as P
geo=geometry(6)
U=[];rhs=[]
for fn in (A.input_u,B.input_u,C.input_u):
 u,r=fn();U.append(u.reshape(A.DIM,12));rhs.append(r)
def mm(a,b):return np.einsum("ik,kj->ij",a,b,optimize=False)
def rot(q):return ad(tuple(F(float(t)) for t in q))
def initfield(q):
 q2=q.copy()
 q2[0,2]=(0,1,0,0);q2[6,3]=(0,0,1,0)
 return q2
def K(q1,q0):
 r1=rot(q1);r0=rot(q0); k=np.zeros((12,12))
 J=np.array([[r0[i][j]-r1[i][j] for j in range(3)] for i in range(3)],float)
 for s in range(2):
  x=s*3;y=6+x;k[x:x+3,y:y+3]=J;k[y:y+3,x:x+3]=-J.T
 return k
def lift(X,old,W,k):
 a=mm(W.T,old);b=mm(W.T,X)
 return X-mm(old,np.linalg.solve(np.eye(12)+mm(k,a),mm(k,b)))
def update(q,q2,xx):
 xa,xb,xc=xx;ka=K(q2[0,2],q[0,2]);kb=K(q2[6,3],q[6,3])
 return lift(lift(xc,xa,U[0],ka),lift(xb,xa,U[0],ka),U[1],kb)
def shift(q):
 return shifts(q/np.sqrt(np.einsum("...i,...i->...",q,q,optimize=False))[...,None],geo)
ev=np.flatnonzero(geo[0].sum(axis=1)%2==0);od=np.flatnonzero(geo[0].sum(axis=1)%2!=0)
ei=(12*ev[:,None]+np.arange(12)).ravel();oi=(12*od[:,None]+np.arange(12)).ravel()
def fresh(W,R):
 D=A.build_native(geo,P,R,W); H=D[ei][:,oi];J=D[oi][:,ei];Hh=H.conj().T;Jh=J.conj().T
 alp=4+A.MASS
 S=lambda x:alp*x-H@(J@x)/alp
 Sh=lambda x:alp*x-Jh@(Hh@x)/alp
 op=LinearOperator((len(ei),len(ei)),matvec=lambda x:Sh(S(x)),dtype=complex)
 b=rhs[2].reshape(A.DIM,12);xm=np.empty_like(b);counts=[]
 for k in range(12):
  r=b[ei,k]-H@b[oi,k]/alp; ctr=[0]
  y,info=cg(op,Sh(r),rtol=1e-12,atol=0,maxiter=350,callback=lambda _:ctr.__setitem__(0,ctr[0]+1))
  assert info==0
  xm[ei,k]=y;xm[oi,k]=(b[oi,k]-J@y)/alp;counts.append(ctr[0])
 return xm,counts
def timed(kind):
 t=time.perf_counter_ns(); q,z=load(kind=="compose"); p=time.perf_counter_ns()
 q2=initfield(q); W,R=shift(q2)
 if kind=="compose": x=update(q,q2,z);its=None
 else:x,its=fresh(W,R)
 s=time.perf_counter_ns()
 G=F(1); assert positive(grams(q2,(0,1,2,3)),G)[0]
 floor=G/(8*edge_audit((0,1,2,3)))+F(A.MASS)
 assert floor>0
 e,_=A.verify(q2,x.reshape(A.V,4,3,12),rhs[2],P,geo,W)
 err=np.nextafter(e/np.nextafter(float(floor),-np.inf),np.inf)
 # Both include the same directed contraction, not merely residual validation.
 from gram import pt,add,mul,sub,neg,up
 z=[]
 for i in range(12):
  for j in range(i+1,12):
   br=bi=pt(0.)
   for k in np.flatnonzero(U[2][:,i]):
    u=U[2][k,i]; v=x[k,j]
    br=add(br,sub(mul(pt(u.real),pt(v.real)),mul(pt(u.imag),pt(v.imag))))
    bi=add(bi,add(mul(pt(u.real),pt(v.imag)),mul(pt(u.imag),pt(v.real))))
   rr=up(4*err[j]); z.append([add(br,(-rr,rr)),add(bi,(-rr,rr))])
 e1=time.perf_counter_ns()
 kk=K((0,0,0,1),q2[7,1]); qdd=rot((0,0,0,1)); qold=rot(q2[7,1])
 kkq=[[F(0) for _ in range(12)] for _ in range(12)]
 for j in range(2):
  for v0 in range(3):
   for v1 in range(3):
    ii=3*j+v0;jj=6+3*j+v1
    kkq[ii][jj]=qold[v0][v1]-qdd[v0][v1];kkq[jj][ii]=-kkq[ii][jj]
 Z=[[cp(0) for _ in range(12)] for _ in range(12)];d0=0
 for i in range(12):
  for j in range(i+1,12):
   Z[i][j]=z[d0];Z[j][i]=cn(z[d0]);d0+=1
 M=[[cp(0) for _ in range(24)] for _ in range(24)]
 for i in range(12):
  M[i][:12]=Z[i][:];M[i][i+12]=cp(1);M[i+12][i]=cp(-1)
  for j in range(12):M[i+12][j+12]=enclosure(kkq[i][j]),pt(0.)
 dd=independent_det(M,Z); rr,*_=pf(M); sq=mul(rr[0],rr[0])
 assert rr[0][0]>0 and dd[0][0]>0 and sq[0]<=dd[0][1] and dd[0][0]<=sq[1]
 e2=time.perf_counter_ns()
 assert max(e)<1e-9
 return dict(kind=kind,pin_load_ms=(p-t)/1e6,candidate_ms=(s-p)/1e6,full_verification_ms=(e1-s)/1e6,ratio_det_ms=(e2-e1)/1e6,total_ms=(e2-t)/1e6,ratio=[float(r) for r in rr[0]],residual_upper=float(max(e)),cg=its,boxes=z)
# Exclude warm-up; alternate order without randomization.
timed("compose");timed("fresh")
out={"fresh":[],"compose":[]}
for j in range(iters):
 for k in (("fresh","compose") if j%2==0 else ("compose","fresh")):
  out[k].append(timed(k))
m1=out["fresh"][-1]["boxes"];m2=out["compose"][-1]["boxes"]
assert all(max(a[0],b[0])<=min(a[1],b[1]) for zz,ww in zip(m1,m2) for a,b in zip(zz,ww))
for rec in (r for seq in out.values() for r in seq):rec.pop("boxes")
print(json.dumps(dict(results=out,median={k:{f:statistics.median(r[f] for r in rs) for f in ("pin_load_ms","candidate_ms","full_verification_ms","ratio_det_ms","total_ms")} for k,rs in out.items()},intervals_cross_check=True,final_field="810011 near-zero with fixed A/B substitutions",include_cache_construction=False,sampling=False),sort_keys=True))
