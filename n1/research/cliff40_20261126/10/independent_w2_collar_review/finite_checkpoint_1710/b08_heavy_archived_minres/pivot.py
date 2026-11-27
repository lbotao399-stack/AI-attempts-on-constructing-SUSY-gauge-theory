import argparse,hashlib,json,sys,time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import minres,LinearOperator
from gram import pt,add,sub,mul,div,neg,su,up
from link_contract import common,C
N=6; V=N**4; DIM=12*V; AX=2; MASS=-7/8; FLOOR=F(1009281925,74423193305088)
PIN="8f563eee12013fc8caef99aa8c1d50d660acc448a1fe7e8b47465e5fd7bc68b5"
def pins(path,native):
 expected={"ward_sample.py":"888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d","wilson_gauge.py":"fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e",
 "hermitian.py":"3acd0ccd95faa98a573c05b463e140453ea22a5877bffae565df560af04f0013"}
 for f,h in expected.items(): assert hashlib.sha256((native/f).read_bytes()).hexdigest()==h
 b=path.read_bytes();assert len(b)==V*16*8 and hashlib.sha256(b).hexdigest()==PIN
 return np.frombuffer(b,dtype="<f8").reshape(V,4,4)
def input_u():
 n=np.array(common(AX)[2],dtype=np.complex128).reshape(2,4,3,12)
 u=np.zeros((V,4,3,12),complex); u[[0,6]]=n
 c=np.array(C,dtype=np.complex128)
 b=np.einsum("st,xtib->xsib",-c,u,optimize=False)
 # Gaussian dyadic coefficients, C^-1 = -C.
 assert np.array_equal(np.einsum("st,xtib->xsib",c,b,optimize=False),u)
 return u,b
def build_native(geo,P,R,W):
 rows=[];cols=[];val=[]
 x=np.arange(V)
 for j in range(8):
  rr,cc=np.nonzero(P[j])
  cb=np.arange(3)
  rows.append((12*x[:,None,None,None]+3*rr[None,:,None,None]+cb[None,None,:,None]+np.zeros((1,1,1,3),int)).ravel())
  cols.append((12*W[j,:,None,None,None]+3*cc[None,:,None,None]+cb[None,None,None,:]+np.zeros((1,1,3,1),int)).ravel())
  val.append((-P[j,rr,cc][None,:,None,None]*R[j,:,None,:,:]).ravel())
 d=np.arange(DIM)
 return sparse.coo_matrix((np.concatenate([*val,np.full(DIM,4+MASS)]),(np.concatenate([*rows,d]),np.concatenate([*cols,d]))),shape=(DIM,DIM)).tocsr()
def directed_links(q):
 # Physical R of exact input dyadics normalized via rational norm-squared.
 w,x,y,z=(pt(q[:,:,k]) for k in range(4)); v=[x,y,z]
 norm=su(mul(f,f) for f in [w,*v]); two=pt(2.)
 cs=[[pt(np.zeros_like(q[:,:,0])),neg(z),y],[z,pt(np.zeros_like(q[:,:,0])),neg(x)],[neg(y),x,pt(np.zeros_like(q[:,:,0]))]]
 a=[[0]*3 for _ in range(3)]
 for i in range(3):
  for j in range(3):
   out=add(mul(v[i],v[j]),mul(w,cs[i][j]))
   if i==j:out=add(out,mul(w,w))
   a[i][j]=sub(div(mul(two,out),norm),pt(float(i==j)))
 lo=np.stack([np.stack([a[i][j][0] for j in range(3)],axis=-1) for i in range(3)],axis=-2)
 hi=np.stack([np.stack([a[i][j][1] for j in range(3)],axis=-1) for i in range(3)],axis=-2)
 orig=np.arange(V)//216==5
 lo[orig,0],hi[orig,0]=-hi[orig,0].copy(),-lo[orig,0].copy()
 return lo,hi
def verify(q,X,b,P,geo,W):
 assert X.shape==b.shape and np.all(np.isfinite(X))
 lo,hi=directed_links(q); wr,wc=geo[1:3]
 rg=[[],[]]
 for k in range(4):
  rg[0].extend((lo[:,k],lo[wc[:,k],k].transpose(0,2,1)))
  rg[1].extend((hi[:,k],hi[wc[:,k],k].transpose(0,2,1)))
 assert np.array_equal(W,np.array([w for k in range(4) for w in [wr[:,k],wc[:,k]]]))
 errors=[]
 for z in (0,1):
  getter=lambda P:P.real if z==0 else P.imag
  Xpart=X.real if z==0 else X.imag; Xother=X.imag if z==0 else X.real
  rhs=b.real if z==0 else b.imag
  acc=[sub(mul(add(pt(4.),pt(MASS)),pt(Xpart[:,s])),pt(rhs[:,s])) for s in range(4)]
  for j in range(8):
   for s,t in zip(*np.nonzero(P[j])):
    p=P[j,s,t]; assert not (p.real and p.imag)
    xs=Xpart[W[j],t] if p.real else Xother[W[j],t]
    fac=-p.real if p.real else (p.imag if z==0 else -p.imag)
    for k in range(3):
     rv=(rg[0][j][:,:,k,None],rg[1][j][:,:,k,None])
     acc[s]=add(acc[s],mul(rv,mul(pt(fac),pt(xs[:,k:k+1,:]))))
  errors.extend(np.maximum(np.abs(a),np.abs(c)).max(axis=(0,1)) for a,c in acc)
 row=np.max(errors,axis=0)
 # complex l2 ≤ 177 times max scalar component, since sqrt(2*15552)<177.
 norm=up(177*row)
 return norm
def run(q,native,_,a):
 sys.path.insert(0,str(native.resolve()))
 from wilson_gauge import geometry
 from ward_sample import shifts,PROJECTORS as P,G5
 start=time.monotonic(); geo=geometry(6)
 qnorm=q/np.sqrt(np.einsum("...i,...i->...",q,q,optimize=False))[...,None]
 W,R=shifts(qnorm,geo)
 u,b=input_u(); u=u[...,:a.rhs]; b=b[...,:a.rhs]
 if a.replay:
  X=np.load(a.replay,allow_pickle=False)
 else:
  d=build_native(geo,P,R,W)
  ii=np.flatnonzero(geo[0].sum(axis=1)%2==0);jj=np.flatnonzero(geo[0].sum(axis=1)%2==1)
  d0=(12*ii[:,None]+np.arange(12)).ravel();d1=(12*jj[:,None]+np.arange(12)).ravel()
  H=d[d0][:,d1]; J=d[d1][:,d0]; Ht=H.conj().T; Jt=J.conj().T
  A0=4+MASS; ne=DIM//2
  gamma=np.kron(np.eye(1),G5)
  def gam(x):return np.einsum("st,xtc->xsc",gamma,x.reshape(-1,4,3),optimize=False).ravel()
  def hm(x): return gam((A0*A0)*x-H@(J@x))
  def realm(x):
   z=hm(x[:ne]+1j*x[ne:]);return np.r_[z.real,z.imag]
  Al=LinearOperator((2*ne,2*ne),matvec=realm,dtype=np.float64)
  B=b.reshape(DIM,a.rhs);X=np.empty((DIM,a.rhs),complex);iterations=[]
  status=[]
  for k in range(a.rhs):
   rr=gam(A0*B[d0,k]-H@B[d1,k]);count=[0]
   def tick(_):count[0]+=1
   y,info=minres(Al,np.r_[rr.real,rr.imag],rtol=a.rtol,maxiter=a.limit,callback=tick,check=True)
   y=y[:ne]+1j*y[ne:]
   X[d0,k]=y;X[d1,k]=(B[d1,k]-J@y)/A0;iterations.append(count[0]);status.append(info)
  X=X.reshape(V,4,3,a.rhs)
  if a.save:np.save(a.save,X,allow_pickle=False)
 after_solve=time.monotonic(); er=verify(q,X,b,P,geo,W)
 floor=float(FLOOR)
 # round a certified conservative divisor downward; gamma>= exact 2113/98304.
 e=up(er/np.nextafter(floor,-np.inf)); assert np.all(np.isfinite(e))
 result=dict(seed=810011,mass_exact="-7/8",edge=[0,6,2],rhs=a.rhs,raw_field_sha=PIN,
 residual_bounds=er.tolist(),inverse_column_bounds_conditional=e.tolist(),
 measured_candidate_seconds=after_solve-start,verified_seconds=time.monotonic()-after_solve,
 minres_iterations=iterations if not a.replay else None,minres_info=status if not a.replay else None,
 target_goal=1.9e-10,success=bool(np.max(er)<=1.9e-10),orientation_from_historical_attestation=-1,
 historic_gap_independently_refactored=False,native_samples=0)
 if a.rhs==12:
  uf=u.reshape(DIM,12); xf=X.reshape(DIM,12)
  zz=[]; rr=[]
  for j in range(12):
   row=[]; rad=[]
   for i in range(12):
    qre=qim=pt(0.)
    # no conjugation: skew Pf ratio uses U^T.
    for k in np.flatnonzero(uf[:,j]):
     a0=uf[k,j];x0=xf[k,i]
     qre=add(qre,sub(mul(pt(a0.real),pt(x0.real)),mul(pt(a0.imag),pt(x0.imag))))
     qim=add(qim,add(mul(pt(a0.real),pt(x0.imag)),mul(pt(a0.imag),pt(x0.real))))
    tr=(qre[0]+qre[1])/2;ti=(qim[0]+qim[1])/2
    # independently exact ||U_j|| ≤4 by dyadic checked entries.
    assert sum(F(float(z.real))**2+F(float(z.imag))**2 for z in uf[:,j] if z)!=0 and sum(F(float(z.real))**2+F(float(z.imag))**2 for z in uf[:,j] if z)<=16
    k0=up(4*e[i]+up(max(abs(tr-qre[0]),abs(tr-qre[1]),abs(ti-qim[0]),abs(ti-qim[1]))))
    row.append([float(tr),float(ti)]);rad.append(float(k0))
   zz.append(row);rr.append(rad)
  result.update(compressed_complex_centers=zz,compressed_component_radii=rr)
 print(json.dumps(result,sort_keys=True))
if __name__=="__main__":
 p=argparse.ArgumentParser();p.add_argument("field",type=Path);p.add_argument("native",type=Path);p.add_argument("--save",type=Path);p.add_argument("--replay",type=Path);p.add_argument("--rhs",type=int,choices=(1,12),default=1);p.add_argument("--limit",type=int,default=1400);p.add_argument("--rtol",type=float,default=1e-14)
 a=p.parse_args();run(pins(a.field,a.native),a.native,None,a)
