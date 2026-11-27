import argparse,hashlib,json,sys,time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import cg,LinearOperator
from gram import pt,add,sub,mul,div,neg,su,up
from link_contract import common,C
N=6; V=N**4; DIM=12*V; AX=2; MASS=float(F(-222399981598543,9223372036854775808)); FLOOR=F(643,32768)+F(MASS)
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
 assert X.shape==(V,4,3,12) and np.all(np.isfinite(X))
 lo,hi=directed_links(q); wr,wc=geo[1:3]
 rg=[[],[]]
 for k in range(4):
  rg[0].extend((lo[:,k],lo[wc[:,k],k].transpose(0,2,1)))
  rg[1].extend((hi[:,k],hi[wc[:,k],k].transpose(0,2,1)))
 assert np.array_equal(W,np.array([w for k in range(4) for w in [wr[:,k],wc[:,k]]]))
 errors=[]; lower=[]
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
  lower.extend(np.maximum(0.,np.maximum(a,-c)).max(axis=(0,1)) for a,c in acc)
 row=np.max(errors,axis=0)
 # complex l2 ≤ 177 times max scalar component, since sqrt(2*15552)<177.
 norm=up(177*row)
 return norm,np.max(lower,axis=0)
def run(q,native,_,a):
 sys.path.insert(0,str(native.resolve()))
 from wilson_gauge import geometry
 from ward_sample import shifts,PROJECTORS as P
 start=time.monotonic(); geo=geometry(6)
 qnorm=q/np.sqrt(np.einsum("...i,...i->...",q,q,optimize=False))[...,None]
 W,R=shifts(qnorm,geo)
 u,b=input_u()
 if a.replay:
  X=np.load(a.replay,allow_pickle=False)
 else:
  d=build_native(geo,P,R,W)
  ii=np.flatnonzero(geo[0].sum(axis=1)%2==0);jj=np.flatnonzero(geo[0].sum(axis=1)%2==1)
  d0=(12*ii[:,None]+np.arange(12)).ravel();d1=(12*jj[:,None]+np.arange(12)).ravel()
  H=d[d0][:,d1]; J=d[d1][:,d0]; Ht=H.conj().T; Jt=J.conj().T
  S=lambda x:(4+MASS)*x-H@(J@x)/(4+MASS)
  Sh=lambda x:(4+MASS)*x-Jt@(Ht@x)/(4+MASS)
  A=LinearOperator((DIM//2,DIM//2),matvec=lambda x:Sh(S(x)),dtype=complex)
  B=b.reshape(DIM,12); X=np.empty((DIM,12),complex); iterations=[]
  for k in range(12):
   r=B[d0,k]-H@B[d1,k]/(4+MASS); count=[0]
   y,info=cg(A,Sh(r),rtol=1e-12,atol=0.,maxiter=350,callback=lambda x:count.__setitem__(0,count[0]+1))
   assert info==0,info
   X[d0,k]=y; X[d1,k]=(B[d1,k]-J@y)/(4+MASS);iterations.append(count[0])
  X=X.reshape(V,4,3,12)
  if a.save:np.save(a.save,X,allow_pickle=False)
 after_solve=time.monotonic(); er,_=verify(q,X,b,P,geo,W)
 floor=float(FLOOR)
 # round a certified conservative divisor downward; gamma>= exact 2113/98304.
 e=up(er/np.nextafter(floor,-np.inf)); assert np.max(e)<1e-7
 # Fold U contraction into a conservative exact dyadic scope via directed loops.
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
 print(json.dumps(dict(seed=810011,mass=float(MASS),mass_exact=str(F(MASS)),orientation=1,source_link=[0,6,2],raw_field_sha=PIN,normalization="exact normalized dyadic field",residual_norm_bounds=er.tolist(),inverse_error=e.tolist(),compressed_complex_centers=zz,compressed_component_radii=rr,solve_iterations=iterations if not a.replay else None,proof_floor=str(FLOOR),native_samples=0,solve_and_setup_seconds=after_solve-start,verification_seconds=time.monotonic()-after_solve),sort_keys=True))
if __name__=="__main__":
 p=argparse.ArgumentParser();p.add_argument("field",type=Path);p.add_argument("native",type=Path);p.add_argument("--save",type=Path);p.add_argument("--replay",type=Path);a=p.parse_args()
 run(pins(a.field,a.native),a.native,None,a)
