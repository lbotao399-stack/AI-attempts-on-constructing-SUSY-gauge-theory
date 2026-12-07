# Weak-history isotropic N24 relative-inertia diagnostic (not main-admitted)

This is the former compact R=5 gauge history (operator cap **fails** the literal main collar). It is deliberately separated from the exact strong R120/N252 construction. Results on it do not earn a physical gate or score. The continued compact implementation was near completion when the strong-collar discrepancy was caught; methods and diagnostics below are useful on their own.

## Exact relative formulation and measured validation

The prior isotropic N18 $B_\epsilon^{-1}+G$ attempt used a shifted support perturbation and saw U inverse Ritz >202 and n-positive relative difference 0. This is not used to infer the unshifted N18 physical sign or gap. A robust form avoids inverting B or assuming its kernel: choose a physically close explicit Hermitian spectral input B_c from the rounded orbit slab eigenvalues repaired by the exact polar basis; factor B_c=X J X, X=|B_c|^1/2 and J=sign(B_c), with J=+1 on any zero. In its eigenbasis form F=J+X G X. The bordered comparison
\[
\begin{pmatrix}H_0&W X\\ X W^\dagger&-J\end{pmatrix}
\]
gives \(n_-(H_0+WB_cW^\dagger)-n_-(H_0)=n_+(F)-n_+(J)\), valid even if B_c has exact zeros. If F is gapped, \(\|H^{-1}\|\le1+\|B_c\|/\operatorname{gap}(F)\) by the exact inverse identity (free norm ≤1). Perturb exact input only at the end; no inverse amplification from tiny B eigenvalues.

Spatial support is exact-overcovered by 763 sites; three cubic slab dimensions 774/752/1526 across the 12 affected time coordinates give total 9288/9024/18312. Independent brute FFT tests on three vectors for three time differences agree with the momentum-orbit/row averaged compressed kernels at relative errors ≤\(8\times10^{-15}\). Independent real-space raw free inverse input residual \(7.412\times10^{-16}\); compact raw perturbation action matches independent native stencil differences on random vectors to ≤\(3.88\times10^{-16}\). Those are implementation checks, not interval enclosures.

Observed isotropic N24 relative unshifted full counts are (4589,4699), (4463,4561), (9041,9271), with \(n_+(J)\) respectively 4591,4463,9041. Relative differences −2,0,0; group multiplicity gives numerical Wilson-sign index −4. Inverse Ritz magnitudes 1.82835,1.78717,1.86179 support wide relative gap. No numerical shift is added to the physical B. A direct primitive-root 24 DFT replay and shifted \(\pm.25\) LDL reconstruction verifies signs of exact dyadic D pivots and unit triangular L, and reconstructs \(\widehat L\widehat D\widehat L^T\) against the packed original. A rigorous final sign conclusion would use a separate explicit physical B_c and G input enclosure; same verified n+ for shifted factors then encloses \(\operatorname{gap}F\ge .25-\eta\) by Loewner monotonicity without inverting the LDL. This note reports actual measured factor budgets and numerical counts separately from physical support/admission.

Reproducer for the direct DFT shifted factor check: stdin \`OPENBLAS_NUM_THREADS=6 OMP_NUM_THREADS=6 python -uB - 24 0,1,2\`. No repo files.

```python
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as la, time, sys
N=12; TT=18; R=5; V=N**3*TT; n=12*V
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1.,-1.])]
Z=np.zeros((2,2)); I=np.eye(2)
G=[np.block([[Z,-1j*p],[1j*p,Z]]) for p in P]+[np.block([[Z,I],[I,Z]])]
g5=G[0]@G[1]@G[2]@G[3]; gamma=np.repeat(np.tile(np.diag(g5),V),3).real
coord=np.indices((N,N,N,TT)).reshape(4,-1).T; sites=np.arange(V); ds=np.array([N*N*TT,N*TT,TT,1]); x=coord[:,:3]-N//2; s=(x*x).sum(axis=1); use=s<R*R
q=np.zeros((V,4)); q[:,0]=1; u=R*R-s[use]; c=R*R*s[use]
q[use,:]=np.column_stack((c-u*u,2*R*u[:,None]*x[use]))/(c+u*u)[:,None]
def conj(q):
 z=q.copy();z[:,1:]*=-1;return z
def mul(q,p):
 a,b=q[:,0],q[:,1:]; d,e=p[:,0],p[:,1:]
 return np.column_stack((a*d-(b*e).sum(1),a[:,None]*e+d[:,None]*b+np.cross(b,e)))
def rot(q):
 a,b=q[:,0],q[:,1:]; k=np.zeros((V,3,3)); x,y,z=b.T
 k[:,0,1]=-z;k[:,0,2]=y;k[:,1,0]=z;k[:,1,2]=-x;k[:,2,0]=-y;k[:,2,1]=x
 return (a*a-(b*b).sum(1))[:,None,None]*np.eye(3)+2*b[:,:,None]*b[:,None,:]+2*a[:,None,None]*k
rows=[]; cols=[]; data=[]
for j in range(4):
    ext=N if j<3 else TT; nx=sites+ds[j]*(1-ext*(coord[:,j]==ext-1))
    if j<3:
        p=mul(q,conj(q[nx])); w=p[:,1:] * (np.where(coord[:,3]<12,coord[:,3]/11,0)/(1+p[:,0]))[:,None]; nn=(w*w).sum(1)
        ut=np.column_stack((1-nn,2*w))/(1+nn)[:,None]
    else:
        ut=np.zeros_like(q);ut[:,0]=1;ut[coord[:,3]==11]=q[coord[:,3]==11]
    a=rot(ut)
    if j==3:a[coord[:,3]==TT-1]*=-1
    S=g5@(G[j]-np.eye(4))/2
    for l,k in zip(*np.nonzero(S)):
        rr=(sites[:,None]*12+l*3+np.arange(3)).repeat(3,axis=1).ravel()
        cc=np.tile(nx[:,None]*12+k*3+np.arange(3),(1,3)).ravel()
        aa=(S[l,k]*a).ravel()
        mask=abs(aa)>0
        rows.extend((rr[mask],cc[mask]));cols.extend((cc[mask],rr[mask]));data.extend((aa[mask],aa[mask].conjugate()))
ids=np.arange(n)
H=sp.coo_matrix((np.concatenate(data+[4*gamma]),(np.concatenate(rows+[ids]),np.concatenate(cols+[ids]))),shape=(n,n)).tocsr()
print('matrix',H.shape,H.nnz, "Hermitian",np.max(np.abs((H-H.getH()).data),initial=0),flush=True)


H=(H-sp.diags(gamma,format='csr')).tocsr()
del rows,cols,data
import gc;gc.collect()

from scipy.linalg import qr
from scipy.linalg.lapack import dsytrf,dsytrs
from itertools import product,combinations
t0=time.time()
D=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
quats=[]
for k in range(4):
 for e in [-1,1]:
  q=np.zeros(4);q[k]=e;quats.append(q)
quats.extend(np.array(v)/2 for v in product([-1,1],repeat=4))
for i,j in combinations(range(4),2):
 for e,f in product([-1,1],repeat=2):
  q=np.zeros(4);q[i]=e/np.sqrt(2);q[j]=f/np.sqrt(2);quats.append(q)
gg={}; ug={}
for q0 in quats:
 a,b,c,d=q0
 O=np.rint(np.array([[a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c)],[2*(b*c+a*d),a*a-b*b+c*c-d*d,2*(c*d-a*b)],[2*(b*d-a*c),2*(c*d+a*b),a*a-b*b-c*c+d*d]])).astype(int)
 key=tuple(O.ravel())
 if key in gg:continue
 pp=[]
 for w in D:
  y=O@w; pp.append(D.index(tuple(y*y[0])))
 parity=(-1)**sum(pp[u]>pp[v] for u in range(4) for v in range(u+1,4))
 U=np.array([[a-1j*d,-1j*b-c],[-1j*b+c,a+1j*d]])
 ug[key]=(O,U,parity)
 gg[key]=(O,np.kron(U,O), [U[0,0],parity*U[0,0],U[0,0]**3],[U[0,1],parity*U[0,1],U[0,1]**3])
Scoord=np.indices((N,)*3).reshape(3,-1).T
rst=lambda O: ((Scoord-N//2)@O.T+N//2)%N@np.array([N*N,N,1])
rots=np.stack([rst(O) for O,*_ in gg.values()])
dims=[1752,1704,3456]
rng=np.random.default_rng(17)
Jmat=np.kron(np.array([[0,1],[-1,0]],float),np.eye(3))
span=12*N**3
times=[(np.arange(N**3)[:,None]*TT*12+t*12+np.arange(12)).ravel() for t in range(TT)]
def orth(k):
 bs=[];rr=[];cc=[];co=0; pmax=0.;imax=0.
 for j in range(N**3):
  orbit=np.unique(rots[:,j]);
  if j!=orbit[0] or not active[j]:continue
  assert np.all(active[orbit])
  l=len(orbit); n=6*l
  P=np.zeros((n,n),complex); R=np.zeros((n,n),complex)
  for g,(_,T,w,z) in enumerate(gg.values()):
   rs=np.searchsorted(orbit,rots[g,orbit])
   for s,p in enumerate(rs):
    P[6*p:6*p+6,6*s:6*s+6]+= np.conj(w[k])*T*([2,2,4][k]/24)
    R[6*p:6*p+6,6*s:6*s+6]+= np.conj(z[k])*T*([2,2,4][k]/24)
  Jb=np.kron(np.eye(l),Jmat)
  W=-R @ (Jb@P.conj()); Z=np.column_stack((P+W,1j*(P-W)))
  Zr=np.vstack((Z.real,Z.imag))
  Qr,Ur,ip=qr(Zr,pivoting=True,mode="economic",check_finite=False)
  d=np.count_nonzero(abs(Ur.diagonal())>1e-11)
  Q=Qr[:n,:d]+1j*Qr[n:,:d]; C=-R@(Jb@Q.conj())
  pmax=max(pmax,np.max(abs(P@Q-Q),initial=0),np.max(abs(C-Q),initial=0))
  imax=max(imax,np.max(abs(Q.conj().T@Q-np.eye(d)),initial=0))
  for side in (0,1):
   r0=(12*orbit[:,None]+side*6+np.arange(6)).ravel()
   jr,jc=np.where(abs(Q)>1e-14)
   rr.extend(r0[jr]);cc.extend(co+jc);bs.extend(Q[jr,jc]);co+=d
 print('BASIS',k,co, 'projector/involution',pmax,'complex gram',imax,flush=True)
 assert pmax<1e-11 and imax<1e-11
 return sp.csr_matrix((bs,(rr,cc)),shape=(span,co))

xx=Scoord-N//2
active=np.sum(xx**2,axis=1)<25
for k in range(3):
 for sg in (-1,1):
  y=xx.copy();y[:,k]+=sg
  active|=(y*y).sum(1)<25
Jbig=int(sys.argv[1]); L2=Jbig
scoords=np.indices((Jbig,)*3).reshape(3,-1).T
idxJ=lambda C:C@np.array([Jbig**2,Jbig,1])
rep_rot=np.stack([idxJ((scoords@O.T)%Jbig) for O,*_ in ug.values()])
repid=np.arange(len(scoords)); reps=repid==np.min(rep_rot,axis=0)
repi=repid[reps]
rs=[len(np.unique(rep_rot[:,i])) for i in repi]
chi=lambda U,p,k: U[:,0] if k==0 else (p*U[:,0] if k==1 else np.array([U[0,0]**3,np.sqrt(3)*U[0,0]**2*U[1,0],np.sqrt(3)*U[0,0]*U[1,0]**2,U[1,0]**3]))

assert Jbig==24 and L2==24
cp=np.sqrt((1+(np.sqrt(6)+np.sqrt(2))/4)/2)
sp0=np.sqrt((1-(np.sqrt(6)+np.sqrt(2))/4)/2)
zl=np.empty(48,complex);zl[0]=1
for jj in range(1,48):zl[jj]=zl[jj-1]*(cp+1j*sp0)
def greensymbol(t,sel):
 qp=2*scoords[sel]; qq=np.column_stack((np.repeat(qp,L2,axis=0),np.tile(2*np.arange(L2)+1,len(qp))))
 Y=zl[qq].imag; W=np.sum(1-zl[qq].real,axis=1)-1
 D=W[:,None,None]*g5+sum(Y[:,i,None,None]*(1j*g5@G[i]) for i in range(4))
 D/=(W*W+np.sum(Y*Y,axis=1))[:,None,None];ph=zl[(t*(2*np.arange(L2)+1))%48]
 return (D.reshape((-1,L2,4,4))*ph[None,:,None,None]).mean(1)
Fsp=zl[(-2*np.arange(Jbig)[:,None]*(np.arange(N)-N//2)[None,:])%48]/np.sqrt(Jbig)
def dft(A):
 for j in range(3):
  y=np.moveaxis(A,j,0)
  A=np.moveaxis((Fsp@y.reshape((N,-1))).reshape((Jbig,)+y.shape[1:]),0,j)
 return A
ids=idxJ((Scoord-N//2)%Jbig)
def orbits_gram(k,taus,validate=True):
 B=orth(k);d=B.shape[1]; dd=[2,2,4][k]
 F=[]
 for a in range(dd):
  Bout=None
  for g,(_, (O,U,p)) in enumerate(ug.items()):
   idr=rots[g]; P=sp.csr_matrix((np.ones(len(idr)),(idr,np.arange(len(idr)))),shape=(len(idr),len(idr)))
   Sr=sp.kron(P,np.kron(sp.block_diag((U,U)).toarray(),O),format='csr')
   X=(Sr@B)*np.conj(chi(U,p,k)[a])*dd/24
   Bout=X if Bout is None else (Bout+X)
  if a==0: print('ROW ONE defect',k, np.linalg.norm((B-Bout).data),flush=True)
  M=np.empty((len(repi),4,3,d),complex)
  for v in range(0,d,16):
   Y=Bout[:,v:v+16].toarray().reshape(N**3,4,3,-1)
   h=dft(Y.reshape((N,N,N,4,3,-1))).reshape((Jbig**3,4,3,-1))
   M[:,:,:,v:v+16]=h[repi]
  M*=np.sqrt(np.array(rs)/(dd))[:,None,None,None]
  F.append(M)
 if validate:
  vv=np.random.default_rng(191).normal(size=(d,3)); Z0=np.zeros((Jbig**3,4,3,3),complex)
  Z0[ids]=(B@vv).reshape((N**3,4,3,3))
  Zi=np.fft.fftn(Z0.reshape((Jbig,Jbig,Jbig,4,3,3)),axes=(0,1,2)).reshape((Jbig**3,4,3,3))
 K=[]
 for tau in taus:
  g=greensymbol(tau,reps);M=np.zeros((d,d),complex)
  for X in F:
   Y=np.einsum('pij,pjcl->picl',g,X)
   M+=X.reshape(-1,d).conj().T @ Y.reshape(-1,d)
  if validate:
   Zf=np.einsum('pij,pjcl->picl',greensymbol(tau,np.ones(Jbig**3,bool)),Zi)
   Zr=np.fft.ifftn(Zf.reshape((Jbig,Jbig,Jbig,4,3,3)),axes=(0,1,2)).reshape((Jbig**3,4,3,3))[ids]
   brut=B.conj().T@Zr.reshape((-1,3)); print('BRUTE GREEN',k,tau,np.linalg.norm(M@vv-brut)/np.linalg.norm(brut),np.max(abs(M.imag)),flush=True)
  K.append(M.real)
 return K


def freeblocks():
 ss0=np.arange(N**3); Id=sp.eye(N**3,format='csr')
 h=sp.kron(Id,3*np.kron(g5,np.eye(3)),format='csr')
 for mu in range(3):
  yc=Scoord.copy();yc[:,mu]=(yc[:,mu]+1)%N; nei=yc@np.array([N*N,N,1])
  Shift=sp.csr_matrix((np.ones(len(nei)),(ss0,nei)),shape=Id.shape)
  J=g5@(G[mu]-np.eye(4))/2
  W=sp.kron(Shift,np.kron(J,np.eye(3)),format='csr')
  h+=W+W.getH()
 t=sp.kron(Id,np.kron(g5@(G[3]-np.eye(4))/2,np.eye(3)),format='csr')
 return h,t
Hfree,Tfree=freeblocks()
def Bframes(B):
 Bt=B.getH();d=B.shape[1];out=[];js=[];nplus=0;nstar=0;err=0
 for t in range(1,13):
  Hc=H[times[t],:][:,times[t]]-Hfree
  A=(Bt@(Hc@B)).toarray().real
  if t==11: left=A;continue
  if t==12:
   W=H[times[11],:][:,times[12]]-Tfree
   K=(Bt@(W@B)).toarray().real
   A=np.block([[left,K],[K.T,A]])
  A=(A+A.T)*.5
  e,Q=np.linalg.eigh(A)
  err=max(err,np.linalg.norm(A@Q-Q*e,ord=np.inf))
  eps=0.;e=e+eps;nplus+=sum(e>=0);nstar+=sum(abs(e)>1e-10)
  out.append(Q*np.sqrt(abs(e))); js.append(np.where(e>=0,1.,-1.))
 print('B CENTER',d,'nplusJ',nplus,'significant eig',nstar,'sample full eigen residual inf',err,flush=True)
 return out,js,nplus
def buildRelative(k,validate):
 Greens=orbits_gram(k,range(12),validate)
 Q=orth(k);d=Q.shape[1];Ls,J,nplus=Bframes(Q);del Q
 full=12*d;A=np.empty((full,full),order='F')
 for i in range(11):
  for j in range(i+1):
   if i==10 and j==10:
    g0=Greens[0];g1=Greens[1]; Gc=np.block([[g0,g1.T],[g1,g0]])
   elif i==10: Gc=np.vstack((Greens[i-j],Greens[i+1-j]))
   else: Gc=Greens[i-j]
   ix=slice(i*d,full if i==10 else (i+1)*d); jx=slice(j*d,full if j==10 else (j+1)*d)
   z=Ls[i].T@(Gc@Ls[j])
   if i==j:
    z=(z+z.T)*.5;z.flat[::len(z)+1]+=J[i]
   A[ix,jx]=z
 print('REL MATRIX',k,A.shape,'sec',time.time()-t0,flush=True)
 return A,nplus

from fractions import Fraction
from scipy.linalg._decomp_ldl import _ldl_sanitize_ipiv, _ldl_construct_tri_factor
def check(A,pack,st,shift):
 n=len(A)
 for i in range(n):A[i,:i+1]=pack[st[i]:st[i+1]]
 A.flat[::n+1]+=shift
 fac,ip,info=dsytrf(A,lwork=64*n,lower=1,overwrite_a=1)
 if info:raise RuntimeError(('sytrf',info))
 diag=fac.diagonal().copy(); off=[];count=[0,0]
 i=0
 while i<len(ip):
  if ip[i]>0:
   if diag[i]==0:raise RuntimeError('zero 1x1 D')
   count[int(diag[i]<0)]+=1;i+=1
  else:
   a,c,b=map(Fraction,[float(diag[i]),float(diag[i+1]),float(fac[i+1,i])]);de=a*c-b*b
   if de==0:raise RuntimeError('zero 2x2 D')
   if de<0:count[0]+=1;count[1]+=1
   else:count[int(a+c<0)]+=2
   off.append((i,fac[i+1,i]));fac[i+1,i]=0.;i+=2
 for i in range(n):fac[:i,i]=0.
 np.fill_diagonal(fac,1.)
 swap,pivot=_ldl_sanitize_ipiv(ip,True)
 L,perm=_ldl_construct_tri_factor(fac,swap,pivot,True)
 for i in range(n):
  if L[perm[i],i]!=1 or np.any(L[perm[i],i+1:]!=0.):raise RuntimeError('not unit triangular')
 # Positive roundoff majorant using actual factors instead of guessed dsytrf growth.
 row=128;sums=np.zeros(n);db=np.array(diag); ii=np.array([x[0] for x in off],int); sv=np.array([x[1] for x in off])
 if not np.isfinite(L).all():raise RuntimeError('nonfinite L')
 for j in range(0,n,row):sums+=abs(L[j:j+row]).sum(0)
 weights=abs(db)*sums;weights[ii]+=abs(sv)*sums[ii+1];weights[ii+1]+=abs(sv)*sums[ii]
 maxround=0.;erms=np.zeros(n)
 for j in range(0,n,row):
  L0=L[j:j+row];m=len(L0)
  C=L0*db[None,:]
  C[:,ii]+=L0[:,ii+1]*sv;C[:,ii+1]+=L0[:,ii]*sv
  Y=C@L[:j+m].T
  for i in range(j,j+m):
   # upper triangle reconstructed from the exact symmetric product; accumulate lower once
   z=Y[i-j,:i+1]-pack[st[i]:st[i+1]];z[i]-=shift
   az=abs(z)
   erms[i]+=az.sum();erms[:i]+=az[:i]
  maxround=max(maxround,np.max(abs(L0)@weights))
  if j%(4096)==0:print('reconstruction progress',shift,j,n,'sec',time.time()-t0,flush=True)
 multbound=maxround * (4*n+100)*2.**-53*(1+1e-8)
 err=(max(erms)+multbound)*(1+1e-8)+1e-11
 print('VERIFIED FACTOR BUDGET',shift,'signs',count,'measured row abs',max(erms),'round addition',multbound,'combined',err,'sec',time.time()-t0,flush=True)
 return count,err
for k in map(int,sys.argv[2].split(',')):
 A,j=buildRelative(k,False);n=len(A);st=np.r_[0,np.cumsum(np.arange(1,n+1,dtype=np.int64))]
 z=np.empty(st[-1])
 for i in range(n):z[st[i]:st[i+1]]=A[i,:i+1]
 for shift in [-.25,.25]:
  counts,error=check(A,z,st,shift)
  print('SHIFT',k,shift,'B positive',j,'effective difference',counts[0]-j,'factor backward',error,flush=True)

```

## Completed factor checks

Both relative shifts ±.25 gave identical signed counts in all three sectors, matching the unshifted values above. Numeric streamed factor reconstruction error bounds (−,+) were U (9.204e−9,2.162e−8), U′ (1.562e−9,6.441e−9), Γ8 (9.732e−7,5.916e−7); maximum actual row-absolute reconstruction residual was of order 7e−12. All D block signs were computed exactly from binary dyadic entries; L and permutation triangularity verified exactly in the emitted factors. The independent strong-seed theorem is context for physical admission, not an assumption retroactively applied to this data.
