# Complete numerical endpoint inertia, N=12 seam (loose cap)

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

At canonical Wilson kernel mass M=1, the real cyclic time-slab LDL calculation completed all representative cubic blocks of the same exactly collar-admitted rational N=12 AP seed. Inertia pairs (positive, negative): U dim 21,024 = (10,514, 10,510); U′ dim 20,448 = (10,224, 10,224); Sym³U dim 41,472 = (20,736, 20,736). The last block's minimum reported pivot-block eigenvalue magnitude was 1.00459, partial-isometry defect 2.78e-16 and maximum sampled relative Schur solve residual 1.71e-13. Multiplicities 2, 2 and 4 give the full numerical pair (124,420, 124,412), trace sign +8 and numerical overlap index −4. The first two sectors also kept the same counts under both ±.7 numerical shifts; no certified gap follows. This is a deterministic complete Float64 inertia, not an integer assignment from the earlier stochastic trace. It does not certify interval signs, overlap minimal nullity, or the canonical N≥36 embedding. No scoring credit.

## Original reduction and time-slab reproducer

# Native N=12 Wilson endpoint inertia by exact symmetry and numerical cyclic-time Schur

This is the identical admitted rational N=12 AP seed, canonical Wilson mass M=1; not an N≥36 physical-cutoff claim. We implemented the 00:12 exact cubic multiplicity reduction with a real form on every time slice. Each time slice has orbit-local dimension 1,752 (U), 1,704 (U′), or 3,456 (Sym³ U); the entire trajectory is block tridiagonal in time plus the original AP seam and uses all physical degrees of freedom in each sector. Orthogonal basis pivots are Float64 realizations of the exact projection spaces, with numerical image, real antiunitary and orthogonality checks. Compression checks projected reality and representative action invariance before proceeding.

For a given real block, retain time 0 as a cyclic border, eliminate time 1 through time N−2 by symmetric pivoted LDL and exact Schur recurrence, updating only the border, next slab and their mutual coupling. Finish with a 2-slab border/chiral corner. Haynsworth inertia additivity over invertible eliminated blocks proves that the resulting count is the count of the complete compressed operator in exact arithmetic. LAPACK dsytrf/dsytrs running Float64 is numerical, not interval-certified. We count both 1×1 and 2×2 LDL D block eigenvalue signs. Approximate least D pivot magnitude is a factorization diagnostic, not the physical H spectral gap.

Reproducer: retain the 22:42 Python through H assembly (omit the low-eigenvalue branches), modify to H at canonical Wilson mass 1, append the following.
```python
H=(H-sp.diags(gamma,format='csr')).tocsr()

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
gg={}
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
 gg[key]=(O,np.kron(U,O), [U[0,0],parity*U[0,0],U[0,0]**3],[U[0,1],parity*U[0,1],U[0,1]**3])
Scoord=np.indices((N,)*3).reshape(3,-1).T
rst=lambda O: ((Scoord-N//2)@O.T+N//2)%N@np.array([N*N,N,1])
rots=np.stack([rst(O) for O,*_ in gg.values()])
dims=[1752,1704,3456]
rng=np.random.default_rng(17)
Jmat=np.kron(np.array([[0,1],[-1,0]],float),np.eye(3))
span=12*N**3
times=[(np.arange(N**3)[:,None]*N*12+t*12+np.arange(12)).ravel() for t in range(N)]
def orth(k):
 bs=[];rr=[];cc=[];co=0; pmax=0.;imax=0.
 for j in range(N**3):
  orbit=np.unique(rots[:,j]);
  if j!=orbit[0]:continue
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
 assert co==dims[k] and pmax<1e-11 and imax<1e-11
 return sp.csr_matrix((bs,(rr,cc)),shape=(span,co))
def build(k):
 B=orth(k); Bt=B.getH().tocsr()
 def conv(t,u):
  W=H[times[t],:][:,times[u]]
  A=(Bt @ (W@B)).tocsr()
  im=np.max(abs(A.data.imag),initial=0)
  ze=rng.normal(size=A.shape[1]); Wz = W@(B@ze); ri=np.linalg.norm(Wz-B@(A@ze))/max(1,np.linalg.norm(Wz))
  if im>1e-11 or ri>1e-11: raise RuntimeError(('projection',t,u,im,ri))
  A.data=np.ascontiguousarray(A.data.real)
  A.eliminate_zeros()
  return A
 D=[conv(t,t).toarray(order='F') for t in range(N)]
 off=[conv(t,t+1).toarray(order='F') for t in range(N-1)]
 F=conv(0,N-1).toarray(order='F')
 print('COMPRESSED',k,D[0].shape,'sec',time.time()-t0,flush=True)
 return D,off,F
def state(A):
 fac,ip,ifail=dsytrf(A,lower=1,overwrite_a=1)
 if ifail:raise RuntimeError('sytrf info '+str(ifail))
 signs=[0,0]; m=np.inf;s=0
 while s<len(ip):
  if ip[s]>0: e=[fac[s,s]];s+=1
  else: e=np.linalg.eigvalsh([[fac[s,s],fac[s+1,s]],[fac[s+1,s],fac[s+1,s+1]]]);s+=2
  for y in e: signs[int(y<0)]+=1;m=min(m,abs(y))
 return fac,ip,signs,m
def inertia(D,off,F,shift):
 d=len(F); ans=np.zeros(2,int); mp=np.inf; resid=0.; aux=0.
 C=D[0].copy(order='F'); Ai=D[1].copy(order='F'); fi=off[0].copy(order='F')
 C.flat[::d+1]+=shift;Ai.flat[::d+1]+=shift
 for j in range(1,N-1):
  orig = Ai.copy() 
  af,ip,sg,m=state(Ai)
  mp=min(m,mp);ans+=sg
  rhs=np.asfortranarray(np.column_stack((fi.T,off[j])))
  xx,b=dsytrs(af,ip,rhs,lower=1,overwrite_b=0)
  if b: raise RuntimeError('sytrs info '+str(b))
  probe=xx[:,::min(43,d)]
  rr=orig@probe-rhs[:,::min(43,d)]
  resid=max(resid,np.linalg.norm(rr)/max(1,np.linalg.norm(rhs[:,::min(43,d)])))
  aux=max(aux,np.max(abs(xx)))
  C-=fi@xx[:,:d]
  Ai=D[j+1]-off[j].T@xx[:,d:]
  Ai=np.asfortranarray((Ai+Ai.T)/2);Ai.flat[::d+1]+=shift
  fi=np.asfortranarray(-fi@xx[:,d:])
  if j==N-2: fi+=F
  print('eliminate',j,sg,'pivot',m,'res',resid,'sec',time.time()-t0,flush=True)
 End=np.empty((2*d,2*d),order='F');End[:d,:d]=(C+C.T)/2;End[d:,d:]=Ai;End[:d,d:]=fi;End[d:,:d]=fi.T
 af,ip,sg,m=state(End);ans+=sg
 print('INERTIA',shift,ans,'SIG',ans[0]-ans[1],'MINPIVOT',min(m,mp),'sample RelRes',resid,'max sol at steps',aux,'sec',time.time()-t0,flush=True)
for k in map(int,sys.argv[1].split(',')):
 D,off,F=build(k)
 for shift in map(float,sys.argv[2:]):inertia(D,off,F,shift)

```
Invoke via stdin `OPENBLAS_NUM_THREADS=6 OMP_NUM_THREADS=6 python -uB - 0,1,2 0`. First argument gives the reduced sectors, remaining arguments spectral shifts to add to each original diagonal. Computed numerical data below.

- U, dimension 21,024: (n+,n-)=(10514,10510), signature +4. Q / real form max defect 1.78e−16, Gram defect 6.67e−16; minimum |pivot eigenvalue| .9090248893, sampled relative Schur solve residual ≤2.43e−14, total elapsed 21.1 s. This block contributes −4 in the index formula, but no full value can be deduced until all three complete.
- U′, dimension 20,448: (n+,n−)=(10224,10224), signature 0. Q / real form max defect 1.78e−16, Gram defect 1.11e−15, minimum |pivot eigenvalue| 2.65465906, sampled solve relative residual ≤2.18e−15, cumulative total 40.3 s. The third Sym³ U projection succeeded with real/involutive defect 3.89e−16 and Gram defect 4.79e−16; time-slab factorization is still running.

## Rank-half exact recurrence for the third block

Interior temporal transport is identity. In every real multiplicity slab the γ4 swap has its two Weyl bases aligned orbitwise. Thus the interior temporal H off-diagonal is exactly U Vᵀ, U=-γ5V, with V the orthonormal (1,-1)/√2 frame on paired Weyl columns, U=(-1,-1)/√2. Original temporal seam still uses its full independently compressed gauge link and AP sign. Start border coupling U R Vᵀ with R=I. If Xv=A_i^-1 V and Xu=A_i^-1 U, update the border C by −U R(VᵀXv)RᵀUᵀ, next diagonal by −V(UᵀXu)Vᵀ, and R→−R(VᵀXu); final border coupling adds the literal seam. This halves RHS dimensions and reduces most cubic products to half-sized frames. The original recurrence and this variant count the same Schur inertia algebraically; runtime independent zero check on the largest sector was attempted, but the original larger-memory process was killed after five eliminations under parallel validation load. This is a computational scaling fact, not gauge-field evidence.

Reproduce by retaining row index pairs when the two Weyl orbital bases are appended in orth: insert `iA.extend(range(co,co+d)); iB.extend(range(co+d,co+2*d))` immediately before `for side in (0,1):`, initialize iA/iB as empty and set global `pairs=(np.array(iA),np.array(iB))` before returning. Replace final run loop with:
```python
def fast(D,off,F,shift):
 d=len(F); pa,pb=pairs; h=d//2; z=np.arange(h); x0=np.sqrt(.5)
 V=np.zeros((d,h)); U=V.copy(); V[pa,z]=x0;V[pb,z]=-x0;U[pa,z]=-x0;U[pb,z]=-x0
 uv = U @ V.T
 amax=max(np.max(abs(T-uv)) for T in off)
 del uv
 if amax>1e-11:raise RuntimeError(("partial isometry",amax))
 frame=[np.ix_(q,r) for q in (pa,pb) for r in (pa,pb)]
 def addition(A,T,coeff):
  for ix,c in zip(frame,coeff):A[ix]+=c*T
 def Ot(X,z):return x0*(z[0]*X[pa]+z[1]*X[pb])
 C=D[0].copy(order='F'); Ai=D[1].copy(order='F'); R=np.eye(h)
 C.flat[::d+1]+=shift;Ai.flat[::d+1]+=shift
 rhs=np.asfortranarray(np.column_stack((V,U)))
 ans=np.zeros(2,int);mp=np.inf;resid=0.
 for j in range(1,N-1):
  ij=np.arange(0,d,43)
  orig=Ai.copy()
  af,ip,sg,m=state(Ai);ans+=sg;mp=min(m,mp)
  X,c=dsytrs(af,ip,rhs,lower=1,overwrite_b=0)
  if c: raise RuntimeError(('dsytrs',c))
  resid=max(resid,np.linalg.norm(orig@X[:,ij]-rhs[:,ij])/np.linalg.norm(rhs[:,ij]))
  Xv=X[:,:h];Xu=X[:,h:]; B=Ot(Xv,(1,-1)); M=Ot(Xu,(-1,-1)); Q=Ot(Xu,(1,-1))
  Y=R@B@R.T; Y=(Y+Y.T)/2
  addition(C,Y,[-.5]*4)
  Ai=D[j+1].copy(order="F"); M=(M+M.T)/2
  addition(Ai,M,[-.5,.5,.5,-.5]);Ai.flat[::d+1]+=shift
  R=-R@Q
  print('fast eliminate',j,sg,'pivot',m,'res',resid,'sec',time.time()-t0,flush=True)
 fi=F.copy(order="F")
 addition(fi,R,[-.5,.5,-.5,.5])
 End=np.empty((2*d,2*d),order='F');End[:d,:d]=(C+C.T)/2;End[d:,d:]=Ai;End[:d,d:]=fi;End[d:,:d]=fi.T
 af,ip,sg,m=state(End);ans+=sg
 print('FAST INERTIA',shift,ans,'SIG',ans[0]-ans[1],'MINPIVOT',min(m,mp),'ISOMETRYDEFECT',amax,'sample RelRes',resid,'sec',time.time()-t0,flush=True)
for k in map(int,sys.argv[1].split(',')):
 D,off,F=build(k)
 for shift in map(float,sys.argv[2:]): fast(D,off,F,shift)

```
