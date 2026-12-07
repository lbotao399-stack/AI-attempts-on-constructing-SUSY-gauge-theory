# Larger geometry: support-weighted free Green comparison and rectangular padded inertia certificate

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

Use the identical compact rational gauge perturbation certified on the admitted N12 seed. After AP seam relocation, its ordinary changed temporal link is 11→12 and the free AP sign is placed at the untouched temporal wrap; spatial perturbations are on time 1…11. The support includes time end points 1 and 12: an N12 time image can thus be at distance 1.

## Support-weighted resolvent computation

For each site x define w_x as the sum of operator norms of incident oriented changed-link contributions (one unoriented edge per pair): \(b_{xy}=\|\operatorname{Ad}U_{xy}-I\|=2|\operatorname{Im}q_{xy}|\), since the affected spin projector is norm one. With \(D=\operatorname{diag}(\sqrt{w_x})\), write the exact compact perturbation \(B=DKD\), \(K=K^*, \|K\|\le1\) from the weighted scalar Schur estimate with positive weight \(\sqrt{w_x}\). Zero-weight sites are omitted. The actual support's Float64 summary is 8,877 sites spanning spatial coordinates [-5,5] and t=1…12, with max w=7.73081588. The reference physical index and gap g give \(\|(I+KD H_{0,\mathrm{ref}}^{-1}D)^{-1}\|\le 1+\max w/g\) by the exact resolvent identity. Thus one sufficient transfer criterion is
\[
 \|D(H_{0,\mathrm{new}}^{-1}-H_{0,\mathrm{ref}}^{-1})D\| <
 \frac1{1+\max w/g}.
\]
For g=.6999 this illustrative threshold is .0830179. The spectral-flow index is constant under the intervening Schur-kernel interpolation if the norm criterion passes; use the bordered relative inertia proof for K singular.

For the free Wilson inverse scalar-plus-vector symbol, the geometric spin kernel block is \(\gamma_5(a+\gamma\cdot b)\) with real a,b and exact norm \(|a|+|b|\); color is identity. The absolute-entry spin-block positive majorant is \(W_{xy}=\sqrt{w_xw_y} (|a(\Delta)|+|b(\Delta)|)\) for the difference of the two true finite free Green kernels. Its Schur positive row bound \(\max_x(Wu)_x/u_x\) upper-bounds the desired weighted operator, not conversely. The minimum ratio during power iteration lower-bounds only the positive majorant's Perron radius, not the true cancellation-sensitive weighted Green difference. Numerical DFT with exact AP twist and actual support-weight matrix gives:

| Reference → target | Uniform-row upper | Later positive-row upper | Later positive-row lower |
|---|---:|---:|---:|
| 12⁴ → 36⁴ | 2.37405 | 1.44339 | 1.25972 |
| 12⁴ → 12³×18 | 2.28952 | 1.36520 | 1.21560 |
| 12³×18 → 36⁴ | .98710 | .44135 | .44022 |
| 18⁴ → 36⁴ | .01409 | .007955 | .0074818 |
| 20⁴ → 36⁴ | .0029785 | .001682 | .0015879 |
| 24⁴ → 36⁴ | .00014184 | .00007988 | .00007577 |

These are scalar Float64 majorant pilot values, not interval-enclosed. They show that the **straight positive-majorant proof** cannot close directly from N12 at the estimated norms (not that transfer itself fails); a genuinely padded spatial reference appears sufficient with a much weaker local gap (e.g. if a future 18⁴ exact reference gap is verified above about .12 and the uniform .0141 bound is made rigorous). Spatial padding at \(N=18\) has not been certified. The reference used in the first two data rows truly has unavoidable time wrap distance 1; shifting the cut alone does not change distance.

Reproducer: run with positional arguments (spatial reference, temporal reference, spatial target, temporal target); print later values after 8+ cycles. Raise the loop to 12 updates for the last five rows.

```python

import numpy as np,sys,time
s0=int(sys.argv[1]);t0=int(sys.argv[2]);s1=int(sys.argv[3]);t1=int(sys.argv[4]); n=12;R=5; tm=time.time()
xs=np.indices((n,n,n)).reshape(3,-1).T-6; rr=np.sum(xs**2,axis=1); idx=np.arange(len(xs));
def Q(x):
 r=np.sum(x**2,axis=1); out=np.zeros((len(x),4),float);out[:,0]=1
 f=r<R*R;u=R*R-r[f];c=R*R*r[f]
 out[f]=np.column_stack([c-u*u,2*R*u[:,None]*x[f]])/(c+u*u)[:,None];return out
def adjb(a,b):
 # imaginary quaternion component of a * conj b
 return -a[:,0,None]*b[:,1:]+b[:,0,None]*a[:,1:]-np.cross(a[:,1:],b[:,1:])
q=Q(xs); W=np.zeros((len(xs),12))
for mu in range(3):
 ys=xs.copy();ys[:,mu]=(ys[:,mu]+7)%12-6; j=(ys+6)@np.array([144,12,1]);r=Q(ys)
 v=adjb(q,r);h=((q*r).sum(1));w=v/(1+h)[:,None]
 for t in range(1,12):
  a=w*t/11;bn=4*np.linalg.norm(a,axis=1)/(1+(a*a).sum(1))
  W[:,t-1]+=bn;W[j,t-1]+=bn
bn=2*np.linalg.norm(q[:,1:],axis=1)
W[:,10]+=bn;W[:,11]+=bn
XZ=np.column_stack([np.repeat(xs,12,axis=0),np.tile(np.arange(1,13),len(xs))]);f=W.ravel()>1e-15;x=XZ[f];w=np.sqrt(W.ravel()[f])
print('support',len(x),'max w^2',max(w*w),'span',np.min(x,axis=0),np.max(x,axis=0),'threshold at gap .6999',1/(1+max(w*w)/.6999),flush=True)
dd=tuple(2*(np.max(x,axis=0)-np.min(x,axis=0))+1)
dcoords=np.indices(dd).reshape(4,-1)-(np.array(dd)//2)[:,None]
def GK(S,T):
 dims=(S,S,S,T); ps=[2*np.pi*(np.fft.fftfreq(j)+(0.5/j if k==3 else 0)) for k,j in enumerate(dims)]
 p=[v.reshape([len(v) if k==j else 1 for j in range(4)]) for k,v in enumerate(ps)]
 W=sum(1-np.cos(a) for a in p)-1;den=W**2+sum(np.sin(a)**2 for a in p)
 si=tuple(dcoords[k]%dims[k] for k in range(4))
 ph=np.exp(1j*np.pi*dcoords[3]/T)
 out=[]
 for v in [W]+[1j*np.sin(a) for a in p]:
  y=np.fft.ifftn(v/den)[si]*ph
  print('kernel',S,T,'imag max',np.max(abs(y.imag)),flush=True)
  out.append(y.real)
 return np.array(out)
K=GK(s1,t1)-GK(s0,t0);a=(abs(K[0])+np.sqrt((K[1:]**2).sum(0))).reshape(dd)
offset=(np.array(dd)//2)
cs=np.array([dd[1]*dd[2]*dd[3],dd[2]*dd[3],dd[3],1])
ar=a.ravel(); key=(x@cs); shift=offset@cs
def mul(z):
 out=[]
 for j in range(0,len(x),96):
  p= key[j:j+96,None]-key[None,:]+shift
  out.extend(w[j:j+96]*(ar[p]@(w*z)))
 return np.array(out)
z=np.ones(len(w)); lo=0
for i in range(8):
 y=mul(z); xx=y/z
 print('positive weighted majorant',i,'lower',np.min(xx),'upper',np.max(xx),'elapsed',time.time()-tm,flush=True)
 z=y/np.mean(y)

```

## Temporally padded actual operator (12³×18 AP)

Pad the same rational compact perturbation by identity links; maintain exact original cubic symmetry in spatial directions and move AP sign only on untouched 17→0. Degrees 373,248 raw; all three complex multiplicity dimensions grow by factor 18/12 with the same per-slab orbit basis and real form. Independent full expanded squared PSD Cholesky is in progress. A raw signed one-time-slab elimination genuinely has a near-zero t11 pivot (open boundary mode); this is not a claim that the full padded operator is singular.

Use the six entirely flat time slices (12…17) as a separate open tail. At spatial momentum p, decompose the tail Hermitian symbol into the temporal piece plus \(W_s(p)\gamma_5\), and \(i\gamma_5\sum \gamma_j\sin p_j\), which anticommutes with the former. Hence its nonzero-p gap is at least \((\sum\sin^2 p_j)^{1/2}\) whenever some sine is nonzero; on the N12 spatial grid this is at least .5. When all sines vanish but \(p\neq0\), \(W_s\ge2\) and the open temporal spin partial shift has norm ≤1, giving gap≥1. Exactly \(p=0\) has four spin boundary zeros (two at each end in opposite γ4 spaces), all others at ±1; with three colors, keep twelve literal zero modes. Dropping them from the Schur would change the index.

The free open tail has balanced nonzero inertia at each p. At p≠0, a product \(\gamma_4\gamma_{\widehat p}\gamma_r\) with \(r\perp p\) in spatial spin direction commutes with the two gamma matrices in the Dirac tail and anticommutes with \(\gamma_5\), hence flips the Hermitian spectrum. Here \(\widehat p\) can be chosen along the spatial sine vector when nonzero; for zero spatial kinetic term use \(\gamma_4\) alone to flip H. The exact kept boundary subspace contains one multiplicity in U and one in Sym³ at each end by spin 1/2⊗adjoint \(2\otimes3=2+4\), and none in U′. Retain these as final extra rows with literal seam couplings. The tail pseudoinverse is analytically bounded by 2, so exact-vs-binary64 symbol errors can be bounded via directly replayed per-mode residuals. Both a normal FFT-based pilot and a direct normalized radix-free 12-point DFT replay with explicit sine/cosine values in \(\mathbb Q(\sqrt3)\) are running; the direct replay gives bounded ordinary 12-term dot products instead of requiring internal FFT error analysis. Both leave only the original twelve core slices and 0/2 retained multiplicity boundary modes for signed elimination. The expanded positive-square result independently bounds the exact Schur gap, since its inverse is the retained principal subblock of the inverse full padded operator.

## Signed padded endpoint and exact sectors

Exact balance of the eliminated free tail **within cubic multiplicity sectors** follows without p-dependent spin gauge choices. On \(p\ne0\), homotope temporal hopping to zero preserving the sine (and unchanged a(q)); the analytic lower bound remains positive, including nonzero 0/π corners. Then switch spatial sine off at fixed \(a(q)=\sum_j(1-\cos p_j)>0\). Both deformations are cubic covariant. The limit \(a(q)\gamma_5\) is sign-balanced in each sector since \(\gamma_4\) commutes cubic rotations and exchanges chiral halves. At \(p=0\), temporal staggering anticommutes with the pure open shift and commutes cubic rotations; the nonzero complement remains balanced after retaining its exact boundary kernel. This proves balance without interpreting computed tail sign values.

Actual FFT-core signed counts on the retained dimensions are U (10515,10511), U′ (10224,10224), Sym³ (20737,20737); the largest raw indefinite factor backward budget is \(9.33824\times10^{-5}\), minimum certified-center D-gap about .00269835. DFT replay already independently confirms first two sectors. After restoring the exact tail (m_tail=10510,10224,20734 multiplicity dimensions), rectangular full multiplicity counts are (15770,15766), (15336,15336), (31104,31104). Physical aggregate numerical count (186628,186620), index −4. All six retained zero-frame audits satisfy projector residual ≤\(8.45\times10^{-15}\), Gram defect ≤\(4.45\times10^{-16}\), and exact ranks 1/0/1 at both ends. The full padded positive-square check passed first two sectors; largest initially hit the compute memory limit under concurrent replay and is restarted. Do not yet interpret anisotropic integer as a proved isotropic cutoff result.

A further spectral sanity check: the actual signed weighted operator \(D\Delta G D\), realized by a compact displacement FFT matvec, was numerically Lanczos-bounded **from below in modulus** by Ritz values near ±.18070547 from 12³×18 to 36⁴ (residual below \(1.6\times10^{-6}\)). This diagnostic is not interval-enclosed; it indicates why the unrefined norm threshold .083 is unlikely despite signed cancellations. It does not show the transfer itself fails, because the local reference inverse bound in this sufficient criterion can be sharpened.

### Padding reproducers

All code follows. To run the signed direct DFT method, concatenate blocks A, B, C, D then invoke \`OPENBLAS_NUM_THREADS=3 OMP_NUM_THREADS=3 python -uB - 0,1,2\` via stdin. To run independent padded square-positive verification concatenate A, B, E then invoke similarly (sector input 0,1,2 or individual sector 2). The padded spatial shape remains 12³ in both cases. On memory-constrained hardware do not overlap all repeats. Exact raw blocks are the same rational quaternion data as prior rounds.

### A: raw padded native stencil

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

```
### B: cubic projector and compressed slabs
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
times=[(np.arange(N**3)[:,None]*TT*12+t*12+np.arange(12)).ravel() for t in range(TT)]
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
 D=[conv(t,t) for t in range(TT)]
 off=[conv(t,t+1) for t in range(TT-1)]
 F=conv(0,TT-1)
 print('COMPRESSED',k,D[0].shape,'sec',time.time()-t0,flush=True)
 return D,off,F

```
### C: signed cyclic retained core verifier
```python
from scipy.linalg import eigh
u=2.**-53
def g(n):return 1.01*(n+4)*u/(1-(n+4)*u)
def nb(A):
 if not np.isfinite(A).all():raise RuntimeError('nonfinite')
 return (np.sqrt(np.linalg.norm(A,1)*np.linalg.norm(A,np.inf))+1e-270)*(1+1e-10)
def prod(A,B):
 err=g(A.shape[1])*nb(A)*nb(B)
 return A@B,err
def sym(A):
 z=(A+A.T)*.5
 return z, g(2)*nb(A)
def certify(A):
 n=len(A); aa=nb(A)
 w,Q=eigh(A,lower=True,driver='evd',check_finite=False,overwrite_a=False)
 q=nb(Q)
 Delta=Q.T@Q-np.eye(n)
 gd=nb(Delta)+g(n)*q*q+g(2)*(q*q+1)
 if gd>=.01:raise RuntimeError(('nonGram',gd))
 r=nb(A@Q-Q*w)+g(n)*aa*q+g(2)*max(abs(w))*q+g(2)*(aa*q+max(abs(w))*q)
 E=(r/np.sqrt(1-gd)+2*np.sqrt(1+gd)*max(abs(w))*gd/(1-gd))*(1+1e-9)
 y=(min(abs(w))-E)*(1-1e-9)
 if y<=0:raise RuntimeError(('nonpivot',min(abs(w)),E))
 return (int(sum(w>0)),int(sum(w<0))),y,E,w,Q
def certify_cyc(D,off,F0,E0,E1,shift=0.):
 F=F0.toarray(order='F'); d=len(F); C=D[0].toarray(order='F'); Ai=D[1].toarray(order='F'); Fi=off[0].toarray(order='F')
 C.flat[::d+1]+=shift;Ai.flat[::d+1]+=shift
 error=g(2)*(nb(C)+nb(Ai)+2*abs(shift)); gap=np.inf; ans=np.zeros(2,int); K=np.eye(11)
 for j in range(1,11):
  O=off[j].toarray(order='F'); B=np.column_stack((Fi.T,O))
  cnt,gj,err0,w,Q=certify(Ai)
  ans+=cnt;gap=min(gap,gj)
  X=Q@((Q.T@B)/w[:,None]); X1,X2=X[:,:d],X[:,d:]
  bx=nb(X);b=nb(B);aj=nb(Ai)
  r=nb(Ai@X-B)+g(d)*aj*bx+g(2)*(aj*bx+b)
  # A center and X are declared the exact real matrices given by their binary64 entries.
  p,ep=prod(Fi,X1); Z=(C-p); ez=g(2)*(nb(C)+nb(p)); C,es=sym(Z);ec=ep+ez+es
  T,et=prod(O.T,X2); Z=D[j+1].toarray(order='F')-T
  ez=g(2)*(nb(Z)+2*nb(T));Ai,es=sym(Z);Ai.flat[::d+1]+=shift
  en=et+ez+es+g(2)*(nb(Ai)+2*abs(shift))
  Fi,ef=prod(-Fi,X2)
  if j==10:
   Fi+=F;ef+=g(2)*(nb(Fi)+2*nb(F))
  # bound residual of exact block congruence by the right solve error and literal block update roundoff.
  error+=1.0000001*(r*(1+bx)+ec+en+ef)
  # positive comparison matrix for inverse of entire unit block-lower factor
  if j<10:K[j,j-1]-=nb(X2)
  else:K[10,j-1]-=nb(X2)
  K[10,j-1]-=nb(X1)
  print('verify slab',j,cnt,'g',gj,'ldl eig perturb',err0,'r',r,'E cumulative',error,'mult',nb(X1),nb(X2),'sec',time.time()-t0,flush=True)

 nz=E0.shape[1];End=np.zeros((2*d+nz,2*d+nz),order='F')
 End[:d,:d]=(C+C.T)/2;End[d:2*d,d:2*d]=Ai;End[:d,d:2*d]=Fi;End[d:2*d,:d]=Fi.T
 End[:d,2*d:]=E0;End[d:2*d,2*d:]=E1;End[2*d:,:d]=E0.T;End[2*d:,d:2*d]=E1.T
 cnt,gj,err0,*_=certify(End);ans+=cnt;gap=min(gap,gj)

 print('UNSHIFTED INDEFINITE',shift,ans,'raw backward budget',error,'smallest D absolute eigenvalue lower',gap,'sec',time.time()-t0,flush=True)


```
### D: direct real-space DFT/tail Schur
```python

L=TT-12
O=g5@(G[3]-np.eye(4))/2

root=np.sqrt(3.)*.5
cos=np.array([1.,root,.5,0.,-.5,-root,-1.,-root,-.5,0.,.5,root]);sin=np.array([0.,.5,root,1.,root,.5,0.,-.5,-root,-1.,-root,-.5])
symb=np.empty((2,2,N**3,4,4),complex)
mx=0.; norms=0.
for j,q in enumerate(Scoord):
 Ws=np.sum(1.-cos[q]); W=g5@(Ws*np.eye(4)+sum(1j*G[k]*sin[q[k]] for k in range(3)))
 Htail=np.kron(np.eye(L),W)+np.kron(np.eye(L,k=1),O)+np.kron(np.eye(L,k=-1),O.conj().T)
 if j==0: R=Htail.copy()
 else: R=np.linalg.solve(Htail,np.eye(4*L))
 Target=Htail@Htail if j==0 else np.eye(4*L)
 mx=max(mx,np.linalg.norm(Htail@R-Target))
 norms=max(norms,np.sqrt(np.linalg.norm(R,1)*np.linalg.norm(R,np.inf)))
 for a in range(2):
  for b in range(2):
   ia=a*4*(L-1);ib=b*4*(L-1);symb[a,b,j]=R[ia:ia+4,ib:ib+4]
print('DIRECT TAIL',L,'mode inverse max Frobenius residual',mx,'max inverse 1-inf bound',norms,flush=True)
qxy=(np.arange(N)[:,None]*np.arange(N)[None,:])%12
Four=(cos[qxy]-1j*sin[qxy])/np.sqrt(12.)
def DFT(A,back=False):
 T=Four.conj() if back else Four
 for j in range(3):
  y=np.moveaxis(A,j,0)
  A=np.moveaxis((T @ y.reshape((N,-1))).reshape(y.shape),0,j)
 return A
def bcore(k):
 B=orth(k);Bt=B.getH();d=B.shape[1]
 def conv(t,u):
  Raw=H[times[t],:][:,times[u]]
  A=(Bt@(Raw@B)).tocsr(); assert np.max(abs(A.data.imag),initial=0)<1e-11
  A.data=A.data.real.copy()
  return A
 D=[conv(t,t) for t in range(12)]; off=[conv(t,t+1) for t in range(11)]
 C=conv(0,TT-1); U=conv(11,12)
 def RR(a,b):
  Hg=symb[a,b].reshape((N,N,N,4,4))
  out=np.empty((d,d))
  for j in range(0,d,24):
   Z=B[:,j:j+24].toarray().reshape((N,N,N,4,3,-1))
   X=DFT(Z)
   X=np.einsum('...ij,...jcb->...icb',Hg,X)
   Y=(Bt@DFT(X,True).reshape((span,-1)))
   assert np.max(abs(Y.imag),initial=0)<1e-10
   out[:,j:j+24]=Y.real
  return out
 GL=RR(0,0); GR=RR(1,1); GX=RR(1,0)
 D[0]=(D[0]-sp.csr_matrix((C@(C@GR.T).T + (C@(C@GR.T).T).T)/2)).tocsr()
 D[11]=(D[11]-sp.csr_matrix((U@(U@GL.T).T + (U@(U@GL.T).T).T)/2)).tocsr()
 F=sp.csr_matrix(-C@(U@GX.T).T)
 def zero(s):
  Q=np.vstack((np.eye(2),s*np.eye(2)))/np.sqrt(2.)
  K=np.kron(Q,np.eye(3))/np.sqrt(N**3)
  Z=np.tile(K,(N**3,1))
  Cq=Bt@Z
  Qr,R,p=qr(np.column_stack((Cq.real,Cq.imag)),pivoting=True,mode='economic')
  n=np.count_nonzero(abs(np.diag(R))>1e-10)
  return Qr[:,:n]
 ZL=zero(-1);ZR=zero(1)
 assert ZL.shape[1]==ZR.shape[1]==(0 if k==1 else 1)
 E0=np.column_stack((np.zeros((d,ZL.shape[1])),C@ZR));E1=np.column_stack((U@ZL,np.zeros((d,ZR.shape[1]))))
 print('TAIL COMPRESSION COMPLETE',k,d,E0.shape[1],time.time()-t0,flush=True)
 return D,off,F,E0,E1
for j in map(int,sys.argv[1].split(',')):
 D,O0,F,E0,E1=bcore(j);certify_cyc(D,O0,F,E0,E1,0.)

```
### E: full expanded padded positive-square verifier
```python
from scipy.linalg import cholesky,solve_triangular
u=2.**-53
def g(n):return 2.05*(n+4)*u/(1-(n+4)*u)
def nb(A):
 if not np.isfinite(A).all():raise RuntimeError('nonfinite')
 return (np.sqrt(np.linalg.norm(A,1)*np.linalg.norm(A,np.inf))+1e-270)*(1+1e-10)
def sn(A):
 return float(np.sqrt(abs(A).sum(0).max()*abs(A).sum(1).max()))*(1+1e-10)
def report(D,O,F,k,delta):
 d=D[0].shape[0]; HH=[[None]*TT for _ in range(TT)]
 for i,X in enumerate(D):HH[i][i]=X
 for i,X in enumerate(O):HH[i][i+1]=X;HH[i+1][i]=X.T
 HH[0][-1]=F;HH[-1][0]=F.T
 Hh=sp.bmat(HH,format='csr')
 p=np.max(np.diff(Hh.indptr)); h=sn(Hh)
 AA=(Hh@Hh).tocsr(); ah=sn(AA); AA=((AA+AA.T)*.5-sp.eye(TT*d,format='csr')*delta**2).tocsr()
 ein=g(p)*h*h+g(2)*(ah+delta**2)
 order=list(range(2,TT))+[0,1]; wd={}
 for i in range(TT):
  for j in range(i,TT):
   w=AA[order[i]*d:(order[i]+1)*d,order[j]*d:(order[j]+1)*d]
   if w.nnz:wd[(i,j)]=w.tocsr()
 del AA
 dense=lambda a:a.toarray(order='F') if sp.issparse(a) else a
 errs=ein
 for i in range(TT):
  A=dense(wd.pop((i,i)))
  ls=cholesky(A, lower=True, check_finite=False,overwrite_a=False)
  l=nb(ls)
  rr=nb(A-ls@ls.T)+g(d)*l*l+g(2)*(nb(A)+l*l)
  errs+=rr
  ne=[j for j in range(i+1,TT) if (i,j) in wd];K={}
  for j in ne:
   B=dense(wd.pop((i,j))); Kj=solve_triangular(ls,B,lower=True,check_finite=False,overwrite_b=False)
   a=nb(Kj);K[j]=(Kj,a)
   errs+=nb(B-ls@Kj)+g(d)*l*a+g(2)*(nb(B)+l*a)
  for ji,j in enumerate(ne):
   Kj,aj=K[j]
   for k2 in ne[ji:]:
    Kp,ap=K[k2]; G=Kj.T@Kp
    C=wd.get((j,k2)); Q=-G if C is None else dense(C)-G
    errs+=g(d)*aj*ap+(0 if C is None else g(2)*(nb(Q)+2*nb(G)))
    if j==k2:
     Q=(Q+Q.T)*.5;errs+=g(2)*nb(Q)
    wd[(j,k2)]=np.asfortranarray(Q)
  print('SQUARE CHOLESKY',k,i,'neighbors',len(ne),'sq-error total',errs,'min diagonal',np.min(ls.diagonal()),'sec',time.time()-t0,flush=True)
 gnum=np.sqrt(max(0,delta**2-errs)); gin=gnum-1e-7
 print('POS BUDGET',k,delta,errs,gnum,'EXACT_INPUT_GAP',gin,'roundoff sparse e',ein,'sec',time.time()-t0,flush=True)
for k in map(int,sys.argv[1].split(',')):
 D,O,F=build(k);report(D,O,F,k,.7)


```


## Completed verification (supersedes interim execution status)

All three independent expanded positive square jobs completed. Maximum PSD reconstruction backward error is \(2.58351\cdot10^{-9}\); the prior exact projected basis/input allowance \(10^{-5}\) applies because the spatial orbital form and uniform sparse time-stencil degree are unchanged. With conservative binary64 allowances as for N=12, the full actual \(12^3\times18\) AP Wilson gap is \(>0.6999\). Ignore the old trial margin printed by the scripts; use the conservative actual input allowance.

The exact-grid direct 12-point DFT retained cores gave \((10515,10511),(10224,10224),(20737,20737)\); largest raw signed backward budget \(9.33812\cdot10^{-5}\). In the nonzero Fourier fibers the exact tail inverse is at most two; the full-mode computed residual was below \(8.1\cdot10^{-15}\) before arithmetic overhead. For the true inverse, add the conservative length-24 dot and exact-mode matrix-input error times the computed inverse norm to that measured residual, then multiply by two. For p=0 the partial inverse is the exact open tail itself on its complement. Forward and inverse normalized 12-point direct tables use three algebraic unitary transforms in each direction and length-12 complex dot products; coefficient errors are a few ordinary binary64 units, and the finite-panel Frobenius-to-operator allowance has at most a \(\sqrt{3456}\) column factor. True boundary couplings are literal norm-one spin-projector unitary shifts. The retained boundary frame residuals are \(<8.5\cdot10^{-15}\) against the computed kernel projectors, with known exact ranks; project to the true frame space after the spatial basis repair and apply polar orthonormalization. A conservative aggregate \(10^{-3}\) input error covers tail inverse, projection, frame and coupling enclosures. The exact retained Schur inverse is a principal block of the full inverse, hence the retained core gap is at least the full gap. This margin dominates the verified signed backward error plus input allowance.

For exact sign balance sectorwise, on each nonzero spatial Fourier orbit turn off time hopping equivariantly, maintaining the spatial-sine gap or the nonzero \(0/\pi\) corner \(W_s\ge2\); then turn off the sine at fixed \(W_s>0\). At the end \(\gamma_4\) exchanges the chiralities of \(W_s\gamma_5\) while commuting with spatial cubic rotations. At q=0 time staggering anticommutes with the open pure shift before and after excluding its exact kernel, and likewise commutes with the cubic symmetry. Keep the twelve exact spin/color zeros (1/0/1 multiplicity per endpoint) in the core. Restoring the balanced complement gives full sector counts \((15770,15766),(15336,15336),(31104,31104)\), physical \((186628,186620)\), index \(-4\) under the stated ordinary binary64 model. An independent review checked the Fourier convention, literal endpoint contacts, exact tail zero count and sector balance. This is not the isotropic \(18^4\) reference, a minimal overlap nullity, or an ambient score gate.