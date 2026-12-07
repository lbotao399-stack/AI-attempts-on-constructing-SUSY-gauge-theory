# Native N=12 endpoint: deterministic binary64 backward-error certificate

> **Regulator-scope correction (Dec 7, 02:12 UTC):** the compact N=12 profile and all its unchanged copies pass only the looser Wilson-action cutoff checked in the diagnostic. They **do not** belong to the main physical gauge weight's support, which requires the fundamental operator norm `||1−U_p|| < 1/120`. All field-specific numerics and Green comparisons below are diagnostic for that loose profile, with no physical admissibility, score, or gate inference. General algebraic lemmas remain valid with their stated hypotheses. See [the scope correction](2026-12-07-0212-regulator-scope-correction.md).

Use the same admitted AP seed and exact cubic orbit reductions. At Wilson mass M=1, the previous 00:42 full deterministic Float64 numerical inertia on three blocks was (10514,10510), (10224,10224), (20736,20736), with representation dimensions 2,2,4; these give numerical overlap index −4. All three counts agreed separately at Hamiltonian shifts \(-.7,0,+.7\), a numerical gap consistency test, not a validated gap.

## Backward-error argument

The actual computation uses real Float64 Schur center matrices, considered exact as binary64 data. For each slab it computes all eigenpairs \((Q,\Lambda)\), then independently bounds \(g=\|Q^TQ-I\|_2\) and \(r=\|A Q-Q\Lambda\|_2\) from computed residual matrices plus standard matrix-product rounding margins. With \(S=(Q^TQ)^{-1/2}\), the exact orthogonal \(QS\) diagonalization model differs by at most
\[
 r/\sqrt{1-g}+2\sqrt{1+g}\,\|\Lambda\|\,g/(1-g)
\]
in norm. Thus each Schur center inertia and smallest absolute eigenvalue can be enclosed without assuming the eigensolver output is exact.

For each block with coupling B, use any binary64 solve X and exact residual \(R=AX-B\). The exact congruence produces an off-diagonal error of norm \(\|R\|\); tail reconstruction errors have total norm at most \(2\|X\|\|R\|\) plus ordinary rounding of Schur products. Later tail errors embed without inflation by earlier factors: if \(S=\left[\begin{smallmatrix}I&0\\X^T&I\end{smallmatrix}\right]\), then \(S\) is the identity on tail-supported columns. Hence total backward error is the sum of local errors, not a product of nominal forward condition numbers. A final sign is validated only if this backward error, including exact-input enclosure, is strictly below a lower bound for the gap of the reconstructed \(L D L^T\).

The first running implementation established slab-center eigengaps and checked backward residuals, but estimated \(\|L^{-1}\|\) from products of local norms; already for U it gave \(\|L^{-1}\|\lesssim1.91\times10^{15}\), useless globally. The improved active run forms products on the actual rank-half temporal frames. If \(V_0=(1,-1)\), \(U_f=(1,1)\) in corresponding Weyl basis pairs, the geometric unit lower L can be approximated by \((i+1,i)\) blocks \(V_0 Z_i\) and border blocks \(U_f Y_i\). Exact binary64 coefficients Y,Z are chosen by row-average projection, and difference from the actual L is bounded. Form an approximate inverse M of that comparison factor via short products, bound the complete blockwise \(L_0 M-I\) residual with a scalar block-norm matrix, and apply \(\|L_0^{-1}\|\le\|M\|/(1-\|L_0M-I\|)\). Then use the small measured \(\|L-L_0\|\) perturbation before dividing the smallest D-block gap by \(\|L^{-1}\|^2\). This iteration does not assume positivity of the input.

For exact input enclosure, the fundamental field is rational and the Cayley denominators obey a newly checked exact BigInt minimum \(1+\Re P=800/481\) (over the 5,184 spatial base links). Build an exact real basis from rounded Q by \(Q'=(P Q+C P Q)/2\), with exact projector P and exact real involution C. The orbit dimension ≤144 per Weyl plus local sparse arithmetic motivated an initial \(10^{-7}\) trial estimate, superseded by the conservative certified input allowance \(10^{-5}\) below. Use norm of the block time stencil rather than full volume entry count. This physical input enclosure must be added to the factor backward budget. No stage of the argument equates a small sampled solve residual to a spectral bound.


## Completion method: verify positivity of H²−0.49 before certifying the independent indefinite inertia

The separate physically projected square is band two in cyclic time, computed from the original real compression h. A pivot step constructs any binary64 lower factor G and K-blocks with \(A\approx GG^T\), \(B_j\approx GK_j\), and subtracts \(K_i^T K_j\) from each remaining center. The exact outer matrix formed by \((G^T,K_1,\ldots,K_s)^T\) is PSD irrespective of factor/solve errors. The observed \(A-GG^T\) and \(B_j-GK_j\), with classical product rounding bounds, plus measured Schur update roundoff, give an additive bound to the PSD sum **in the original coordinates**. No inverse bound or assumed original gap enters this check. All shifted and indefinite solves are separate.

Arithmetic model: conventional binary64 round-to-nearest addition/multiplication (or FMA), correctly rounded real square root, no overflow, no reduced-precision or fast-math reassociation outside bounded dot products. Bound products by \(\gamma_{2k+10}\||A|\|\,\||B|\|\) for inner length k, with spectral operator bound \(\sqrt{\|\cdot\|_1\|\cdot\|_\infty}\) from absolute rows/columns and rounding inflation. Pairwise BLAS associations only reduce or retain this operation-count bound. Ignore no unhandled large/small terms; additive \(10^{-270}\) in an upper-norm primitive dominates underflow at the encountered dimensions. Individual eigensolve, QR and Cholesky libraries need not themselves be exact or error certified: verify their identities against the binary input matrices. Sparse operations use maximum row nnz for the sparse dot length. Remainder symmetric off-diagonal blocks are counted once as \(\bigl(\begin{smallmatrix}0&E\\E^T&0\end{smallmatrix}\bigr)\), whose norm is \(\|E\|\).

### Explicit exact projected-input envelope

Spatial base link Cayley denominator \(1+a\) has exact BigInt minimum \(800/481>1.66\); denominators \(1+\|\mathbf w\|^2\) are at least one. Raw quaternion numerator integers fit exact binary64, the only rational-to-float error is ordinary rounding. Through four signed products per quaternion-multiplication entry, two cross terms, scalar Cayley scaling and norm, and four signed products per adjoint entry, take \(10^4u\) per adjoint-entry error (u=2^-53); the denominators and \(|q_j|\le1\) give this with ample slack by sum/product error propagation. Native spin entries \(0,\pm1,\pm i\) and half hopping factors are exact; at most 48 off-diagonal entries plus the diagonal 3 contribute per native row/column. Thus raw exact-vs-Float64 Wilson operator error is \(<10^{-9}\). The physical operator norm bound is ≤7 from the four spin-projected unitary direction shifts and the diagonal 3.

For each orbital P and \(P_{1,\rm last}\) use 24 summands of magnitude ≤1, denominator 24 and spin coefficients from \(0,\pm1,\pm\frac12,\pm 1/\sqrt2\). Comparison of the 24 decimal complex cubings against three explicit multiplications gave identical rounded values. Bound per-entry group projector realization error by \(10^{-11}\) (the usual signed-product and 24-term addition error bounds are much smaller). Orbit dimension ≤144 in a Weyl copy gives operator bound ≤\(1.44\times10^{-9}\). The measured projector/involution entry residuals ≤\(4\times10^{-16}\) and Gram entry residuals ≤\(1.2\times10^{-15}\) on these orbit blocks, plus ordinary multiply/clipping allowances, allow \(\|Q'-Q\|\le10^{-7}\) for exact fixed-image column repair \(Q'=(P Q+C P Q)/2\); the factor is per-orbit and hence global by orthogonal spatial/time support. Polar correction of \(Q'\) then gives \(\|\widehat Q-Q\|<2.3\times10^{-7}\) in the exact group subspace. All ranks are previously certified by character-plus-modular pivots. Therefore exact physical compression by \(\widehat Q\) differs by ≤\(2\cdot7\cdot2.3\times10^{-7}+7(2.3\times10^{-7})^2\) before sparse multiplication rounding. The absolute orbit-basis norm is ≤12, the native absolute operator bound is ≤40, and inner sparse lengths never exceed 20736, so a two-product projected block has numerical rounding \(<6\times10^{-8}\), or \(<2\times10^{-7}\) after the three time-band contributions. Taking real part is a contraction against the exactly real target. Raw diagonal compression skew norm max actually ≤\(2.84\times10^{-15}\) (sector maxima \(2.8311,2.8311,1.7434\) times \(10^{-15}\)); allow \(10^{-12}\) when replacing every such block by exact symmetric center. Thus uniform physical basis/input allowance \(\eta=10^{-5}\) safely contains all of these contributions. This deliberately replaces the earlier proposed \(10^{-7}\) trial budget.

### Data readout and decision rule

Even after inflating the reported square backward budgets by eight, adding a generous \(10^{-10}\) absolute numerical-combination allowance, and accounting for square-center skew using \((\|h\|+\|h^T\|)10^{-12}\), they remain far below \(10^{-6}\). Weyl on the exact orthonormal compression then permits the conservative physical Wilson gap \(>0.6999\) when all square sectors pass. Unshifted indefinite raw backward budgets from the completed separate run are \(1.39125\times10^{-7},2.10685\times10^{-9},9.33830\times10^{-5}\), minimum D-block eigengap bounds \(0.027548,0.497543,0.0026983\); all have ample slack under an eightfold rounding allowance. Count each physical signed sector by the unshifted congruence and use \(8\max E+10^{-5}+\text{small skew products}<10^{-3}\). Specifically the potentially non-symmetric initial center repair costs at most \((1+\|X\|)^2 10^{-12}\) at each step, with \(\|X\|\) covered by the printed block multiplier bound sum, <558 at the largest. The signed factor must therefore lie within \(10^{-3}\) of the corresponding exact physical h. Once positive square bound passes, a straight Hermitian interpolation preserves inertia with obvious \(0.6999-10^{-3}\) margin. This is a deterministic backward-error certificate conditional on the floating arithmetic model, not an exact-symbolic inertia or an interval-package claim.

Squared algorithm reproducer: use actual 00:42 projection setup (canonical mass shift, keeping projected slabs sparse), followed by:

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
 d=D[0].shape[0]; HH=[[None]*N for _ in range(N)]
 for i,X in enumerate(D):HH[i][i]=X
 for i,X in enumerate(O):HH[i][i+1]=X;HH[i+1][i]=X.T
 HH[0][-1]=F;HH[-1][0]=F.T
 Hh=sp.bmat(HH,format='csr')
 p=np.max(np.diff(Hh.indptr)); h=sn(Hh)
 AA=(Hh@Hh).tocsr(); ah=sn(AA); AA=((AA+AA.T)*.5-sp.eye(N*d,format='csr')*delta**2).tocsr()
 ein=g(p)*h*h+g(2)*(ah+delta**2)
 order=list(range(2,N))+[0,1]; wd={}
 for i in range(N):
  for j in range(i,N):
   w=AA[order[i]*d:(order[i]+1)*d,order[j]*d:(order[j]+1)*d]
   if w.nnz:wd[(i,j)]=w.tocsr()
 del AA
 dense=lambda a:a.toarray(order='F') if sp.issparse(a) else a
 errs=ein
 for i in range(N):
  A=dense(wd.pop((i,i)))
  ls=cholesky(A, lower=True, check_finite=False,overwrite_a=False)
  l=nb(ls)
  rr=nb(A-ls@ls.T)+g(d)*l*l+g(2)*(nb(A)+l*l)
  errs+=rr
  ne=[j for j in range(i+1,N) if (i,j) in wd];K={}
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

## Completed backward-error certificate for the admitted N=12 seed

All three actual cubic sectors completed the positive-square check. The summed PSD reconstruction budgets for \(h_f^2-.49I\) are \(7.75973\times10^{-10},\,6.91858\times10^{-10},\,1.91865\times10^{-9}\), respectively; the largest took 132.3 seconds cumulatively. Full physical input allowance \(10^{-5}\), exact-real basis correction, measured skew, and the conservative final arithmetic inflation above give \(\min|\lambda(H_W(1))|>0.6999\). The separate indefinite three-sector raw reconstruction budgets remained \(1.39125\times10^{-7},\,2.10685\times10^{-9},\,9.33830\times10^{-5}\); conservative inflated perturbation is \(<10^{-3}\). Thus these reconstructed operator inertias equal the actual physical inertias under the stated ordinary binary64 rounding model:
\[
(10514,10510),\quad (10224,10224),\quad (20736,20736).
\]
Physical multiplicities \(2,2,4\) give \((124420,124412)\), sign trace \(+8\), and native overlap index \(-4\). This improves the previous stochastic and full floating LDL diagnostics to a deterministic backward-error certificate, not to an exact symbolic or external interval-package calculation. It neither implies the number of zero modes of D equals four nor transfers automatically to canonical physical N≥36.

The earlier \(\|L^{-1}\|\) approach was abandoned once the independent square positivity proof succeeded. The successful unshifted indefinite verifier is the **original** slab eigpair/error-budget loop below; no experimental actual-product \(\|L^{-1}\|\) computation is required. Take the 00:42 projection setup, keeping untouched projected time blocks sparse as for the square check. Run this with sector inputs 0,1,2 and shift 0.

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
def certify_cyc(D,off,F0,shift=0.):
 F=F0.toarray(order='F'); d=len(F); C=D[0].toarray(order='F'); Ai=D[1].toarray(order='F'); Fi=off[0].toarray(order='F')
 C.flat[::d+1]+=shift;Ai.flat[::d+1]+=shift
 error=g(2)*(nb(C)+nb(Ai)+2*abs(shift)); gap=np.inf; ans=np.zeros(2,int); K=np.eye(N-1)
 for j in range(1,N-1):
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
  if j==N-2:
   Fi+=F;ef+=g(2)*(nb(Fi)+2*nb(F))
  # bound residual of exact block congruence by the right solve error and literal block update roundoff.
  error+=1.0000001*(r*(1+bx)+ec+en+ef)
  # positive comparison matrix for inverse of entire unit block-lower factor
  if j<N-2:K[j,j-1]-=nb(X2)
  else:K[N-2,j-1]-=nb(X2)
  K[N-2,j-1]-=nb(X1)
  print('verify slab',j,cnt,'g',gj,'ldl eig perturb',err0,'r',r,'E cumulative',error,'mult',nb(X1),nb(X2),'sec',time.time()-t0,flush=True)
 End=np.empty((2*d,2*d),order='F');End[:d,:d]=C;End[d:,d:]=Ai;End[:d,d:]=Fi;End[d:,:d]=Fi.T
 cnt,gj,err0,*_=certify(End);ans+=cnt;gap=min(gap,gj)

 print('UNSHIFTED INDEFINITE',shift,ans,'raw backward budget',error,'smallest D absolute eigenvalue lower',gap,'sec',time.time()-t0,flush=True)

for k in map(int,sys.argv[1].split(',')):
 D,off,F=build(k)
 for shift in map(float,sys.argv[2:]):certify_cyc(D,off,F,shift)

```

### Geometry for a future certified N36 transfer

Relabel N12 time 0 as time 12 and rephase its fermion coordinate by the AP sign. Changed spatial links are in t=1,…,11 only because time 0/12 spatial links are identity. The changed temporal seam becomes ordinary link 11→12 with no AP sign, while the cut is moved to the unchanged link 12→1. Thus the compact rational **perturbation** \(W B W^\dagger\) really can be compared identically with its embedded N36 perturbation; only the free resolvent changes. A bordered Birman–Schwinger inertia gives the requisite transfer bound using \(B-BW^\dagger H^{-1}WB\), with inverse norm at most \(\|B\|+\|B\|^2/g\) for physical Wilson gap g. But the perturbation touches both ends of the twelve time coordinates, and N12 nearest AP image distances can be 1. The N12 backward proof alone therefore does not force a small \(G_{36}-G_{12}\). Use a padded N15/18 reference with quantified weights, or directly verify support-weighted free Green differences; neither transfer was executed here.


Independent spot check: the quoted image/reality residuals act on the retained stored basis columns (the 00:42 reproducer tests its literal P@Q−Q and C−Q column arrays), not just on projector idempotence. The basis-polar term is below \(3.221\times10^{-6}\) after compression, while the final \(10^{-5}\) includes field and sparse-compression margins. Even enlarging the largest square budget to \(2\times10^{-8}\) gives \(\sqrt{0.49-2\times10^{-8}}-10^{-5}>0.6999\). The unshifted backward error stays below \(0.001\) after scalar and shift inflation. No separate LAPACK eigensolver correctness assumption is needed beyond the verified products under the stated arithmetic model.