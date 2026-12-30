# Fixed-ratio actual native soft-block quadratic return for a changed positive plaquette metric

This extends the true initial hard-two metric to the actual next native normalized soft gauge block. It is a fixed L,J analytic-germ theorem, not the entire varying-ratio nonlinear advance/one-loop price or all-hard RG. Native exact source: YM/RG/Block.lean, Patch.lean; YM/PREC/FrameResponse.lean, Derivative.lean, TreeMatch.lean, Stacks.lean; YM/PCalc/Chart.lean, Loop.lean. The actual patch radius is (J+3)L, NOT a single parent cell.

## 1. Actual flat physical derivative
The native StepData.density is finite likelihood over actual frame and predictor tags, times actual normalized penalty noise exp(-beta gamma G.price(V prediction^-1)). Near identity both min/best branches are strict open branches independent of tags (positive cuts; costs zero at flat; actual Branches premise provides uniqueness). PREC.Pred.scheme and PREC.Derivative.prices identify smooth actual frame/prediction germ and its first derivative P=probe=mean+d_c fixRoot, with root_gradient P d_f phi=d_c centered(phi). Thus the true noise Taylor quadratic on an additive fine perturbation a and held coarse b is gamma/2||b-Pa||² in physical counting coords. Fine classical input changed native PathData has actual curvature quadratic 1/2<d_f a,M d_f a>, M real symmetric positive full plaquette array, exponentially local, M(0)=I (our actual hard-two startup donor).

Let R be linear replica copy: a_e equals corresponding coarse link b if crossing parent boundary, zero otherwise. Let C be coarse straight positive L-edge root-path read, so CR=I. On lifted cover d_f R=E d_c, E exact double-crossing replica curvature map, assigning coarse F to fine faces crossing both directions and zero otherwise. Let A sum L² fine plaquettes of each retained root coarse square; exact AE=I on arbitrary coarse two-form F, A d_f=d_c C. All maps fixed finite support.

## 2. Exact probe-vs-root strip identity and tree floor
The linear functional C-P for any oriented coarse edge is a finite real combination of fine paths from roots and shifted patch points (including actual internal fixRoot paths). It kills all lifted gauge gradients by exact telescoping (FrameResponse.root_gradient, same formula on cover). Thus its finite 1-chain has zero boundary. Decompose this finite chain into cycles in its lifted support by choosing an arbitrary spanning tree plus edge cycles, each based loop contractible in the cover. Adjacent-letter sorting/deletion expresses each cycle as finite sum of actual elementary plaquette boundaries with coefficients, length/number bounded solely L,J. Therefore there is a fixed finite translation-covariant real strip matrix T with
  C-P=T d_f .
Can use explicit rectangular strips for mean differences plus root-to-point path loops for fixRoot. No assertion TRE=0 or PR=I: patch weights extend several cells.

Let z be free additive edge coordinates in any actual native rooted forest, tree links zero, D=d_f restricted to free z, P also restricted when acting on z. For each free fine edge, compare the root-to-endpoint tree paths plus that edge to the straight coarse root path if it crosses parent boundary, or closed loop in same cell otherwise. The loop's circulation is finite local fine curl sum. Hence
  z = R C z + U_F D z
with U_F finite local stencil depending on forest, uniform finite bounds for fixed L (tree paths bounded cell volume). Substituting C=P+T D gives
  ||z|| <= C_{L,J}(||Dz||+||Pz||)
on counting norms, independent of period and of forest (fixed finite local overlap). Thus fine slice Hessian Q=D* M D+gamma P*P >= c_{L,J,M,gamma} I, actual positive gap; exponential locality and inverse on each periodic forest. Root-fixed additive gauge gradients have both D,P zero; each actual tree gauge is a unique rep of their quotient, so minimum independent of forest.

## 3. Positive full-array Schur metric of the true soft quadratic
Write a=R b+z and F=d_c b. Extend F as arbitrary independent coarse two-form. Then
  X=E F+D z,
  N=b-P(Rb+z)=T E F-Pz .
Actual quadratic minimized over free z is 1/2(<X,M X>+gamma||N||²), common to all strict flat tags.
Put augmented column B=(M^(1/2)E,sqrt(gamma) T E), G=(M^(1/2)D,-sqrt(gamma)P).
The stationary z*=-Q^-1 G* B F, Q=G*G as above. Coarse metric
  M'=B*(I-G Q^-1 G*)B.
For every F and every z, exact identity
  F=(A-d_c T)X+d_c N
follows A X=F+d_c Cz and Cz=Pz+T Dz. Hence ||F|| <= C(||X||+||N||), giving M'>=eta' I on FULL two-form array, even off Bianchi. Upper by z=0 finite. All constants at fixed L,J,gamma,input floor and width, not uniform in unbounded histories. Weighted kernel inverse via exponential conjugation gives actual M' and positive row sqrt exponentially local on lifted cover; quotient/forest invariance allows choosing periodic repeated forest for coefficient kernels, periodize on arbitrary finite torus. This is actual soft kernel derivative Schur result, not fictitious hard constraint or identity probe on replica.

## 4. Exact affine zero normalization
For constant coarse curvature F per coarse cell, choose affine coarse potential b on lift with antisymmetric curl F. Define affine fine link
  a_mu(r)=L^-1 b_mu(r/L−((L−1)/(2L)) e_mu)
using actual coarse root origin. Summing L fine positive links along rooted mu path gives b_mu(X) by centered offsets. Fine plaquettes have constant F/L². Mean over shifted paths equals b, since actual Patch.weight is symmetric centered J-fold convolution of centered odd L block, so average shift zero. fixRoot of an affine fine link is constant in coarse root: constant additive term cancels in adjusted tau at center by centered weight (its gradient action explicit), affine gradient part independent of root. Thus coarse gradient d_c fixRoot=0, probe a=b and noise zero. Root-fixed additive gauge straightening puts a into native tree gauge without altering curvature or probe. The resulting z=a^g−Rb is microperiodic for periodic chosen forest; for general forest quotient minimum same. It obeys actual constraints, yielding X=F/L² uniformly, N=0, and energy per coarse cell ||F||²/2 since M(0)=I and L⁴ fine plaquettes per plane.
Conversely for constant F, all periodic z have mean d_f z=0; E F has fine mean F/L². Fine metric translation invariance separates the zero Fourier block M(0)=I from other positive Fourier modes, so every candidate fine energy at least ||F||²/2 per coarse cell; noise nonnegative. Thus M'(0)=I on all six components, not merely closed modes. The actual affine potential construction proves all independent constant antisymmetric F via superposition; the periodic representative z after subtracting replica remains periodic (constant/affine root terms cancel by tree-path gauge). No omitted topological harmonic curl (fine z periodic).

## 5. What next native conditions this actually supplies
At fixed finite period and ratio, actual native Chart.tested is smooth (near strict min/best branches) and has this true positive Hessian in free directions. The ordinary finite-dimensional implicit function theorem produces a unique local stationary germ common to all tags; linear derivative as above. Applying canonical transported curvature path expansion to its finite jets gives a prospective changed nonlinear ClassicalMatch candidate through order4 (requires actual predictor higher jet uniform local bounds; finite ratio plausible). Actual physical no-hard cutoff not asserted for subsequent noisy step; normalized soft noise allows all coarse fields even from supported fine cap, so the first hard-two collar argument cannot simply repeat.

Native Horizon.Suffices.top hardcodes identity diagonal metric at top, Floor.same needs metric=diagonal on curl; Kin.Planned.peak hardcodes Wilson jets≤4, initial loop zero. All those must be genuinely generalized for this changed top, not merely Starter. Our Schur proof supplies fixed-ratio full positivity and normalized zero symbol; does NOT supply required uniform Towers.Diagonal/Roll/Deep structure/costs across varying L,J,N, Guessed installed Fourier lifts, FiniteBound winding and one-loop universal drift (|alpha+slope log L| price), actual all-hard nonlinear BatchPay/forced costs or exact mixed/marked/occupied propagation. The finite mathematical germ can be used as seed for that further work. No full native gate or score.
