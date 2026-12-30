# Actual native mean-zero predictor exponential coordinates and explicit finite Hessian source

Research contribution (b1_source). Actual primary §7.1, §8.7.2 and (10.15), native U01 i-Pauli basis, exact selected predictor tangent116e3a58 and ordered native path882f/d912. This removes opaque finite mixed-force/Hessian-array input from the actual selected analytic chart: actual finite frame solution remains the original minimizing branch, not a replacement. Companion explicit finite Lean source OriginalActualNativePredictorExplicitTangent851 (uncompiled, no strict PASS); its uFirst/uSecond inputs are the exact analytic derivatives below. No independently asserted invertibility, physical low gap or score.

Fix the actual original patch D_y with p0 physical sites in the prescribed ordered coordinate list. On the original real mean-zero frame space use the explicit orthonormal Helmert coordinate basis for scalar site vectors: for k=1,...,p0-1, b_k has value 1/sqrt(k(k+1)) on the first k sites, -k/sqrt(k(k+1)) on site k+1, and zero elsewhere. Clearly sums zero, norm1. If k<l then the support of b_k lies in the first l sites where b_l is constant, hence dot zero. There are p0-1 vectors, so this is the whole mean-zero space. Tensor with the actual three i-Pauli directions X_a, orthonormal for -ReTr(X_aX_b)/2. For two shared frames of a genuine bond keep root-tagged separate slot lists and use their block direct-sum mean-zero coordinates; if actual incidence shares one frame root use its same basis/solution, not independent copies. This is an actual fixed change of coordinate inside the original chosen minimizing problem, not a new root-normalization criterion. Operator-norm lower of the true mean-zero Hessian unchanged. The original physical root-frame array still uses its original site coordinates for row/column bounds: pulling the mean-zero basis back gives the original orthogonal P0 projection. A dense coordinate basis by itself is NOT a new weighted row norm estimate.

At actual chosen minimizing ζ_x∈su2 write Z=Σ_a z_a X_a, and for actual mean-zero basis directions H=Σ h_a X_a, K=Σ k_a X_a using their coordinates at site x. Set s=|z|². Native i-Pauli multiplication gives Z²=−sI by the antisymmetric product and diagonal X_a²=−I. The exact ordinary exponential is

  u_x=exp Z=f0(s) I + f1(s) Z,
  f0(s)=cos sqrt(s),  f1(s)=sin sqrt(s)/sqrt(s),

with the continuous analytic value f1(0)=1. These are entire functions of s by power series, so no differentiation singularity at ζ=0. Direct real differentiation with s'=2 z·h and s_HK''=2 h·k gives the actual exponential basis derivatives

  uFirst(H)=2 f0'(s)(z·h) I + f1(s) H + 2 f1'(s)(z·h) Z,

  uSecond(H,K)=(4 f0''(s)(z·h)(z·k)+2 f0'(s)(h·k)) I
    +2 f1'(s)[(z·k)H+(z·h)K+(h·k)Z]
    +4 f1''(s)(z·h)(z·k)Z.

For r=sqrt(s)>0 the exact scalar values are f0'=−sin(r)/(2r), f0''=(sin r−r cos r)/(4r³), f1'=(r cos r−sin r)/(2 r³), f1''=((3−r²)sin r−3r cos r)/(4r⁵). At s=0 use −1/2,1/12,−1/6,1/60 respectively. The removable singularities follow the actual power series. These coefficients are fully determined by the original frame ζ and fixed mean-zero basis. In particular no arbitrary linear mixed-force map needs to be supplied. Bounded fixed-order derivatives on the original actual weak protecting chart follow the entire functions on its compact interval. Actual p0 root-normalized pair/derivative bounds remain original116e in native site row norms, not product of these dense-basis coordinate norms.

For each literal ordered pair p=(x,z,π) in actual objective (116e), W_p=H_x^pre P_{xz,π} (H_z^pre)^†, with each genuine path forward/reverse derivative from actual U01. Keep its actual weight w_p=p0^-2 times actual original π-average weight; all repeated pair/transport occurrences retained. On fixed actual chosen field the objective E=Σ_p w_p[1−ReTr(u_x W_p u_z†)/2]. For one actual physical incoming Lie coordinate i, let Wdot_p(i) be the exact full first jet from this one true path roster. If a,b index the chosen real mean-zero frame basis, the exact mixed force and restricted Hessian are

  Fdot_a(i)=−(1/2)Σ_p w_p ReTr[uFirst_x(a) Wdot_p(i) u_z†
                                +u_x Wdot_p(i) uFirst_z(a)†],

  J_ab=−(1/2)Σ_p w_p ReTr[
      uSecond_x(a,b) W_p u_z†
      +uFirst_x(a) W_p uFirst_z(b)†
      +uFirst_x(b) W_p uFirst_z(a)†
      +u_x W_p uSecond_z(a,b)†].

All signs fixed by actual chosen real trace objective. No extra factor w_p or p0. These are ordinary finite scalar sums on the original actual chart and true basis; Hessian expression equivalent to original restricted second derivative, symmetry exact. J is the true originally proven invertible actual Hessian, not a new independent evaluator premise. Thus actual velocity coordinates -(J^-1 Fdot(i))_a and uDot_x(i)=Σ_a velocity_a uFirst_x(a) construct the shared frame first coefficient. Exact original h_x=u_r†u_x H_x^pre and sample X=h_{y,x} P_x h_{y+e,x+Le}† give full ordered jet products (conjugate transpose is real-linear), actual normalized bond mean M=Σ w_x X_x, original positive radius R=||M||, Q=M/R. Read right-trivialized Qdot Q†=skew(Mdot Q†)/R through the same actual i-Pauli coordinate.

Since Wdot and Hdot vanish if the physical input coordinate's link is outside all literal original pair/prelim paths, the explicit Fdot is exactly zero, so shared ζdot and uDot, rooted hDot are zero. If additionally outside straight sample paths, every Xdot, Mdot and Qdot is zero. Thus actual noise potential zero donor of d912 is tied to actual explicit finite trace sums and actual original path rosters, and full active affine Gram omission in 56ac is exact. It does not permit omitting a nonzero-offset constant factor or an actual deciding-query footprint; that arbitrary-data reduction would be false. The actual primary compact chart and positive Hessian lower, literal original frame/tag selector and physical sums are still required, and no analytic implicit differentiability or strict full-formal verifier follows solely from this finite equality. In particular no global no-fallback predictor, no improved pre-L derivatives or U03/U04 scoring.
