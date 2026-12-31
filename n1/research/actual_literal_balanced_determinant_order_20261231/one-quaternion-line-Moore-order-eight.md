# Literal finite-defect rank-one balanced overlap zero: full quaternion Gram determinant order at most eight

This is an explicit finite-order improvement of the accepted nonzero component jet ≤4, only when the two infinite-volume zero spaces are EXACTLY one quaternion line each. It does not assert all actual subthreshold dislocation limits satisfy this. It makes a genuine finite determinant order usable in the hard-anchor compactness receiver on the stated limiting subclass.

## 1. First nonzero effective matrix jet has full rank in rank-one balanced case

Use accepted actual literal finite-defect Fredholm regularization A_t=D_t+iota L, R_t=A_t^-1, M_t=I-LR_t iota, with L chosen Gamma and real quaternion/Kramers compatible (average finite coordinate probes with these symmetries; identity on Z retained). Let Z_+ and Z_- each be quaternion dimension one, so total complex dimension four. Accepted universal component theorem gives some nonzero matrix Taylor derivative through total degree four in finite-link coordinates. Take the first nonzero homogeneous degree k≤4 (possibly after enlarging finite parameter bank), and choose a real straight direction with nonzero homogeneous matrix value. Along it M_t=t^k M_k+O(t^(k+1)), M_k≠0.

Exact f_t=R_t iota f, D_t f_t=iota M_t f, L f_t=f-M_t f. All Taylor coefficients of f_t through degree k−1 are ell2: each solves the exact compact-source perturbation recursion D0 f_j=−Delta f_j−Σ finite-support D^(i) f_(j−i), exponentially anchored source, and free Green/HLS from actual Hdot1. The coefficient f_k need only be Hdot1 with D0 f_k in ell2.

GW D_t*=−D_t+2D_t*D_t extends to Hdot1 by density, so D_t* f_t=−t^k iota M_k f+O(t^(k+1)), since D_0* iota M_k f=0 (D_0 here the BASE actual dislocation operator, not free). Gamma hermiticity gives D_t Gamma f_t=−t^k iota Gamma M_k f+O(t^(k+1)). Also L Gamma f_t=Gamma f−t^k Gamma M_k f+O(t^(k+1)). Hence
A_t Gamma f_t=iota Gamma f−2t^k iota Gamma M_k f+O(t^(k+1)).
Apply R_t and then D_t: D_t R_t iota z=iota M_t z. The coefficient at degree k is iota M_k Gamma f. Comparing the previous direct expression yields M_k Gamma=−Gamma M_k.

For antiHermiticity, truncate f_t and u_t at degree k−1, denoting f_<,u_<, actual ell2 vectors. Then
D_t f_<=t^k(iota M_k f−D_base f_k)+O_ell2(t^(k+1)),
and likewise u_<. Pair exact GW on these truncated vectors: <u_<,D_t f_< >+<D_t u_<,f_< >=2<D_t u_<,D_t f_< >. The right side O(t^(2k)), whereas degree k on left is exactly <u,M_k f>+<M_k u,f>, since base zero vectors annihilate D_base f_k and D_base u_k (Hdot1→ell2 range orthogonal to Z). Thus M_k* =−M_k. Compatibility with physical antiunitary J, J²=−1, holds for every M_t and its coefficients by the chosen L and actual D symmetry.

Relative to Z_+⊕Z_-, M_k has offdiagonal quaternion block q and negative conjugate, with q≠0 because M_k≠0. A nonzero quaternion scalar is invertible, so M_k invertible on all Z. Hence s_min(M_t)≥c|t|^k for small real t, and the complex determinant of M has order exactly 4k≤16. This avoids the generic matrix-component-versus-determinant obstruction ONLY because the two quaternion dimensions are one.

## 2. Actual compact kinetic Schur and Moore determinant

Let T be the fixed hard-coordinate probe defining the actual compact/homogeneous-domain kinetic Schur S_σ(t) on one chirality, as in accepted B7 hard-anchor note. Domain may be whole Hdot1_A or a support-restricted closed subdomain; assume both sign kernels of S(0) nonzero. Since the full actual base zero space in each sign is one quaternion line, the sign Schur kernel is exactly one quaternion line, by T injective on actual zeros and exact attained variational infimum.

All actual R_t uniformly bounded near the base. For ANY psi in full Hdot1,
psi=R_t(D_t psi+iota L psi), and M_t L psi=L R_t D_t psi.
Therefore ||psi||_Ḣ1≤C(1+s_min(M_t)^-1)||D_t psi||2, including on restricted support. Since ||T psi||≤C||psi||_Ḣ1, the actual variational form S_σ(t) satisfies S_σ(t)≥c |t|^(2k) I for small nonzero real t. The remaining quaternion eigenvalues (all except the one kernel line) stay uniformly positive by continuity.

Use Moore determinant det_H S_σ, the product of one eigenvalue per Kramers pair. It is a genuine polynomial in finite matrix coordinates: in a fixed real symplectic J basis it equals Pf(J S_σ)/Pf(J), with transpose skew identity following from S_σ Hermitian and quaternion compatibility. Spectral decomposition or continuity fixes the positive sign for S_σ≥0. All finite kinetic Schur matrices here have quaternion-compatible fixed probe coordinates (literal complete spin/color); the holomorphic extension preserves the transpose identity by analytic continuation, so this Pf polynomial remains valid for its complex analytic coordinates (no square-root branch ambiguity).
Consequently det_H S_σ(t)≥c |t|^(2k) and vanishes at t=0. Its first nonzero Taylor order is ≤2k≤8; no upper norm estimate on actual small eigenvalue needed for this order bound. The usual complex determinant is its square and gives weaker order≤16.

## 3. Conditional actual uniform finite-jet/smallball improvement

Restrict B7 one-bounded-hard-cluster compact near-mass histories to a class where EVERY subsequential translated raw limit of the actual enlarged hard roster is a literal finite-defect admitted field (up to gauge), with exactly one quaternion zero line each sign in full Hdot1. Actual direct-sum compact Schur convergence of B7 applies, sign kernels nonzero from the actual near-mass witnesses. This condition is much stronger than finite action and bounded hard-roster diameter; do not infer it from those alone.

The compactness contradiction in B7 now gives a uniform finite pattern radius and positive coefficient margin for some directional derivative of the Moore determinant of order j≤8. If not, take failing sequence for increasing radius and decreasing margin, pass to its actual local limit and use Sections 1–2, then transfer a fixed finite pattern and derivative by exact holomorphic Schur convergence. Uniform derivative upper at fixed smaller radius gives constant-sign derivative in the thermal tiny cube. For compact near-mass event, positivity and Kramers degeneracy yield det_H S≤C m² R² (one quaternion eigenvalue small, others bounded); hence same-cube pure Lebesgue gain at least a^(1/4+o(1)). For fixed-reference compact coherent hybrid near-tie event with 1<ζ<3 and g=a^ζ, spectral z Schur remains quaternion Hermitian for real z; Moore determinant polynomial and same derivative continuity in z=O(m²) give det_H S(t,z_ref)=O(P_N m g), gain a^((1+ζ)/8+o(1)).

Under already accepted actual joint positive-profile/strong-action tilt, rank4 local mass gain (m/t)^2 and physical roster a^-4 yield action thresholds A>Acrit−1/(4κ) in the ordinary compact near-mass subclass or A>Acrit−(1+ζ)/(8κ) for the coherent hybrid near-tie subclass. No claim of arbitrary finite action, other ranks, coefficient uniformity without the stated compactness condition, or actual coverage of this literal limiting class. No score claim.


Final review scope: B7 narrow acceptance §§1–3. One quaternion line per chirality, hard positive Moore determinant order≤8.
