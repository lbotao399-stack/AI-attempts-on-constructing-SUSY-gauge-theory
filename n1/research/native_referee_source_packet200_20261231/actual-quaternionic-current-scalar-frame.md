# Exact quaternionic local Weyl current scalar frame and physical color-rank criterion

December 31, 2026. Complements actual collective physical derivative and U13 conditional chiral column averaging. This is genuine finite physical spin-color algebra for adjoint SU2 with Kramers reality, giving full four-real-coordinate scalar transversality for a local source spinor under nondegenerate color rank, not merely trace/nonzero matrix entry. No claim actual collective conditional Gaussian likelihood or full compatible matrix frame. No score.

## 1. Physical quaternionic Weyl coordinates

Actual adjoint real color representation and physical constant antiunitary J preserving chirality, J²=−I, identify each Euclidean Weyl spinor (complex dim2) with one quaternionic coordinate, choose actual J-compatible bases separately on plus/minus. Offdiagonal gamma Weyl blocks commute/intertwine physical J and form a real orthonormal quaternion basis E_μ (unit quaternions under real scalar product, normalization from tr_C σ_μ†σ_ν=2δ). Adjust fixed conventions if opposite J phase; real unit basis property unchanged. Color generator L_a=cross(e_a) real skew 3×3. Therefore local Weyl current map for two quaternionic color triples f,u∈H³ is real-linear gauge-profile map to one quaternion scalar
 q_{μa}=u† (E_μ⊗L_a) f = Σ_{i,j} ū_i E_μ (L_a)_{ij} f_j .
Actual physical Γ sign has unit magnitude and does not affect covariance. Here bar quaternion conjugation; quaternion norm multiplicative. This is local leading matrix element in actual collective derivative note §2, not arbitrary complex independent spin coordinates.

For any unit w∈H (a real scalar direction), cyclic invariance of quaternion real part gives
 Re(w̄ q_{μa})=Re(E_μ Z_a),  Z_a=Σ_{i,j}(L_a)_{ij} f_j w̄ ū_i.
Because four E_μ are real orthonormal (conjugating basis leaves orthonormal), Σ_μ Re(E_μ Z_a)^2=|Z_a|². Color cross generators each select one signed coordinate pair. Thus EXACT
 Σ_{μ,a}[Re(w̄ q_{μa})]^2
 = Σ_{j<k}| f_k w̄ ū_j − f_j w̄ ū_k |².
This is actual four-real scalar covariance Gram tested on w if independent isotropic real b_{μa} at a site. It is stronger information than trace/HS norm summed over w, and no fictitious independent complex gauge coefficients.

## 2. Full scalar frame from noncommuting relative quaternion ratios

Let f,u nonzero. Pick i with |f_i|≥||f||/√3, set F_j=f_i^-1 f_j (so F_i=1 and |F_j|≤√3). Let κ_f=max_{j,k}|[F_j,F_k]|. Normalize ||f||=||u||=1 temporarily. For unit w set v_j=w̄ ū_j, ||v||=1, A_{jk}=f_k v_j−f_j v_k, ε²=Σ_{j<k}|A_jk|². From i,j equation,
 v_j=F_j v_i− f_i^-1 A_{ij}.
So 1=||v||≤C|v_i|+Cε (absolute constants, |f_i|≥1/√3). If ε bounded below fixed, since κ_f≤6, desired lower ε≥cκ_f holds. Otherwise |v_i|≥c. Substitute into j,k:
 A_{jk}=f_i(F_k F_j−F_j F_k)v_i−f_k f_i^-1 A_{ij}+f_j f_i^-1 A_{ik}.
Choose pair with maximal commutator; multiplicative quaternion norm and bounded ratios imply |f_i| κ_f |v_i|≤Cε. Hence ε≥cκ_f uniformly w and u. Restoring scales,
 Σ_{μ,a}[Re(w̄ q_{μa})]^2 ≥ c κ_f² ||f||²||u||².
Thus noncommuting relative color quaternion ratios of f give full FOUR-real-coordinate scalar frame for every target u, not requiring an arbitrary full quaternionic matrix covariance.

Intrinsic gauge/color criterion: real 4×3 matrix F_R has quaternion components f_j as columns in R⁴. Relative ratios commute iff real span of f_j has dimension≤2. Indeed left multiply by f_i^-1; if all commute in H, all imaginary parts are parallel (cross commutator), so ratios lie in span_R(1,n) a common complex subalgebra; conversely a real span dim≤2 including1 has all imaginary parts parallel. This real rank is gauge invariant under real adjoint color rotation and right-unit rechoice of source Kramers quaternion coordinate (both real orthogonal transformations). Quantitatively if σ_min(F_R)≥δ_f ||f||, then after normalization left multiply by f_i^-1 gives three real columns 1,F_j,F_k with min singular≥δ_f/|f_i|. Their two imaginary columns have min singular at least this: for any real vector v∈R² choose scalar coefficient of first col canceling real part, apply full singular lower and ||(scalar,v)||≥||v||. Thus |Im F_j×Im F_k|≥(δ_f/|f_i|)² and commutator norm=2 cross≥c δ_f². Consequently scalar covariance frame lower ≥c δ_f⁴||f||²||u||² in gauge-invariant terms.

If relative ratios commute, for some nonzero u,w the frame fails: choose any nonzero v_i, set v_j=F_j v_i, define u by v_j=w̄ ū_j. All A_{jk}=f_i(F_k F_j−F_j F_k)v_i=0, including i pairs. Hence cannot claim unconditional scalar full frame purely from nonzero norm. For a specific u commuting ratios may still have full covariance; noncommuting is sufficient uniformly over target. This is exact local degeneracy criterion, different from real color line degeneracy of TRACE current completeness in previous derivative note: here rank≤2 real quaternionic color span can cause one missing scalar direction even when some current nonzero.

## 3. Precise relation to conditional spectral averaging and remaining physical source

U13 chiral column receiver needs conditional normal quaternion scalar z=u(N)†v with density at PHYSICAL scale a under actual old-weighted normalized law, not only integrated current norm. If actual physical coherent deformation has independent isotropic real b_{μa} in a locality where source f and target u overlap and f has noncommuting quaternion ratios bounded from zero, and leading derivative is this local map (or genuinely integrated coherent approximation with frame lower), then above gives nondegenerate four-real scalar covariance uniformly u. With actual Gaussian tangent and other columns fixed/unchanged under these perturbations, density bound follows and U13 positive column Schur averaging pays near-mass occupation. However if same b changes other columns, conditional covariance can collapse despite unconditional scalar frame. Need actual covariance relative to held other columns (e.g. genuine perturbation subspace in their kernel), or full compatible matrix frame. Also local f,u may be spatially separated, variable phases may cancel integrated smooth profile current, and f can lie real rank1 or rank2 quaternion color class; no universal frame. Actual coarse coordinate external f may itself one color at a root, so use theorem only for genuine propagated low source f(x), not deluding coordinate rank.

This does not supply gauge-adapted coherent profile likelihood; B7 gauge-orbit orthogonality note shows deterministic fixed-color global profile unsuitable on unfixed physical law. Original stationary linear response pure curl/gradient split is candidate for physical coarsened b, but complete nonlinear fixed-field effect and same-law old-weighted conditional distribution still required. No actual spectral probability, no U08/U09 score.