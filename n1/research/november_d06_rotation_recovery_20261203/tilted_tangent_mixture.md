# Actual fixed-volume flat-chart marginal obstruction for the ratio-three path-mixture carrier

D06 Issue #300 / PR #303, input c4072e6bf722aa577f8b2b8ba5aeb2ba7b043fb6, ratio3_tilted_pin.md. Human Renko6626; native ChatGPT Astra fresh_scope_audit, independently reviewed by proof_audit. This compares the new normalized tilted path-mixture and aligned straight-path block carriers on an explicitly conditioned original signed gauge+Majorana law. Not a full toron-unconditioned law, no physical continuum or D06 counterexample, no no-go for other tilted kernels.

## 1. Common fixed geometry and exactly normalized kernels

Use time-fixed R=diag(2J_3/3−I,1), A=3R, Γ0={sum spatial coords≡0 mod3}, skew periods PΓ0 and fine P=Na with N multiple6≥12 fixed throughout β→∞. Both fine orientations aZ4 and aR Z4, same coarse3aZ4, physical temporal AP or allAP char preserved by R. Fine coordinates z on either orientation identify the same finite cubical quotient Z4/NΓ0. Coarse time×spatial(e1) plaquette fits a contractible chart. Native finite sources/charge measure as ratio3_tilted_pin.md and original n1/research/october_recovery_20261125/15_majorana_block.md §§1.2–1.5 (pinned in prior packet). At each coarse edge use previous normalized Haar kernel with central κ replaced by the actual β-dependent Wilson-class noise

κ_{βp}(h)=c_{β,p}^{−1} exp[−β p(1−½Re tr_f h)], p>0 fixed.

Aligned path is three straight fine hops. Tilted common spatial e1 displacement in fine coords (−1,2,2), 30 monotone shortest labels; choose label uniformly and independently across coarse edges, conditional on fine history. This is exactly the normalized path mixture since each translated κ integrates1. The coarse time path is fixed three hops. Draw independent H_e with density κ; V_e=H_e U_{γ(e)}. Reversal uses inverse, central inversion symmetry. Coarse Majorana kernel is the previous normalized charge Gaussian, integrates exactly1 for every fine ψ,U, irrespective of original Pf zeros. We examine outgoing gauge marginal, integrating coarse η first; original undivided fine Grassmann integration gives physical oriented Pf p_m(U). Thus if whole joint carriers matched on this chart, these gauge marginals must match. No division by fieldwise Pf beyond positivity of the conditioned chart.

## 2. Actual normalized shrinking flat chart and toron handling

Gauge-fix rooted spanning tree by triangular Haar change, tree links identity; leftover compact link variables independent Haar, residual global root conjugation. Choose trees carried by R between orientations. Let X_e be real principal quaternion logs near identity, tree logs zero, L this real edge cochain slice for each color. Split L=H⊕Y orthogonally in finite counting norm, H=ker d1∩L (closed cochains, includes flat torons), d1 elementary plaquette curl. Choose r∈(1/3,1/2), condition the ORIGINAL normalized signed law on event ||h||≤β^-r,||y||≤β^-r, X=h+y in this real chart. Event uses only fine U, invariant under residual color rotation and hence gauge saturated, independent of output labels/noises/η and sources; orientation transported by mapped trees. Fixed finite volume, mβ→0 e.g. strict-subpole mass scale, but no need any growing-volume gap. At identity temporal AP finite Wilson D_0 invertible; oriented Pf p0(I)>0 by continuation from positive m. Polynomial continuity gives p_mβ(U)/p0(I)→1 uniformly on shrinking chart, positive for large β. Haar Jacobian near log0→constant. Wilson energy

E(U)=½||d1 X||²+O(||X||³)=½||d1 y||²+O(β^-3r),

so β error O(β^{1−3r})→0 uniformly (quaternion halftrace expansion). Actual conditioned law is positive with relative density 1+o(1) uniformly to product: Y'=√β y with finite Gaussian density exp(−||d1Y'||²/2) truncated at radius β^{1/2−r}→∞, and H'=β^r h uniform unit ball. Therefore Y' tends in every fixed moment to Gaussian on Y, nonzero Hessian there. H' bounded, √β h need not bounded. This is not asserting full probability mass in chart: global toron components can dominate unrestricted law, charts shrink, and no normalization comparison outside.

For contractible closed loop integer edge current j, d0^* j=0 and total signed each direction zero, hence annihilates gradients and harmonic constant edge fields. Tree-zero slice L complements im d0 by elementary tree integration. Project L to orthogonal complement of gradients; quotient then splits harmonic constants/coexact im d1*, with induced map Y→coexact a linear isomorphism preserving curl. Its Jacobian constant. Thus j·Y' has covariance one-color ⟨j,L1^+ j⟩, where cubical Hodge Laplacian L1=d0 d0*+d1*d1 equals scalar graph Laplacian per oriented link component on this periodic cubical quotient (commuting translations). Harmonic constants exactly kernel. This identity independent of tree chart for closed homology-zero current. d1 h=0 and j⊥ker d1, so toron (possibly large √β h) contributes nothing linearly.

## 3. Genuine outgoing loop tangent and moments

Noise radial Haar density at id gives √β log H_e→N(0,p^-1I_3), all fixed moments; expand price 1−cos|X|=|X|²/2+O(|X|⁴), Haar Jacobian smooth, outside fixed small ball exp suppression. More specifically logs exceed β^-r with probability ≤polyβ exp(−cβ^{1−2r}). On event all four relevant logs ≤β^-r, Baker–Campbell–Hausdorff finite-word remainder for coarse plaquette is O(β^-2r) uniform using complete paths and noises near I; scaled error √β O(β^-2r)→0 since r>1/3. Current j annihilates h at linear order, so scaled tangent is sum gaussian j·Y' and four independent noise vectors with orientation signs. Tail moment cost paid by globally bounded β plaquette price ≤2β and noise tails; truncated gaussian Y' moments uniform, Taylor of halftrace gives convergence in all fixed moments of actual gauge invariant Zβ=β(1−½Re tr_f V_C) to |Y_loop|²/2. Conditioned on path labels, Y_loop centered isotropic 3-color Gaussian with each coordinate variance σ²=v(j)+4/p, v(j)=⟨j,L1^+ j⟩. Aligned straight carrier has a single such Gaussian. Tilted has 30² combinations P,Q of bottom/top spatial sides (time sides fixed) independently uniform, each current contractible and homology-zero. This is actual mixture, not replacing random path by average transport at tangent.

## 4. Strict orientation-sensitive variance heterogeneity on skew quotient

In tilted fine coordinates write J_{P,Q}=T+B_P−τ_3 B_Q, T fixed time sides, B_P spatial path current at t=0, τ_3 time shift by 3. Choose P=(+e2,+e3,−e1,+e2,+e3), Q=(+e3,+e2,−e1,+e2,+e3), δ=B_P−B_Q elementary square current ≠0 with zero spatial mean per link direction. Bilinear expansion of v gives

v(P,P)+v(Q,Q)−v(P,Q)−v(Q,P)=−2 M,
M=⟨δ,L1^+ τ_3δ⟩.

The skew graph is product of time Z_N and spatial quotient Z³/NΓsp with 3N³ sites, spatial characters diagonalize L_sp. δ has no zero-spatial Fourier component. For each nonzero spatial k eigenvalue λ_sp>0, scalar time inverse (λ_sp+L_t)^−1 has strictly positive lag3 kernel: ∫_0∞e^-λ_sp u exp(−u L_t)(0,3)du, random walk heat kernel on connected finite cycle strictly positive for u>0. Hence M=V_s^-1 Σ_{k≠0,j}|δhat_j(k)|² G_{λ_sp,N}(3)>0. Explicit witness k=(0,π,0) valid since N even, λ_sp=4, unnormalized δhat_e3=−2 ⇒ M≥4/(3N³)G_{4,N}(3)>0. No temporal zero-mode inversion required for δ. Thus at least two of 900 label variances σ² differ; max−min≥M from four-label relation, and Var_label(σ²)=½Σ w_s w_t(σ_s²−σ_t²)²≥M²/900². Additive common noise 4/p does not alter variance heterogeneity.

For isotropic 3D Gaussian with each coordinate var σ², EZ=3σ²/2, EZ²=15σ⁴/4 for Z=|Y|²/2. Tilted limiting actual marginal therefore satisfies

EZ²/(EZ)²=(5/3)[E_label σ⁴/(E_label σ²)^2] >5/3,

with excess ≥(5/3)M²/[900²(E_label σ²)^2]. Aligned single Gaussian exactly5/3. Holds for any fixed finite p>0 on each side separately, even if scalar noise calibration matches EZ. A single stiffness cannot identify these conditional flat tangent laws; path mixture leaves higher cumulants despite free fermion wave/kinetic match. A different path kernel, orientation-specific interaction or averaging prescription is not excluded, and this supplies no uniform growing-volume/physical angular lower. It concerns the specified new carrier and source-independent shrinking chart only, no D06 failure claim.

## Evidence

Exact JS recurrence720, modeVariance4500, fourLabel5, kurtosis25, retune25 (5,275 exact rational/integer controls, plus setup checks): scalar periodic Green, explicit admissible π spatial mode projection of 30×30 paths, covariance identity/strict mixture for mode-only fixtures; analytic proof sums all spatial modes. Lean finite helpers independently replayed, see receipt (Lean 4.36, not pinned project toolchain). Distinct native AI review PASS. No Codex.
