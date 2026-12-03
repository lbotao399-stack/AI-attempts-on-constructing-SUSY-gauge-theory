# Full logarithmic mass Hessian: frozen-lift direct loop versus gauge covariance

D06 Issue #300 / PR #303, input 3af0bef5d37c88b0ac556a3cba7f6171bf066cc1. Human Renko6626, native ChatGPT Astra astra_measure, independent counterexample reviewer. No Codex. Original Wilson–Majorana strict-subpole window and fixed compatible physical period P; a=P/N, beta proportional to log N. This is a full ordinary mass Hessian decomposition on its stated window, not the earlier intrinsic hole-excess contact.

## Original undivided marked Hessian

Use PR53 at 548321c0d44bf166c895ad11d69bf25978425a54, critical_mass_subpole_signed_chessboard.md (1)–(5) and critical_mass_gapped_comparison_seams.md (1),(3), including the common-event, oriented positive lift and complementary comass estimates; prior [subpole_bare_scalar_angles.md](subpole_bare_scalar_angles.md) and [spectator_contact.md](spectator_contact.md) B2 local inverse bound. At fixed real m in the strict subpole window, put x=1+m. Site-dependent variation is x exp[(a/x)(uφ+vψ)]−1, with first additive variations aφ,aψ, mixed diagonal a²φψ/x. For seam s define m_y^s=Z_s^-1∫ e^-S ∂_{m_y} Pf(CD_s) and m_yz^s analogously with second derivative. These are undivided original signed normalized marks, scalar site rank 12. Extend bilinearly to a smooth joint test F on a fixed guarded physical lifted chart. Exact complete Hessian is
```
H_s(F)=a²Σ_{y,z} F_yz(m_yz^s−m_y^s m_z^s)+a²/x Σ_y F_yy m_y^s.    (H1)
```
Coincident y=z included; no division on the original singular backgrounds. Fixed-rank marks bounded by C F1 and C F2 respectively in the finite complementary expansion (uniform row counts 12,24; no increasing rank).

On the common good event the alarm H vanishes and orientation is positive. Define the positive lift μ_s(dU) proportional to e^-S det(I+λA_alarm)^1/2 Pf C(D_s+H) with native source-independent prefactor. At this mass base *freeze* H, alarm prefactor and probability law while evaluating marked derivatives in the lifted Pfaffian; never differentiate the mass-dependent good set, lift or normalizer. Write G_s=(D_s+H)^-1, q_y=½tr G_yy, ell_yz=−½tr(G_yz G_zy). Pointwise lifted first and second derivative ratios are q_y and q_y q_z+ell_yz (Jacobi Pfaffian and ∂G=−G Π G); includes repeated site without factorial. Thus
```
H_s(F)=a²Σ F_yz[Cov_μs(q_y,q_z)+E_μs ell_yz]+a²/x Σ F_yy E_μs q_y + O_F(a^∞).   (H2)
```
On good exact original unnormalized equality. Off good original integrated F_k≤(β/c)^k ε Z_s, ε≤Ce^-cβ², by actual complementary comass source comparison. Lift off-good positive mass O(ε), q and ell bounded by B2 uniformly at each site block, Z_lift/Z_s=1+O(ε). Per-pair normalized error O(β²ε), including products of means. After multiplying by a²V² at fixed P still superalgebraic. No unlifted inverse products asserted integrable off good.

## All-AP seam and whole tagged positive lift symmetry

Compare physical temporal AP T to all-AP A. For each y,z, in each changed coordinate place seam cut at midpoint of a largest gap between their two coordinate positions; distance ≥N/4−2 from each. Site spin-sign change conjugates D, determinant 1 since twelve entries/site; gauge-only diagonal H unchanged; closed scalar traces q and ell gauge/sign invariant. D_T−D_A supported on seam endpoints Σ, bounded stencil norm. Uniform gap and weighted finite-range inverse conjugated by e^{θ dist(.,y)/β} give ||P_y G_s P_Σ|| and reverse norm ≤Cβ e^-cN/β. Resolvent gives every block in q_y,q_z,ell_yz difference ≤Cβ² e^-cN/β, possibly reducing c. Actual positive normalized lift density ratios are bounded by e^{±2B_N}, B_N=CN³β e^-cN/β, by native seam comparison. Uniform block bounds then imply H_T equals H2 with μ_A up to superalgebraic error after all pairs.

Now mix the ENTIRE positive all-AP lift including tiling and mark operator: tagged finite mixture under translations and proper signed coordinate permutations. Original signed all-AP H_A invariant; transformed lifts satisfy same marked errors after relabeling. Both first and second raw moments agree uniformly with original all-AP marks. Hence covariance in H2 is of the joint tagged mixture μ̄_A, NOT average of conditional covariances; between-chart covariance included. q and ell covariantly defined on transformed tagged operators, site AP signs/spin rotations cancel in trace, even if original tiling failed symmetry. μ̄_A joint law is exactly translation/proper hypercubic invariant.

## Contact expansion and rotation reduction

Define K_N(h)=E_μ̄A ell_{0,h}, q̄=E q_0. By cyclic trace and translation K_N(h)=K_N(−h). Proper signed permutations imply Σ_h K_N(h) h_i h_j=δ_ij Σ_h K_N(h)h_1². Here h is symmetric shortest lift of each residue; at tie N/2 use average over both signs in each tied coordinate, so exact equivariance. Uniform lifted site-block estimate B2, C exp(−θ dist/β), gives shell moments Σ_h(1+|h|^j)|K_N(h)|≤C_j β^{4+j} for j=0,2,4. Define c_N=q̄/x+Σ_h K_N(h)=O(β⁴), b_N=½Σ_h h_1² K_N(h)=O(β⁶). For each y Taylor expand F(ay,ay+ah) through cubic; opposite lifts cancel odd terms. Remainder ≤C a⁴|h|⁴||F||C⁴, with smooth compact guarded chart periodically extended. Original physical scale a²V means summed remainder O_P(a²β⁸). Exact Wick loop plus explicit logarithmic mass contact now equals
```
a^-2 c_N [a⁴Σ_y F(ay,ay)] + b_N [a⁴Σ_y Δ₂F(ay,ay)] + O_P(a²β⁸).
```
Fourth-order diagonal cubature and second-order cubature for Δ₂F (smooth compact periodically extended chart; bounds on sufficiently many derivatives) give O_P(a²β⁴) and O_P(a²β⁶) errors respectively. Can use higher-order periodic Poisson quadrature; guard and smoothness uniform under rotation of test. For a nonsymmetric F the diagonal Δ₂ integral can equivalently be read as its symmetric counterpart as H and K symmetric. We obtain
```
H_T(F)= a^-2 c_N ∫F(X,X)dX + b_N ∫Δ₂F(X,X)dX
        + G_N(F) + O_F,P(a²β⁸),                                (H3)
G_N(F)=a²Σ_{y,z}F_yz Cov_μ̄A(q_y,q_z).
```
Each displayed contact integral is invariant under simultaneous SO(4) rotations of arguments on a common guarded chart irrespective of divergence of the coefficients. Thus actual complete signed mass Hessian angular defect equals the defect of the single remaining positive-lift scalar gauge covariance G_N, up to O_F,P(a²β⁸). No choice of contact subtraction needed for defect; no covariance-decay or mixing bound inferred from pointwise scalar convergence. Constants fixed-P, not uniform physical-volume, no actual tuned trajectory.

## Source/novelty and limits

PR268 current inspected 69517045d353e46affd3ed5d4ed09cfe74708ed8: majorana_elimination/signed_scalar_susceptibility.md splits transfer cyclic covariance; ward/NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION.md controls compact-band pressure, not spacetime pointwise scalar gauge covariance; ward/NEAR_POLE_SPATIAL_SUM_AND_MARKED_MASS_RESPONSE.md Ward current derivatives. PR304 scalar_excess and prior PR303 intrinsic transfer hole contacts are different decompositions. H3 pays the direct fieldwise fermionic loop of the actual ordinary two-mass Hessian, not the full covariance. Full D06, physical a^-3 general source normalization, critical mass trajectory and continuum/volume limits open. No score or criteria change.

