# Quantitatively constructive charge-one exact-edge witness and minimal-kernel threshold

26 December 2026 UTC, independent OpenAI Dot lane. Research only. This strengthens the smooth BPST construction in overlap_np_index_four_minimal_kernel_dec26.md and its independent audit. No matrix diagonalization, integration or repository/grade change. Pinned analytic inputs: smooth_index_bridge.md c8f58df9632f992f9c1404a3302be2ca14ce7ca6; nonabelian_center_index.md 2d17682fdcb527df320e3797973cdd1b4a13802c §§1–4, both at b62ef8e5; Yuan arXiv:2612.01398v1 §4.3 exact-edge curvature trisection, applied to the complex sign trace as in the pinned nonabelian comparison, and donor mass-one HJL inequality. The eventual smooth index theorem is used only after an explicit all-refinement gap and index-preserving homotopy; its unknown mesh threshold does not enter the explicit index claim.

## 1. Explicit geometry and curvature bound

On the flat unit four-torus take the coordinate ball centered at (1/2,1/2,1/2,1/2), radius 2R with R=1/8. Clutch by the degree-one SU(2) map on the inner/outer overlap, with sign consistently chosen for desired orientation and BPST duality. Let ρ≤R be the instanton size. Use the regular BPST gauge inside r≤R and the singular gauge on the exterior chart, times a smooth radial cutoff χ that is 1 at r≤R, zero at r≥3R/2, 0≤χ≤1 and |χ'|≤4/R. Such a cutoff is obtained by smoothing a piecewise linear ramp of length R/4 on [9R/8,11R/8] with a nonnegative unit-integral smooth kernel supported inside [-R/8,R/8]. Both gauge representatives are unchanged on an overlap where χ=1, so the result is a smooth compatible connection on the fixed degree-one clutched bundle.

With t_a=−iσ_a/2 and standard 't Hooft symbols, BPST curvature components are −4ρ² η^a_{μν}/(r²+ρ²)^2; at fixed μ<ν the coefficient vector has length one before the scalar factor. For su(2) coefficients the fundamental operator norm is half their Euclidean length, the adjoint operator norm is their length. In the singular gauge, A^a_μ=2ρ² barη^a_{μν}x_ν/[r²(r²+ρ²)] up to a rotation/sign; for fixed μ the vector length before the scalar factor is at most r. On the transition annulus r≥R,

    ||A_μ||_adj ≤ 2ρ²/R³,    ||F_{μν}||_adj ≤ 4ρ²/R⁴.

The cut curvature is F_cut=χF+dχ∧A+(χ²−χ)A∧A. The derivative term is at most 2(4/R)(2ρ²/R³)=16ρ²/R⁴ on each coordinate plane. The commutator term is bounded by (1/4)·2(2ρ²/R³)²=2ρ⁴/R⁶; this uses only operator submultiplicativity, not a sharpened Lie norm. Thus the transition curvature satisfies ||F_cut,μν||_adj ≤22ρ²/R⁴ for ρ≤R. Its wrong-duality component is bounded by 18ρ²/R⁴, because χF has the original duality and the Hodge projection averages two complementary plane entries. The wrong-duality component is zero elsewhere. The global curvature bound is

    F_* = max(4/ρ²,22ρ²/R⁴) for the adjoint,
    F_* /2 for the fundamental.

Exact coordinate rectangle holonomy obeys ||1−U_p||≤a² F_*/2 in the fundamental and ||1−Ad U_p||≤a² F_* in the adjoint, by integrating parallel translates of curvature while sweeping the rectangle. No auxiliary lattice truncation error is needed.

## 2. Explicit mesh for the index, independent of eventual theorem threshold

Choose ρ=R for a simple index witness. Then F_*=22/R²=1408, fundamental bound 704. Every even N≥1024 gives a=1/N with

    a² F_* < 1/100,     a² F_*/2 < 1/960.

Thus the exact edge links belong strictly to the actual positive collar, and the Yuan exact-edge directional trisection hypothesis (rectangular steps ≤a) holds. In each directional trisection the copied tuple and actual refined tuple differ by the curvature-controlled straight homotopy, followed by the child-slot rotation; the two extra blocks have zero sign trace. This is the complex index calculation of nonabelian_center_index §§2,4, which does not require the quaternionic colour-family hypothesis in Yuan's stronger KO statement. Flat AP spin signs cancel on plaquettes and are preserved on wrapping edges. Four directional subdivisions give the exact-edge family at N→3N and preserve ν, and the same curvature margin holds at every subsequent finer step.

The pinned smooth index theorem identifies ν=±4 eventually along this exact same fixed-bundle family: ch₂(End₀ E)=−4c₂(E), |c₂|=1, flat torus and spin line add no characteristic factor. Since every auxiliary exact-edge iteration preserved the integer ν, the original N=1024 (and every even N≥1024) already has |ν|=4. Unknown eventual theorem threshold is eliminated without approximating it. This establishes an explicit finite index witness, not a direct 1024⁴ matrix diagonalization and not yet explicit minimal kernel rank. Site frames can be chosen independently at vertices, so periodic graph links do not require a smooth global bundle trivialization.

## 3. Explicit small instanton and continuum wrong-chirality gap

For a quantitative minimal smooth kernel construction, choose ρ=R²/32=1/2048. The exterior contains U={x₁∈[0,1/4]}×T³, entirely outside the cut BPST support. In the exterior trivialization the color connection is zero; AP spin along x₂ yields ||ψ||²_U≤π⁻²||∇₂ψ||²_U by the one-coordinate Fourier series. For the periodic scalar |ψ|, the fundamental theorem of calculus along x₁ and |a+b|²≤2|a|²+2|b|² imply, averaging the comparison point in [0,1/4],

    ||ψ||² ≤ 2||∂₁|ψ|||²+8||ψ||²_U
           ≤ 2||∇₁ψ||²+(8/π²)||∇₂ψ||²_U ≤2||∇ψ||².

This is the global Kato/Poincare estimate with an explicit uniform constant C₀=2, even when the core instanton is large. On unwanted chirality the Weitzenbock curvature term is bounded in norm by 6 times the opposite duality curvature plane bound, ≤108ρ²/R⁴ (the six coordinate pairs have unit gamma norm). With our ρ, C₀×108ρ²/R⁴=216/1024<1/2. Therefore

    ||D_bad ψ||² ≥ (1/2)||∇ψ||² ≥ (1/4)||ψ||².

In particular the continuum unwanted Weyl operator is injective with singular gap ≥1/2; the index proves exactly four continuum modes on the desired chirality.

For this fixed small connection F_*=4/ρ²=16,777,216, fundamental bound 8,388,608. At N=131072 (2¹⁷) the curvature product a² F_*=1/1024<1/100 and fundamental defect ≤1/2048<1/960. Thus this **same small-size** explicit sequence has ν=±4 already at every even N≥131072 by §2. Exact absence of extra *lattice* modes at that specific mesh does not yet follow from the index alone. The following gives a quantitative sufficient further refinement without an unknown Rellich rate.

## 4. Quantitative zero-mode exclusion: explicit threshold in fixed smooth chart constants

All constants below depend only on the single fixed smooth small-size connection of §3 and chosen explicit smooth charts, not on a or unknown lattice eigenvectors. A numerical evaluation of their conservative derivative bounds is optional; no such evaluation is asserted here.

**Global embedding.** Choose a finite smooth square partition α_i subordinate to the compactly overlapped inner and exterior charts, Σ_iα_i²=1. For example on the radial overlap take cosine/sine of a smooth angle that is constant near both overlap ends, with the same type of convolution cutoff as above. Let e(x) be the isometric smooth bundle embedding into a trivial finite-dimensional real color space mapping a physical color vector to its α_i-weighted local coordinates; P=e e* is the smooth orthogonal projector. Complexify for spinors. Define a smooth ambient unitary connection ∇̃ preserving E=im P and its orthogonal complement by the direct sum of the embedded physical connection on E and (1−P)d on the complement:

    ∇̃s = e∇_E(e*P s)+(1−P)d[(1−P)s] = ds + A(x)s.

The matrix A is smooth on the unit torus, anti-Hermitian, and all its derivatives are bounded by fixed explicit chart and partition derivatives. The spinor bundle is the flat AP twisted trivial spin space, treated by antiperiodic Fourier series; no additional embedding in spin is needed. Angular transition g=x/r and its adjoint are smooth on the fixed annulus, and the regular and singular BPST expressions with fixed ρ are smooth on their respective chart supports. Thus P, A and their needed sup derivative bounds can be computed from the explicit construction. Let A∞=max_μ sup||A_μ||, and P_lip=Σ_μ sup||∂_μ P||.

**Discrete H¹ and interpolation.** Suppose normalized chiral v_a is an exact unwanted lattice zero mode; normalize with a⁴ counting measure. H=chir(W−1), H²≥1−30F_*a². With B and K as in the original note, the exact zero-mode sign relation gives <B>≤30F_*a² and Σ_μ||a^-1(T_μ−I)v_a||²≤60F_*. Let C=30F_*. At each site embed u_i=e(x_i)v_i; extend u_i across the seams with the actual AP signs. The ambient parallel transport along any nearest coordinate edge differs from identity in norm by ≤a A∞ (integral equation along the edge), and restricts to the physical transport under e. Thus the ordinary AP discrete gradient satisfies

    Σ_μ||a^-1 Δ_μ u||² ≤ 4C+8A∞² =: M².

Let U_pc be the cell-constant interpolation at the lower corner (norm exactly one), U_lin the multilinear interpolation on each small cube with the AP seam signs. By Jensen over the product barycentric weights, ||U_lin||₂≤1. Each derivative in direction μ is a convex combination of the 2³ parallel edge difference quotients; integrating its squared magnitude on a cube and summing cubes counts each directed μ edge with total weight one. Hence ||∇U_lin||₂≤M. Telescoping along at most four coordinate edges from the lower corner, Cauchy–Schwarz and Jensen give ||U_lin−U_pc||₂≤2 a M. These are ordinary scalar/finite-vector estimates, independent of the color dimension and unaffected by AP wrapping (the seam sign multiplies both edge values after transport).

Set W_c=P U_lin. Since U_pc lies in im P at its lower corner, pointwise ||(P(x)−P(x_i))U_pc||≤a P_lip ||U_pc||. Therefore

    ||W_c−U_pc||₂ ≤ a(2M+P_lip) = a C_I,
    ||W_c||₂ ≤1,   ||W_c||_{H¹} (sum norm) ≤1+M+P_lip = C_W.

The derivative estimate follows from d(P U_lin)=(dP)U_lin+P dU_lin; with sum of P derivative sup norms, no √4 factor is missing. W_c stays in the unwanted spin chirality.

**Fixed-scale smoothing and continuum right inverse.** Put η=1/(8 max(C_W,1)), use the usual AP Fourier heat operator S_η=e^{η²Δ}, and let wη=P S_η W_c. Since P W_c=W_c, ||wη−W_c||₂≤||S_η W_c−W_c||₂≤η||∇W_c||₂≤1/8; the Fourier inequality is 1−e^{-x²}≤x for x≥0. Also ||wη||≤1. If a C_I≤1/8 then ||wη−U_pc||≤1/4. In particular Re <wη,U_pc>≥3/4 in the ambient Hilbert pairing. The smoothed field is a smooth section of E and of the bad chirality.

Let φ=D_bad (D_bad*D_bad)^−1 wη. By §3 and elliptic regularity this is smooth and has opposite chirality, with D_bad*φ=wη and ||φ||₂≤2||wη||≤2. In the ambient bundle the Dirac operator is D̃=γ·(∂+A); its restriction preserves E. The adjoint equation is the full ambient D̃ φ=−wη in the skew-adjoint convention. Sign is immaterial to the norm estimates. These equations allow explicit derivative bounds independent of v_a as follows.

For multi-index order k let X_k(u)=Σ_{|α|≤k}||∂^α u||₂. Define

    M_{A,k}=Σ_{|α|≤k} Σ_{β≤α} binom(α,β) ||∂^β(Σ_μγ_μ A_μ)||∞.

The free AP flat Dirac identity by Fourier is ||γ·∂u||₂²=Σ||∂_μ u||₂². Therefore the sum of four first-derivative norms is at most twice ||γ·∂u||₂. Apply this to each ∂^αφ and use the differentiated ambient equation; even if a derivative occurs more than once the resulting upper bound is valid. This gives the explicit recursion

    X_{k+1}(φ) ≤ (1+2M_{A,k}) X_k(φ)+2X_k(wη),   X₀(φ)≤2.

The right-hand smooth bounds X_k(wη) are explicit by Leibniz for P and heat: for j≥1, ||∂^αS_η W_c||₂≤(j/(2e))^{j/2} η^{-j}||W_c||₂ for |α|=j, while j=0 costs one. Iterate k=0,...,4 to bound X₅(φ). For j≤2, Sobolev C^j follows directly from Fourier Cauchy–Schwarz on p∈2π(Z+1/2)^4:

    ||∂^αφ||∞ ≤ [Σ_p |p|^{2j}(1+|p|²)^{-5}]^{1/2} ||φ||_{H⁵},
    ||φ||_{H⁵} ≤ √(5!) X₅(φ).

The sums are finite (5−j≥3>4/2), and can be bounded by elementary annular counting. The multinomial estimate in the last line follows by expanding (1+Σ p_μ²)^5, every coefficient at most 5!. Thus obtain a uniform computable M₂ bound for max_{μ,ν}||∇̃_μ∇̃_ν φ||∞ from the C² norm and ambient A∞, max||∂A||∞, using Leibniz. Similarly define a bound L_w=Σ_μ||∂_μ wη||∞ from the heat/partition formula and H⁴ Fourier Sobolev. Both bounds are on the entire allowed lattice-zero-mode interpolation family, not on an unknown test vector chosen after taking a limit.

**Uniform consistency and contradiction.** Exact edge Taylor expansion of any fixed smooth section, in the weighted lattice norm, yields for the dimensionless Wilson W_a and M₂ as above

    ||W_a S_aφ−a slash∇φ||₂ ≤4 a² M₂,
    ||(W_a+W_a†)S_aφ||₂ ≤4 a² M₂.

Here S_a denotes sampling of continuum fields; in the first expression slash∇φ is also sampled. For one direction the symmetric B and the anti-symmetric K remainder each cost at most (a²/2)M₂; sum over four directions. The estimates hold for ∇̃ on the ambient bundle and thus for the sampled physical section. To estimate W_a†W_a, write W_a S_aφ=a S_a slash∇φ+R, ||R||≤4a²M₂. On ψ=slash∇φ, max||∇ψ||∞≤4 M₂, and the elementary first difference estimate for W_a† gives ||W_a†S_aψ||≤8a·4 M₂=32aM₂. Also W_a=4I−ΣU_μ, U_μ=C_μ−γ_μ A_μ=(I−γ_μ)T_μ/2+(I+γ_μ)T_μ*/2 is exactly unitary, since complementary spin projections commute with T_μ. Hence ||W_a||≤8 and the sharper ||W_a−1||≤7 are exact (the latter saturates free all-π momentum). Thus ||W_a†W_a S_aφ||≤64a²M₂ and

    ||(H²−1)S_aφ||≤68a²M₂.

On the actual spectral interval [1/2,49], the function (t^-1/2−1)/(t−1)=−1/[√t(1+√t)] extends continuously at 1 and has sup≤1. Applying it in functional calculus gives ||(|H|^-1−1)S_aφ||≤68a²M₂. The exact polar identity 2D_a=1+(W_a−1)|H|^-1 and ||W_a−1||≤7 prove

    ||2D_a S_aφ/a−S_a slash∇φ||₂ ≤480 a M₂.

The same estimate holds for the adjoint by chir-Hermiticity and the continuum skew-adjoint/chirality relations; all derivative norms are unchanged by chir. Since v_a is an exact zero mode,

    |<S_a wη,v_a>| = |<S_a D_bad*φ,v_a>|
                  ≤480 a M₂.

Under the isometric embedding this lattice pairing equals the cell integral of the samplewise wη against U_pc. Replacing the sampled wη by wη(x) in each cell costs at most a L_w ||U_pc||₂=a L_w by smoothness and unit torus volume. Consequently |<wη,U_pc>|≤a(480 M₂+L_w), contradicting Re <wη,U_pc>≥3/4 whenever a(480 M₂+L_w)≤1/4.

Thus a concrete sufficient refinement bound is any even N satisfying

    N≥131072,  N≥8 C_I,  N≥4(480 M₂+L_w),

with the explicitly computable bounds above from that one fixed small BPST family. No unknown subsequence, compactness rate or full eigenvalue calculation enters this sufficient threshold. It has not been reduced to a numerical integer because the chosen smooth partition/cutoff sup derivatives and Fourier sums have not been evaluated; the formulas specify an elementary finite bounding procedure. In contrast the index-only meshes 1024 and 131072 for the two choices of ρ are already explicit exact integer witnesses. Once the numeric or symbolic threshold is imposed, no unwanted lattice zero mode is possible and the held exact index ±4 forces total complex kernel rank exactly four. The existing maximal-rank minor and collar argument then gives nonempty Haar-open positive support.

Neither these quantitative witnesses nor the enormous conservative threshold supply uniform continuum saturation of local sources on the interacting trajectory. No continuum fugacity, neutral Ward correction, interacting determinant comparison or score is asserted.
Independent same-family audit: accepts curvature constants, AP slab Poincare, explicit index meshes under pinned trisection theorem, and quantitative chirality-exclusion inequalities. The actual bundle-chart overlap is chosen wholly inside χ=1 plateau (e.g. radii R/2<r<R); the larger coordinate ball r<2R is merely available geometry, not the inner chart on which an uncut gauge potential is used. Exact W norm bound, H² Taylor 68a²M₂, polar consistency 480aM₂, interpolation, heat and Fourier/Sobolev constants all checked. Explicit index thresholds are integers, while the minimal-kernel threshold remains a computable expression, not evaluated numerically. No fresh different-family review or physical continuum lower bound.
