# Step16 exact compact Fourier reconstruction and cutoff profile bounds

Fourth native pass, local preparation only. Exact inputs in README.md:
main 55e2bc6661418f7c8ba06e46b59394c7bd7e5a5d, owner PR #1639
bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c, Limits blob
6cb1cb6755310124994ad9b99596bf95b2c66336, §4 lines 766–805.
This replaces the remaining analytic Fourier tasks recorded in the
locked FOURIER-README.md, with the caveats below. Root built the pinned
Mathlib.Analysis.Fourier.AddCircleMulti target successfully; source
proofs use its real torus coefficients and convergence theorem.

## Checked mathematical content

1. torusRep chooses the actual unique half-open representative in
   ∏(a_i,a_i+1]. torusRep_comp_eq_on_closedCube proves agreement on
   the full closed cube, including all boundary intersections:
   if a representative jumps from lower face to upper face, the
   compact-interior test vanishes on both. The map from the compact
   closed cell to the Hausdorff torus is continuous and surjective,
   hence a quotient map (not an unproved continuity assertion about
   the half-open representative itself). Therefore torusLift is an
   actual bundled continuous function.
2. mFourier_eq_cubePhase verifies the exact negative-frequency phase
   against Mathlib's mFourier (-n); mFourierCoeff_eq_cubeCoeff identifies
   the coefficient using the exact normalized restricted product
   Lebesgue cell. hasSum_torusLift applies the actual
   hasSum_mFourier_series_apply_of_summable theorem, with checked
   coefficient summability from FourierCoefficients.lean.
3. For a given positive margin δ, explicit cellCutoff(t) equals
   H((t-a)/δ) H((a+1-t)/δ) with the smooth transition H. It is one on
   [a+δ,a+1-δ] and zero outside the open cell. jointCutoff is the
   coordinate product, smooth and compactly supported in the closed
   larger cube. cutoffMode uses the positive Fourier character times
   this cutoff. hasSum_cutoffModes is a literal pointwise HasSum for
   the compactly supported test throughout ℝ^d, both inside and
   outside the larger cube, when the original support lies in the
   smaller box. This smaller-box margin is precisely the source
   choice; we do not assume the actual test is periodic globally.
4. frequencyCLM n = 2π Σ n_i x_i is an actual continuous real-linear
   map. positivePhase_eq_comp writes the character as exp(i*freqCLM).
   The exact iterated one-dimensional phase derivative has norm 1
   (for frequency 1), and norm_compContinuousLinearMap_le plus the
   checked frequencyCLM norm bound gives
       ‖D^j character_n‖ ≤ [2π d (1+radius n)]^j.
   Compact cutoff derivatives are uniformly bounded for all j ≤ m.
   Leibniz now yields cutoffMode_deriv_bounds:
       ∃ C≥0, ∀ j≤m n x,
          ‖D^j cutoffMode_n(x)‖ ≤ C (1+radius n)^m.
   Constants depend on the chosen larger cell, δ, dimension, finite
   jet order, but not n and x.
5. cutoffFourier_uniform_jets establishes **uniform** convergence of
   the finite-subset partial sums' actual iterated Fréchet derivatives
   to D^k f for every k≤m. It uses the precisely weighted summable
   coefficients at r=m+d+2, multiplication by the true cutoff
   profiles, Mathlib iteratedFDeriv_tsum_apply, and
   tendstoUniformly_tsum. This is not just an estimate on formal
   derivative series. Arbitrary finite m is available with a smooth
   test and enough derivatives.
6. With the exact flattening finProdFinEquiv : Fin 4 × Fin p ≃
   Fin (4*p), cutoffMode_position_factor identifies the genuine
   profile as the product of p four-coordinate single-position
   modes. positionBlock_radius_le proves each block frequency radius
   is at most the full radius. The theorem positionProfile_product_bound
   bounds the product of any selected block derivative norm, each of
   order ≤s, uniformly in all x by B(1+radius)^(p*s).
   In particular the separate sup bounds follow from the same
   per-block cutoffMode_deriv_bounds; no joint derivative estimate
   is substituted for the source's product of position norms.
   Thus set s=D+1+ceilΔ, m=p*s, d=4p and r=m+d+2 exactly.
7. finiteEval_actual_fourier_bound now combines the actual
   coefficients, actual compact synthesis profiles, and exact
   finite signed evaluation. The remaining physical hypothesis is
   the bound for each explicitly defined product-profile evaluation
   (from Limits (8), or (1) at a fixed period for the cutoff step).
   It concludes the joint evaluation bound with explicit factor
       max(M0,Mr/π^r) B 2*2^d,
   where M0 and Mr are bounds of the true joint test's zeroth and
   r-th derivative respectively. Neither HasSum nor coefficient
   decay remains as a premise of this actual finite-evaluation lemma.

## Scope and physical adapters still required

The analytic proof is on the normalized coordinate box Fin d→ℝ,
with d positive for the Fourier summation (empty list is scalar).
A fixed larger physical box is transformed to this unit box by
affine coordinate scaling; conversion of derivatives to physical
joint space Fin p→EuclideanSpace ℝ(Fin 4) has fixed operator-norm
constants. This affine/Euclidean norm adapter is still a separate
mechanical task; no claim it is compiled here. The cutoff margin
hypothesis corresponds to the explicitly larger box chosen in Limits
§4. For a half-space or separated region use larger boxes and finite
partitions respecting the positive support margins as in the source;
this geometric selection is not implemented. Uniform jets imply
the standard finite-order test topology convergence with common
compact support, but the full owner functional/typed test adapter
remains separate.

The actual contact-completed physical coefficient, product estimate
and compact-limit maps must still be constructed/identified with
the written physical estimates (Limits 1/8, Products etc.). No
claim of arbitrary Schwartz convergence of the raw finite family:
Partition.lean supplies extension of the **actual selected compact
limit** under its uniform local jet bound in the justified order,
not uniform all-translate prelimit control. TimeOrdered separated
tests cannot uniquely determine diagonal contact terms. No end-to-end
Step16 theorem or theorem of N=1 SYM is claimed.

## Replay and locks

Lean 4.32.0; Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
Root's targeted AddCircleMulti build is successful. From
issue1655-review/flat-assembled (existing LatticeWeight.olean):

    export PATH=$LEAN_432_BIN:$PATH
    set -o pipefail
    lake env bash -c 'cd ../step16-prep/joint; export LEAN_PATH="$PWD:$LEAN_PATH"; lean -o FourierCoefficients.olean FourierCoefficients.lean'
    lake env bash -c 'cd ../step16-prep/joint; export LEAN_PATH="$PWD:$LEAN_PATH"; lean TorusReconstruction.lean' | tee ../step16-prep/joint/torusreconstruction.log

Both runs EXIT0. TorusReconstruction.lean 546 lines, 19 printed
axiom audits all exactly propext, Classical.choice, Quot.sound.
No warnings, sorry, admit, unsafe, or new axiom. Source SHA256
16be215c08e87401427dd57634ba7ffc6faca78b951efdf6dd33a5006df201c6;
log SHA256
d9d01787de3155ed8a2475aff8ce3eb49af3758019151d63e3b962fecab8d07e.
Prior LatticeWeight.lean, Partition.lean and FourierCoefficients.lean
remain unchanged. CheckTorus*.lean and CheckFourier*.lean are
exploratory scratch API checks, not part of the deliverable.
