# Finite-energy conditional moment bound and ordered CAR contact (Lean 4.32)

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap route, bounded U05 support; no milestone grade change. Human operator Guo Shaoyang (guoshaoyang-pku); OpenAI Dot, independent mathematical follow-up and Lean proof. Input main e28bceec446c1a0fc3b8cf95b91fe0d1946b949c. Supplements the raw-link finite-energy argument, not the separate profile package integrated in #1805.

## Source and claim

The actual normalized nonnegative raw marginal is the one in [DENOMINATOR §3, lines 122–139](../mass_gap_charged_comparison_and_connected_expansion_20261229/Regular/DENOMINATOR.md#L122-L139), blob 027cc2a2de14995816a1ce2aa32c0ba7a1bafabf. The last-output link density [Density (3), lines 110–142](../overlap_adjoint_20261205/overlap_mixed_density_dec25.md#L110-L142) (blob d9614d156fe8705e2ec60d5159c7d216ebeb1789) is conditional product Haar with each normalized density between exp(−2θ) and exp(2θ). [Small 97–106](../overlap_adjoint_20261205/overlap_division_small_dec24.md#L97-L106), blob f96d956f87a57a263ab083e8f49b8460e0f8896c, supplies the empty substitution and nonnegative tag-averaged marginal. [Buffer 77–86](../overlap_adjoint_20261205/overlap_gram_buffer_dec25.md#L77-L86), blob 14c4ebce9b5a33ac1f97f09c6948b71512718cbf, supplies exact unused-bond integration. The fitted band is [Trajectory 117–139, 229–238](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md#L117-L139), blob 861e6c03a5bd8857304e336f339076d1115f7b58. At fixed retained level s, the last step from s+1 to s has θ≤Θ_s=2κ_block x_{s+1}. Constants are fixed in s, not uniform as s→∞.

Fix a finite reference buffer F of bonds. Choose M predetermined pairwise link-disjoint unit plaquettes P_j avoiding F. On the selected even torus there are at least (n/2)^4−|F| from spacing-two packing (take a nonnegative count). Each has positive Haar fraction η_s for chord(U_P)≥τ_s/2, with τ_s/2<2, because an ordered product of independent Haar group elements is Haar. For arbitrary integer n≥2, floor(n/2)^4≥n^4/81, not n^4/16; selected periods are even.

Let X count the bad plaquettes and q=e^(−8Θ_s)η_s>0. Let G contain exactly the bonds outside the union of chosen plaquettes, including all of F. Expose plaquette blocks sequentially, G_j=G plus the first j blocks. The actual conditional density lower bound for a four-bond block gives P(B_j=1 | all complementary raw bonds)≥q, where B_j is its badness indicator. The tower property gives P(B_j=1 | G_{j−1})≥q. For t≥0:

    E[exp(−t B_j)|G_{j−1}] ≤ 1−q+q exp(−t)
    E[exp(−t X)|G] ≤ (1−q+q exp(−t))^M.

The second line iterates the first by multiplying by the nonnegative previous factor. With t=log 2, Markov gives

    P(X≤qM/2 | G) ≤ 2^(qM/2)(1−q/2)^M ≤ exp(−qM/8).

Here log 2<3/4 since exp(3/4)>1+3/4+(3/4)^2/2>2. Similarly P(X=0|G)≤(1−q)^M. These remain valid conditional on any G-measurable positive-probability event, including any fixed reference-buffer condition. No independence under the marginal law or tagwise positivity is asserted. Uniform in volume and depth at fixed fitted level; no exchange of cutoff and volume or identification of bad-plaquette count with polymer count.

Thus a locally good reference buffer cannot by itself rescue a globally unrepaired weak cap. Still unpaid: genuine weighted reference Green and complementary neutral trace bounds on a positive-mass raw exterior set, and the tag-averaged charged numerator comparison in the *same physical normalization*. This is an obstruction and bounded supporting result, not a mass-gap proof.

## Formal and finite checks

[FiniteMoment432.lean](FiniteMoment432.lean) proves the scalar recurrence underlying the second moment inequality and exact 2×2 ordered-contact correction. The probabilistic tower and Markov steps above are mathematical, not claimed formalized in the module. For transition matrices A_ij=y_i^T M x_j, B_ij=y_i^T(I−M)x_j, ordered CAR reading B11 B22+B12 A21 differs from det(B) by B12(A21+B21). Algebra lemma only; not a new all-scale determinant theorem. [exact-check.py](exact-check.py) independently evaluates the two-mode Fock action exactly, gives −51/100, and checks the conditional moment bound in a synthetic finite mixture, 24/24. No assertion these finite examples are the interacting gauge measure.

Actual isolated remote compilation: Lean v4.32.0 compiler 8c9756b28d64dab099da31a4c09229a9e6a2ef35, pre-existing Mathlib binary cache, exit 0; dependency fingerprints in [COMPILE.txt](COMPILE.txt). This is not a full repository migration from historical 4.19 or a claim that other mathematical packets compiled. Reproduce with matching Lean and Mathlib libraries on LEAN_PATH:

    lean --version
    lean -o FiniteMoment432.olean FiniteMoment432.lean
    python3 -I -B exact-check.py
