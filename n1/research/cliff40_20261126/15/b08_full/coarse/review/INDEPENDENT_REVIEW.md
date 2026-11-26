# Independent AI review: complete coarse transport and physical noise masks

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_physical_slope`.
Author of the reviewed component: `/root/b08_coarse_integral`.
I authored the separate reference-signal-window component; I did not
author this coarse-transport proof or its verifier.

**Disposition: accepted at the stated scope.** The reviewed result is
the actual October-kernel transport comparison under its retained
branch hypotheses, and the all-depth fully saturated physical
noise-mask factorization. It does not establish the interacting Ward
determinant, a physical mass slope, a generated-history domain, B08
completion, or a score change.

## Analytic review

I read the complete [proof](../full_coarse_transport.md), its verifier,
the original `Block.lean` and the relevant `Patch.lean` definitions,
the preceding local-support and Gaussian-saturation inputs, and the
recorded source identities.
I also checked `MatrixGroup.lean`: its general chord is the normalized
Hilbert–Schmidt chord. In the fundamental SU(2) representation used
here it equals the operator-norm chord, since
`(U-I)^dagger(U-I)=2 price(U) I`; the stated radius convention is valid.

1. **Actual tags and locality.** The joint likelihood factorizes in
   the declared sampling order: site tags first, then conditionally
   independent bond tags. Identical frame patches have identical
   laws and frames; on the minimizing branch this uses the retained
   `Branches.frame_unique` hypothesis. A common tag is therefore
   available outside the affected support. The original right-Haar
   substitution is `W_e=v_e prediction(V,t)_e`, so common noises give
   both exact marginals and identical output links outside that
   support. The local count is the preceding complete support bound,
   not an assumed Lipschitz property of the branch selector.

2. **Complete oscillations and marks.** Telescoping over the affected
   output links proves the Banach-valued comparison. The relative
   logarithmic estimate is correctly restricted to a strictly
   positive weight with its actual finite oscillation budget.
   The theorem compares a common bounded measurable downstream
   function. If a repair also changes its incoming fermion/source
   factor, the final text explicitly keeps the additional term
   `T_V(F_V-F_tilde)` with every changing row and contact; the
   kernel-only oscillation estimate does not price that term.
   For the normalized first coupling mark, the two-copy covariance
   identity and `E|h-h'|<=1` for `0<=h<=2` give precisely
   `penalty/2`; the normalization score is present. The outside-link
   derivative of the coupled difference is a four-term mixed
   oscillation, which proves the displayed double sum. The fixed
   kernel choices are explicitly retained. The statements do not
   supply their own unsaturated interacting-source oscillations.

3. **All higher marks.** On the disk of radius
   `1/(4 penalty n)`, centering the total price by the number of links
   bounds its absolute value by `n`. The numerator is at most
   `exp(1/4)<4/3`, and the normalized denominator is at least
   `2-exp(1/4)>2/3`. The total variation bound two and Cauchy's formula
   therefore give the written `2 j! (4 penalty n)^j` bound, including
   the normalized score contractions. The proof correctly identifies
   its finite-volume cost. The same argument with a specified bad
   event in the numerator preserves its factor `p^s` in every mark.

4. **Complete saturation.** The last auxiliary Majorana integral is
   an exact Berezin translation. The original scalar `3^(-6 V_c)`
   cancels `3^(6 V_c)` from the full integral. Repeating this in
   descending order needs no inverse and keeps singular strata and
   every original source coefficient. With the original fine fields
   fixed, the resulting insertion has no auxiliary gauge dependence.
   This does not make the conditional effective density obtained
   after fine-gauge integration constant; the final text states that
   distinction explicitly.

5. **Every mask and the physical ratio.** The Haar-translated noise
   law and every radial threshold are independent of the input and
   the full tag. The exact mask probability can therefore be
   integrated in descending coarse order, producing the displayed
   product of Bernoulli factors times the entire original source
   polynomial. Signed fine weights and mass insertions do not affect
   this algebra. Both raw Ward determinants acquire the square of
   the same positive finite-coupling scalar. Its complete derivatives
   cancel from their ratio. The proof correctly keeps the original
   output coordinate when using the fixed-output direction and does
   not identify it with a coordinate extracted from a restricted
   effective density.

6. **Ward variation and branch surfaces.** I requested clarification
   that radial smoothing alone does not smooth a selected frame.
   The final argument uses the weak derivative of the entire tagged
   mask-weighted block, paired against a smooth fine-field test
   function. Its integrated factor is constant in those fine fields.
   Thus all branch jumps and moving-boundary terms are retained in
   one well-defined weak derivative; no product of separately
   undefined distributional derivatives is asserted. This is the
   proper scope of the cancellation.

7. **Tail and repair admission.** The cap bound
   `cap(r/2)>=r^3/(16 pi)`, the exact constants at `r=1/8928`, the
   logarithmic bare-coupling substitution, and the bound
   `(1+1/(3n))^n<3/2` all have the stated signs and normalizations.
   The repaired positive-envelope inequality remains conditional
   on that envelope and the other repair hypotheses. It supplies no
   probability estimate for a fine-field curvature event.

The source `Branches` hypotheses and fixed `KernelChoices` are
retained assumptions of the original kernel theorem. This review
does not establish their admission on every generated history.
The common physical partition cancellation introduces no separate
quantitative partition lower-bound prerequisite for the Ward ratio.
The original fixed-bare prescription and its fixed-output variant
remain distinct.

## Independent replay and verification limits

I independently executed the authored verifier with `--check` and
obtained exit zero and **184963 exact checks**. I read its entire
implementation, including the noncommutative quaternion tag/noise
fixture, the complete twelve-source polynomial and its mass marks,
the original Gaussian scalar negative control, and the normalized
coupling-score and raw-ratio identities. The eight Git source blobs
and the separately identified issue-comment snapshot match their
declared hashes.

The first replays preceded the final prose-only clarifications of
the pointwise fine-field scope and the common-function hypothesis.
I read those deltas and reran the final certificate from the final
proof bytes; the verifier code and source registry were unchanged.
Exact hashes and commands are in the
[review receipt](review_receipt.json).

The finite quaternion and Grassmann fixtures are auxiliary algebra
checks. They are not a numerical evaluation of the full interacting
Wilson lattice. The continuous-Haar, all-depth, weak-derivative and
analytic-jet arguments are the written proof reviewed above. This is
an internal AI review, not external human refereeing or formal
proof-assistant verification. **B08 is open; Wilson score 40.**
