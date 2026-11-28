# Distinct review: original electric and magnetic derivative Gram

**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/tuning_analysis`.  
**Author reviewed:** ChatGPT, GPT-6 Astra Pro, `/root/independent_science`.  
**Human operator:** Li Botao.  
**Date:** 28 November 2026 UTC; 27 November 2026 America/Los_Angeles.  
**Input:** `1720a3f3f4ee8fa7eec212b41b415f98b860664a`, Issue 149, task `cliff40-15`, PR 166.  
**Reviewed proof:** `original_electric_magnetic_derivative_gram.md`.  
**Reviewed SHA-256:** `40cd6094a9209c2efcd1a7aa4acc14cb7e3c4cf7cf63375d5a034338100bb5df`.

## Decision and independence

**Accept the stated finite-parameter source theorem, including equations
(22a)–(22b), (24a) and (27a). No tuning completion or score increase is
established.** The reviewed real derivative Gram is strictly positive
definite for the complete original electric and magnetic currents.
Every nonzero real combination also has the strict self-Wronskian stated
in (22b). The original mixed electric/full-current response can still
vanish.

The final contribution disclosure and primary-count paragraph were
reviewed after the mathematical extensions. They preserve the reviewed
claims and correctly distinguish author checks, provenance and reviewer
replays. The independent verifier was rerun on this final proof hash.

I did not author this candidate. My earlier work on reference massive
endpoints and normalized-shape certificates is not an input to this
proof and is not being independently reviewed here. I independently
recomputed the magnetic clover and adjoint matrices before reading the
candidate, then checked the complete written proof against its original
source-map, transfer, coherent-adjoint and spectral dependencies. The
review script does not import or execute the author's verifier.

## Complete physical calculation

1. **All four magnetic leaves.** Direct multiplication of all four
   ordered leaves in (9), with their inverses, gives precisely (10).
   In the original basis `T_j=-i sigma_j/2`, the resulting color row is
   
   \[
   \left(0,-\frac i2(z^2-z^{-2}),0\right).
   \]
   
   The other two magnetic planes vanish because each of their original
   leaves is the identity on this specific homogeneous family. This is
   an evaluation of the complete source.

2. **The full spatial inverse.** Computing the adjoint representation
   directly from the fundamental matrices gives
   
   \[
   \sum_{i=1}^{3}
   [\operatorname{Ad}(U_i)+\operatorname{Ad}(U_i)^{-1}]
   =\operatorname{diag}
   (z^2+z^{-2}+4,z^2+z^{-2}+2,4).
   \]
   
   The original full periodic operator applied to a spatially constant
   color row equals this complete three-color block at every site.
   Therefore its full inverse has exactly the summed matrix element
   (17), initially wherever the inverse exists and subsequently as a
   rational identity. Every nonzero momentum contribution cancels by
   the exact original spatial sums. This proof does not require any
   claim that all other inverse entries are regular at the new pole.

3. **Canonical normalization and both source orderings.** The source
   theorem's factor `(2 kappa)^(-1/2)` is exactly canceled by the
   conversion to the original canonical Majorana field. Thus the
   original annihilation ordering is `c F_kappa`, not a rescaled row.
   Its full left division is
   
   \[
   F_\kappa^{-1}cF_\kappa
   =2\kappa B^{-1}c-B^{-1}A^\dagger c^\dagger.
   \]
   
   The second term and the distinct original creation ordering both
   produce two fermions when acting on (12), and hence have zero vacuum
   pairing. Their coefficients have not been dropped. The remaining
   full contraction is
   
   \[
   2\kappa N^3
   \left[-\frac14(z^2-z^{-2})^2\right]
   \frac{\gamma_1\gamma_2}
   {1-\kappa(z^2+z^{-2}+2)},
   \]
   
   which is exactly (18). Both spatial sums explain `N^3`; the transfer
   normalizations cancel in the operator identity (13). The original
   canonical input spinor rows remain open, and
   `(gamma_1 gamma_2)^dagger(gamma_1 gamma_2)=I_4` proves that this
   complete output coefficient cannot annihilate those rows.

4. **Physical test and transfer-factor removal.** The curvature and
   creation coefficient transform in the same based adjoint frame,
   making their contracted section physical. It is a finite polynomial
   in the original links and their polynomial adjugates. Strictly
   positive Wilson character coefficients give its exact polynomial
   preimage under the complete convolution. The accepted bounded
   multiplication, injectivity, dense-range and smoothing argument
   removes the common marked-transfer factors; it never applies an
   inverse transfer power to a state. For the magnetic multiplication
   this yields (13) with the same order of all factors.

5. **Nonremovable pole.** At the root
   
   \[
   z^2+z^{-2}=6+2m,
   \qquad
   (z^2-z^{-2})^2=(4+2m)(8+2m)>0,
   \]
   
   the derivative of the denominator is
   `-2 kappa(z-z^(-3))`, which is nonzero because `z>1`.
   This holds throughout the original closed mass cap. The other
   entries of the full inverse cannot cancel this rational matrix
   element. The left side of (13), on the exact test preimage, is
   holomorphic on the punctured complex plane because its integration
   variables stay on the original compact real link space. The fixed
   direction-two links are real SU(2) links, so the inherited annular
   convolution bound is valid. Continuity makes the physical vector
   identity pointwise on the real link space; its restriction to the
   unit-circle family contradicts the pole by the one-variable identity
   theorem.

6. **Electric coefficient and stronger intertwining.** The accepted
   flat-family electric test vanishes identically. Thus every magnetic
   multiplication term and every other zero-order coefficient vanish
   on that test, while the original full electric derivative leaves
   the nonzero residue (8). A nonzero electric scalar coefficient
   cannot cancel this residue with a magnetic term. For pure magnetic
   combinations, the new witness above applies. Replacing commutation
   by (22a) only inserts the constant invertible full spinor matrix
   `exp(±E gamma_0)`. Its inverse preserves holomorphy and cannot remove
   the nonzero vector residue. The exclusion is valid for every finite
   `E>=0`, including zero.

## Thermal form, signs and separation domain

The two currents separately satisfy the original coherent Majorana
adjoint. Real scalar combinations preserve it. For each unequal-energy
pair, the reverse transition column is the reflected conjugate of the
forward column; their full spinor norms agree. The complete two thermal
orientations therefore produce `cosh[(N/2-t)E_j]`, and the negative
centered derivative produces exactly

\[
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_j\,\sinh[(N/2-t)E_j]>0.
\]

This verifies the sign, factor two, transfer power and original partition
in (20). Equal-energy terms have exactly zero centered derivative. Both
neighboring-time traces are covered by the imported spectral theorem
even at the stated boundary `t=4`; no zero-time contact or overlapping
mark is introduced. The admitted prescription `t=N/3`, `3|N`, `N>=12`
lies in the stated domain.

For distinct sources the reverse overlap is the conjugate overlap. Its
real part gives the real symmetric matrix (4). This is the correct scope;
there is no unproved positivity assertion for the derivative of the
original complex form on arbitrary complex source combinations.
Noncommutation supplies a nonzero unequal-energy matrix element for
each nonzero real combination, so (20) proves strict positive
definiteness and (22).

The complete spinor-weighted form
`Re< Phi,gamma_0 Phi >_t` has the negative `gamma_0` transition quadratic
form multiplying `sinh[(N/2-t)E_j]`. It is exactly the inherited `c_1`
spectral expression. The unweighted form is the inherited `c_2`
expression. The equality classification of their Wronskian therefore
applies to each real combination. Its exceptional cases would imply
one of the identities excluded in (22a), proving (22b).

Both original mixed readout signs in (24) match the imported complete
mixed spectral theorem. Expanding the same real quadratic form gives
(24a) exactly. At `tau_1=0`, substitution into the strict determinant
gives (25) and (26); in particular the magnetic derivative selfnorm is
strictly larger than the electric one. Under the expressly unproved
comparison (27), (24a) gives the quantitative margin (27a). The proof
does not infer (27) from derivative-Gram positivity.

## Novelty and acceptance boundary

I compared the candidate with the materialized, pinned physical
independence proof, full-current strictness proof, complete-current
spectral theorem, and electric mixed-response upper bound. Those inputs
prove static source independence and the full-current statement, and
bound a mixed determinant using an electric commutator trace. The new
nonflat magnetic witness supplies the additional exclusion required for
all nonzero real electric/magnetic combinations. This is a bounded
source-theoretic advance. The electric part is correctly identified as
an extension of the previous pole argument, not counted again as a new
proof of the existing full-current result.

I additionally inspected the original `physical_defect_gram.md` (Git blob
`b514eea78ffacb05182cb03a4b7942662cfb247e`) and
`full_ward_defect_adjoint.md` (Git blob
`fe4608211f6a5f446ec334451e326bb1cb7d63e3`), independently confirming
their blob hashes. They concern complete static and divergence-source
Grams and the integrated strip Ward identity. They do not assert the
new electric/magnetic noncommutation or strict derivative Gram. Their
explicit identity `<chi,gamma_0 chi>_t=c_1` also agrees with the spinor
thermal calculation used in (22b).

The common-zero equivalence in (28) is imported. Equations (25)–(26)
are necessary constraints on a common zero and are compatible with
such a zero. No actual root, original residual witness, common-zero
exclusion, fixed-running-coupling comparison, critical trajectory or
critical source is proved. The score change for this packet is exactly
zero, preserving `202/5`.

## Independent exact checks

Command executed from `next4045-tuning/`:

```sh
python3 -I -B review_electric_magnetic_gram.py --proof ../next4045-science/original_electric_magnetic_derivative_gram.md --output electric_magnetic_gram_review_checks.json
```

Result: **6 grouped scientific checks, 66 exact assertions, all passed**;
**1 separate provenance group**, covering all eight imported file
lengths, Git blob hashes and SHA-256 hashes, passed. The independent
calculations include complete finite periodic spatial row identities
at side lengths three and four and an exact complete two-state algebra
fixture solely for both-image spectral folding. These finite calculations
check the algebra identified above; neither fixture is used as a
replacement for the analytic original-model proof. No compact Wilson
integral was executed. These are reviewer checks and must not be added
to the author's primary scientific count.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/tuning_analysis`.
