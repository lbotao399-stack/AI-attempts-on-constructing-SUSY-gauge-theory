# Independent scope review of the regulated Ward functional

**24 November 2026. Map version 1.0.0; milestone E06.**

The review compares `regulated_ward_functional.md` with the three unchanged
acceptance conditions in `n1/milestones/ledger.json`. It also checks the
source factorization and first link derivative against
`gluino_source_mass_endpoint.md`, `fermion_refinement.md`, and
`supercurrent_link_variation.md` at assessed main
`a0807675f124c27be485c4fbb7f84976ba4956c5`.

## Acceptance findings

1. **Full physical variation.** Equations (4)–(6) define an odd source
   derivation using the full untwisted spinor parameter. Its gauge tangent
   is an averaged insertion of the full physical gluino. The factors
   `g` and `1/g` follow from the actual gauge and fermion normalizations.
   The derivation is an exact identity on the existing smooth smeared
   physical source algebra; it does not presuppose an infinite-dimensional
   Berezin measure or a finite-spacing supersymmetry algebra.
2. **Complete differentiated source functional.** The pairing definition
   in Section 1 retains the full conditional fine covariance. Equation
   (13) includes every tangent–spectator contraction. Equations (8)–(12)
   differentiate the moving bundle identification, averaging map, source
   rows, conditional means, and contractions. Equations (14)–(15) retain
   the scalar-mass term before taking the massless limit. Equations
   (16), (18), and (19) account for the admissibility boundary through
   the explicitly supported collar.
3. **One exact defect.** Equation (17) follows by differentiating the
   full scalar source coefficient in the Haar integral and adding the
   ordered fermion translation identity. All odd insertions occur in
   the stated left order. Equations (20)–(21) fix the fine-weight
   derivative in the original heat prescription. The defect is
   explicitly retained; no vanishing or renormalized limit is used.

## Checks that could have invalidated closure

- The first draft copied the two negative signs of an even variation
  with an odd supersymmetry parameter into an odd derivation with a
  commuting parameter. Independent review rejected that normalization.
  Moving the odd parameter to the left gives the corrected gauge
  variation `+g lambda^T C gamma xi` and fermion variation
  `-gamma(F) xi/g`. The two mixed action variations now have opposite
  coefficients, and the full cubic gluino term vanishes by the
  four-dimensional Clifford identity. The corrected proof and the
  separate continuum-sign replay establish this explicitly.
- Replacing the physical gluino in the link tangent by its site mean
  would omit the second line of (13). That replacement is not made.
- A trace-zero frame connection does not eliminate the derivative of
  a fermion-dependent odd coefficient. The complete horizontal
  derivative of that coefficient is retained in (12) and (17).
- The positive-mass action insertion has both Dirac and mass terms.
  The mass term is removed only after the unnormalized source
  coefficients are bounded uniformly down to zero mass at fixed
  cutoff.
- The derivative of the proper-time subtraction contains the
  gauge-dependent fourth heat coefficient. The other massive
  subtraction coefficients are constant under link differentiation.
  The signs in (20) agree with the original negative one-quarter heat
  integral defining the Majorana weight.
- At a zero of the physical vacuum Pfaffian, the identity uses the
  gapped inverse and finite source minors. It never divides by that
  Pfaffian. The fixed-cutoff compactness and differentiated heat
  estimates inherited from main apply to any prescribed finite
  smooth source list. The strictly positive integrated vacuum
  denominator is the existing finite-cutoff theorem.
- The collar vanishes before every varied-link admissibility boundary.
  There is no additional boundary on a Dirac-kernel stratum.

The exact rational replay was run independently of the proof author.
It passed 80 complete source factorizations, 80 differentiated source
identities, 320 fermion translations, and five frame-transport checks.
It also detects errors when the conditional covariance, mass term, or
odd coefficient derivative is omitted. These finite checks establish
their executed exterior identities only; the analytic justification
uses the stated inherited gap, heat, and compactness results.

The additional continuum-sign replay checks 40 independent second
derivatives of the gauge potential, all 256 Clifford tensor entries,
and all 880 cubic coefficients for the full adjoint Majorana field and
the four parameter entries. It rejects the initial incorrect relative
sign. The same odd-parameter convention is corrected in
`supercurrent_channels.md` Section 7; its algebraic-square translation
sign changes, while its zero-expectation conclusion and the earlier
credited E02–E05 results are unaffected.

## Route decision and exclusions

**E06 closes separately for `native_original` and `native_corners`.**
The pointwise fermion construction is common. Each application uses
its own differentiable gauge action and its own normalized gauge
integral. No equivalence of the two measures is inferred.

The result gives no E07 or E08 completion, no continuum current
conservation, no contact-renormalization theorem, and no supercharge
operator algebra. The constants controlling the massless passage are
fixed-cutoff constants. Extending them to physically rescaled source
families remains a separate analytic problem.

This is an internal mathematical scope review, not external refereeing
or a machine-checked proof.
