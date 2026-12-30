# A local magnetic comparison and the limit away from contact

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
`overlap-adjoint-20261205` · B02 and C16–C17 · XuGap U03 and U14–U17
29 December 2026 UTC · Li Botao, operator · OpenAI Codex GPT-6 `/root`,
derivation, Lean and tests · independent scope review pending

**What can be dropped from the magnetic argument?** An upper bound for
the pair integrated over *all* positions is unnecessary for separated
observables. It is enough to compare **one** fixed separated pair with
the vacuum in both directions, together with control of the variation
of small translated pairs. Even the two comparisons can succeed on
different cofinal subsets of the selected stages.

This directory concerns the stationary magnetic calculation in the
SU(2) adjoint overlap route. The fine quantities are the massless
auxiliary periodic integrals, with their original seam, Pfaffian
denominator, ordered four-slot insertion, running masses and vacuum
compensation. The physical boxes are carried on the same indices.
The Ward and physical field estimates are still inputs.

## Results

* **Unconditional selection and alternative.** For every `Boxes S`
  and sequence of period indices, one can first thin the cutoff by a
  common strictly increasing sequence and then thin the periods.
  The same selection carries the uncut sector law and countably many
  local measures. Either **all** continuous separated products have
  finite limits, or for every proposed maximum size **one fixed pair**
  of smooth nonnegative periodic bumps of smaller radius diverges to
  positive infinity along the whole selection. In the finite case a
  single measure integrates all continuous tests supported away from
  periodic coincidence, with the same result after exchanging the two
  points. It is σ-finite, is finite on compact separated sets, and
  assigns zero mass to all periodic contacts.
  There is no assumed uniform bound on its mass as the separation
  shrinks. See [Choice](Choice.lean), [Alternative](Alternative.lean)
  and [Radon](Radon.lean).
* **Conditional identification of the limit.** Suppose original
  readings of sufficiently small, fixed translated mesh pairs have
  vanishing local differences on one finer nonempty filter. Suppose
  *one* nonnegative separated pair of positive profile mass has a
  finite upper bound there. This excludes the divergent branch. For
  every continuous signed periodic pair with separated closed supports,
  the limit on the entire selection equals a common real constant times
  its two physical profile masses. [Holding](Holding.lean) and
  [ProductLaw](ProductLaw.lean) use no supplied continuum kernel or
  center values. [Directions](Directions.lean) gives a sufficient
  integrated Ward error on the actual mass insertions. Both differentiated
  slots stay separated by [Clearance](Clearance.lean).
* **Conditional quantitative lower and upper bounds.** The explicit
  tests in [Openings](Openings.lean), [Return](Return.lean) and
  [Assembly](Assembly.lean) use one winding pair. They compare original
  unnormalized columns after a common chain, on subsets of a magnetic
  patch and its Haar translate. Only a relative log difference is
  needed. The admissible losses are signed integrated errors. All
  truncation orders, including zero, obey the prices used in these
  comparisons. [Admission](Admission.lean) and
  [Complete](Complete.lean) give a sufficient preselection rule with
  simultaneous success only for each finite initial set of periods.
* **Conditional continuum application.** The actual moving contact may
  be unbounded. It suffices that the Ward residual on that contact
  tends to zero, the chiral tests tend to zero and the other explicit
  comparison and shell conditions hold. [Neutral](Neutral.lean) identifies
  the real positive number with the common four-space scalar. Under
  the remaining continuum field hypotheses of the pinned `MeshGap`
  endpoint, [Gap](Gap.lean) then gives the single sector threshold,
  rank-one low-energy projection and joint support bound.

In particular, let $K=3^{p.j}$, $f_K$ and $g_K$ be the two unit probes,
$P_K$ the product of their physical masses and $Q$ the limiting
original reading. Under the assumptions of
`XuGap.MagneticGrid.Recovered.all_separated`,

$$
 0 < \frac{\text{forward price}}{P_K}
 \le \frac{Q}{P_K}=\xi
 \le \frac{\text{reverse cap}}{P_K},\qquad
 \lim_t \operatorname{normalizedMass}_t(f,g)
 =\xi\left(S.\mathrm{period}^4\int_{[0,1]^4} f\right)
      \left(S.\mathrm{period}^4\int_{[0,1]^4} g\right).
$$

The limit takes cutoffs first and physical periods second. The bounds
are uniform in these two indices at fixed admissible terminal data.
They can depend strongly on those terminal data. The lower bound for
the scalar does not give a numerical mass threshold.

## How to check the argument

| Question | Proof and exact Lean entry points |
|---|---|
| What is kept when removing contact windows? | [Separated measures and local translation](separated.md), [Locally](Locally.lean), [Escape](Escape.lean), [Signs](Signs.lean) |
| How are microscopic prices compared? | [Original columns](columns.md), [Coupling](Coupling.lean), [Matched](Matched.lean), [Control](Control.lean) |
| Which occurrence estimates are assumed? | [Stationary history](history.md), [Gram](Gram.lean), [Recovery](Recovery.lean), [Motion](Motion.lean), [Together](Together.lean) |
| Which stronger hypotheses also give an uncut limit? | [Often](Often.lean), [Observed](Observed.lean), [Fluctuation](Fluctuation.lean) |
| What is needed from the continuum theory? | [Residuals](Residuals.lean), [ScalarRead](ScalarRead.lean), [Gap](Gap.lean) |
| How is the proof checked? | [Pinned dependencies, commands and coverage](replay.md), [driver](verify.py), [output audit](audit_replay.py) |

The [entry module](Complete.lean) imports the entire local proof.
For orientation the exact dependencies are the imports at the head
of each file. All new public statements are in
`XuGap.MagneticGrid.Recovered`. The starting tree is
[d961b7995](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d961b79957032effab09e37f6815ff60fd41ccd7),
with the historical aggregate specified in [replay](replay.md).
The related Wilson and weak-kernel investigations in
[#1687](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1687) and
[#1700](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1700) are independent
of this proof.

[Exchange and linearity](periodic.md) records the separate written
argument for arbitrary separated field words on the small torus.
It specifies the source signs, A centering and descent to the A null
quotient. It addresses the periodic functional question on
[#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8203667000).

## What remains open

There is no proof here that the actual interacting renormalization
group supplies the primitive update, Gram, path, coefficient or
source bounds at all scales. A recovered tower and equality with
the generated coefficients must be exhibited on the actual history.
The original column comparisons and the small derivative residuals
on successful stages are substantive estimates. Neither follows from
the existence of a positive smoothing kernel. The divergent branch
of the alternative is not excluded unconditionally.

The common cutoff and scalar density of the two geometries alone
cannot identify the physical antiperiodic theory with the auxiliary
periodic reading. We retain the physical common-field, rotation,
periodic comparison and shell hypotheses, as well as the stated
continuum fields, stress, charge, locality, spectrum and finite-part
estimates in the final application. No construction of that interacting
sector or unconditional mass gap is claimed. This work changes no
rubric, assessment, completion record or milestone.
