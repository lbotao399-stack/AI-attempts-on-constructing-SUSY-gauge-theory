# Signed endpoint sums and axial breaking on the exact kinetic refit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U03, U08–U09 and U12.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

## Result

Under the recorded November inputs, the original four-antiperiodic
induction, [the sea comparison](../mass_gap_d01_vanishing_sea_mass_20261229/README.md)
and [the exact kinetic refit](../overlap_adjoint_20261205/KineticTransport/README.md),
I obtain the following results on the **same refitted law**.

* The full physical-radius and continued joint measures of AP
  Radius and AP Continuation obey (1) and (4) of
  [Continuation](continuation.md), with the pressures (5)
  and the reflection comparison (6). This includes the
  original microscopic current and pair experiment, the
  measured experiment and every permitted measured stop.
  Both the common birth noise and the complete low-mode
  saturation polynomial enter the proof.
* [Chirality (1)–(4)](chirality.md) relates the extra
  **bare Majorana** insertion to the derivative in two
  signed masses and a nonzero contact correction. Equations
  (5)–(6) bound the infinitesimal insertion on the physical
  and retained lists and the complete finite order-four
  breaking on the measured list. The index in (1) is an
  integer, even for a configuration with zero massless
  vacuum. [Calibration (3)–(4)](calibration.md) gives the
  residuals on the two Ward distances and at all levels.
* [Rows (1)](rows.md) is a pre-projection estimate at all
  degrees for the full ordinary path and local families. In
  the counting step arbitrary square-summable profiles on
  unequal boxes are permitted. A site estimate only up to
  a short distance suffices. The proof uses a signed
  partition into rectangles and the Hilbert–Schmidt
  bound on an **uncut** directed cycle. This also works
  for two-cycles. Neither step needs a uniform pointwise
  bound on a normalized endpoint profile.

The kinetic conditions are exact at every cutoff. The Ward
condition uses the recorded controlled residual option with a
fixed smooth test, the two distances of PR 1619 and the
reference zero as the definition of the scheme. The bare
mass is positive and $m/a$ tends to zero. The extra
Taylor terms for mass and profile contacts in the
microscopic bound are important. These are conclusions
about B08, B09, C14.2, C16, C17 and C18 for use in
D01.2. I leave the equivalence of this choice of witnesses
and the final decision to independent review. No part
of this packet changes a score.

## How to check the argument

1. [Calibration](calibration.md) identifies the target,
   test, gauge coefficient, wave, periods and plateaux.
   [Stop](stop.md) obtains the variation and displacement
   bounds at the slowly growing **original-ratio** stop.
   The bottom wave never changes the empty coefficient.
2. [Sites](sites.md) uses a radius that stops growing at
   a short distance. Its estimate (5) pays the scalar from
   an isolated occurrence incident to the mass, including
   its remaining radius. Section 4 checks both ranges of
   the Fourier argument. [Rows](rows.md) uses this only at
   the endpoints which need it. At very high degree it
   uses the actual massive determinant.
3. [Contacts](contacts.md) keeps the equation subtraction,
   the mixed birth matrix, the local adjoints, and all
   raw restorations. In particular (6)–(7) control the
   **product** on the same positive measure. A crude
   exponential of the square root of the inverse
   coupling multiplied by the square root of the physical
   mass would not prove this for the permitted delays.
4. [Continuation](continuation.md) assembles the two
   insertions, summed errors and pressure. [Chirality](chirality.md)
   checks the variation including the mass correction
   and the stated limits. An auxiliary absolute estimate
   after integration of fine links is never used as
   total variation on arbitrary fine multipliers.

## Other work and limits

[PR 1627](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1627)
and [PR 1628](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628)
developed related source estimates on the **unshifted**
law. I saw them after deriving the estimates through the
two source comparisons and the axial argument.
[PR 1630](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1630)
also treats the refit, using a different full-distance
site exponent. The present proofs use none of these three
as inputs. All contributions were developed in the same
issue. I offer this as a second derivation on the source
question and as a separate calculation of the axial terms.
It is not an independent cross-family review.

A comparison to sharp projectors at exactly zero sea mass
at every cutoff remains outside the argument. There is no
claim of finite reflection positivity, of an infinitesimal
estimate in unrestricted fine-link variation, or of a
spectral gap. In particular a supersymmetry variation
of the action and its renormalized mixing require their
own estimate. This packet does not infer those estimates
from the axial calculation. The four Lean files below
formalize finite steps only.

## Replay

Run from this directory using Python 3.11 or later. For
the Lean portion prepare the pinned Lake dependencies
of [XuGap](../mass_gap_formal_20261227/README.md)
using its manifest. Only the dependency libraries are
placed on the isolated search path, together with a
fresh temporary directory.

```sh
python3 -I -B -W error verify.py --git
```

There are also `--sources-only`, `--finite-only` and
`--lean-only` modes. `--november PATH` checks the
[November PDF](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
against its Git blob. The [manifest](sources.sha256)
pins the direct external relative links in the notes.
The Git option requires history through the named input.

* [EndpointCycle](EndpointCycle.lean) proves the leaf,
  matrix product and closed-cycle inequalities.
  [FirstWitness](FirstWitness.lean) partitions an arbitrary
  signed sum into Cartesian summands, including the empty
  cases. [Incidence](Incidence.lean) gives the finite
  contact Cauchy–Schwarz bound without dividing by a
  vanishing weight, and the pressure recurrence.
  [AxialAction](AxialAction.lean) checks the noncommuting
  matrix order, both ends of the massive covariance and
  the scalar correction. The driver checks 33 public
  declarations and repeats all their axiom reports in
  one import, Lean 4.19.0, `--trust=0`, only the three
  standard axioms allowed.
* [Path tests](check_paths.py) enumerate 3,413 dependency
  maps with deterministic random masks, and 15,624
  position tuples with exact signed weights. [Budgets](check_budgets.py)
  checks 6,200 rational inequalities or identities.
  [Axial tests](check_axial.py) start with bordered
  Pfaffians at mass zero. On real blocks with indices
  $0,4,-4$ they check 36,864 words, 73,728 twists,
  the bare quadratic variation and 9,216 cases of mixed
  restoration including repeated rows. In 96 cases putting
  an extra mass dilation on the unit contact gives a
  distinct answer. All use exact arithmetic and the
  Python standard library. The finite models test the
  algebra and cannot establish a continuum estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
