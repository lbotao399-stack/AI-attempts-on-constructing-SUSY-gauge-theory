# A common residual trajectory for adjoint overlap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

## Result

We propose the common-trajectory part of D01.2 for the
**fixed-bare-coupling prescription of #1611**. The coupling
runs with the cutoff. It is held fixed when turning on
the positive sea mass. This answers
[review §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1611#issuecomment-8188308947)
and [the question about the Ward weight](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1611#issuecomment-8188422649).
For a short route through the current problem read
[Mixing §§1–5](mixing.md), especially (4)–(7), then
[Incidences (3)](incidences.md).

Use the hypotheses of [Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md), in
particular the cited adjoint estimates, the
[selected uncut hierarchy](../overlap_adjoint_20261205/overlap_full_action_selection_dec26.md)
and the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
with the sections and conventions in those inputs.
This is conditional mathematical research. We use
one adjoint Majorana half-overlap with its original
orientation and full positive Berezin exponential,
compact SU(2) with the original collar, periodic
links, AP spin on each of the four equal sides,
trivial imposed center and zero angle.

Take the single profile of [Weight §§1–2](weight.md)
using the signs of #1619, the mass-independent
fit of [Trajectory](trajectory.md), and
$m=a\rho>0$ of Start (1) in **all** actual
coefficients and vacuum divisions. The two schedules
realize the same bare parameters. Retain the
specified subselections, take the cutoff limit
at fixed selected period, then the local
four-space limit. The following conclusions are
on those same cutoffs.

* The original kinetic readings and local Ward
  mass tend to their prescribed values. The
  determinant is regular on the required
  interval at both Ward distances. The full
  soft coefficient vanishes in physical
  units uniformly in the integration level.
* The AP source radius, continuation estimates,
  locality, summable remainders, pressure
  division, asymptotic positivity and limiting
  chiral identities hold together. The finite
  chiral identity includes the signed mass
  insertion.
* In the two equations and the six regulator
  parts the explicit mass change, including
  $cm\chi$ for $c=\sqrt{1-m}$, vanishes in
  the completed physical hierarchy. The same
  is true of the extra one-field subtraction
  which a background mass can induce in an
  equation. All **original** row singletons
  can therefore be used. This includes products
  with coincident arguments, the measured
  incidence convention, the rough plaquette
  split and either shrinking clover.
* The limiting distributions and their
  calibrated identities are the same. Thus
  [Sharp (2),(5)](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md) supplies the
  comparison on a sequence having those
  limits, with every spectral height and
  its original assignment convention.

This is a new realization by **controlled
residuals** in the sense of B08.3 part 1 and
B08.4 part 1. The two kinetic conditions on
this sequence are equalities in the limit.
The [other option in #1619](../overlap_adjoint_20261205/KineticTransport/README.md)
refits the gauge coefficient to make them
exact at finite cutoff. We use its weight
construction here and do **not** combine
expectations on those two gauge laws.
The original parabolic Ward weight keeps
its old domain. An exact Ward zero on the
positive interval and the interior sharp
comparison at identically zero mass are
outside this claim. D01.2 needs independent
scope review under the existing criterion.
No grade change or XuGap credit.

## Proof guide

| Record | Calculation on the actual sequence |
|---|---|
| B08.1–B08.5, C16 | [Weight](weight.md) and [Trajectory §§1–2](trajectory.md) give the specific test, determinant disk, three readings, local output and target choices. |
| C14.2 | [Probes](probes.md) treats a scalar created by one site. [Paths](paths.md) uses a short-distance estimate only on isolated sites. [Continuation §§1–3](continuations.md) sums all degrees and retains the noise and incidences. |
| C17, C18 | [Continuation §4](continuations.md) sums the added remainders. [Trajectory §3](trajectory.md) divides after extracting the numerical exponent at every stop. |
| B09 | [Chirality](chirality.md) includes the anomaly, the derivative estimate, both physical mass tests and the reflection comparison. |
| E07.2, E08.2 | [Products](products.md) treats the mass series with external operators. [Mixing](mixing.md) resolves the last possible odd counterterm. [Measurements](measured.md) retains assignment variations. [Incidences](incidences.md) gives the force and both remainders. |
| D01.2, D02.2, D04.2 and downstream D and E records | [Limits](limits.md) specifies the common subsequence, the saturation polynomial, the separate finite identities and the uses of the limiting hierarchy. |

In particular the mixed local jets in the
microscopic prescription are evaluated on
the **full** source list with mass. The
physical operators in the sharp experiment
are the deterministic **delayed** operators
of [Selection §1](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md). Only
the unfiltered limits are identified.
This distinction also applies to single
physical fields of higher dimension as
explained in Incidences §2. An estimate
on the difference of two individual raw
power divergences is not presumed.

## Replay

In this directory, with the pinned Lean
4.19.0 libraries of
[the project](../mass_gap_formal_20261227/lakefile.toml)
available, run

~~~sh
python3 -I -B -W error verify.py
~~~

`--sources-only` checks the cited Git blobs, links
and the Lean source lists. `--finite-only` adds
the three exact Python checks, using just the
standard library. `--lean-only` runs the Lean part
after checking the sources. The Lean build
uses a fresh directory with trust zero,
repeating all 83 public reports from a joint
import. Only the standard axioms in the
project policy are admitted.

* `Margin` checks the complex determinant and
  quotient margins. `Spurion` checks both
  orders of the unequal-mass resolvent with
  a unit contact. `Equations` and `Residual`
  check (1) of Mixing and (3) of Incidences.
* `Separation` checks the argument with the
  Hermitian part on all 24 reference tests.
  `Convolution` checks the summation of
  induced readings. `Filtration` checks the
  cutoff for local terms and the tail
  arithmetic. `Witness` treats the directed
  cycle loss and endpoint powers. `Charge`
  treats the signed selection rule and
  scalar cancellation. `Plateau` proves
  the small-exponent limit.
* `check_source.py` compares direct skew
  minors and occupied mass multiplication
  with both free factors, including exact
  differentiation, saturation and a
  deliberately excluded index-two control.
  `check_response.py` includes both linear
  corrections in field order. `check_bounds.py`
  checks unequal pointer costs, weight tails,
  noncommuting placements and Ward margins.

These are finite tests and formal lemmas.
The multiscale arguments and the application
of the cited inputs are in the mathematical
notes. The checks do not certify those
arguments or resolve their scope.
