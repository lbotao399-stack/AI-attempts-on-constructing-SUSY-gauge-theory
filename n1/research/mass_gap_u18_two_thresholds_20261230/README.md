# From a selected lattice sector to the original U18 terminal

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
[Statement task #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
`overlap-adjoint-20261205` · pure four-dimensional $\mathcal N=1$
$SU(2)$, adjoint overlap · U1.U18 · 30–31 December 2026 UTC.

Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
[Contract](SectorGap/Contract.lean) · [Application](SectorGap/Application.lean) ·
[Open estimates](closure.md) · [Verification](replay.md)

**Conditional research result.** The question is whether the selected
fields obtained by the lattice reconstruction can fill the original
[U18 application](../mass_gap_u18_actual_selected_E4_application_dec29/),
including the physical scalar, stress normalization and both odd shells.
The proposed proof is `SectorGap.conditional : SectorGap.Claim`.
It needs uniform estimates on the interacting law. Its Lean verification
status is recorded [separately](replay.md). No score change or scientific
acceptance is recorded here.

## Results of 31 December

The shortest family test in this revision is
[`conditional_of_ratios`](SectorGap/Application.lean).
It retains the cut $[C,2C]$ and obtains a common cutoff without an
energy growth estimate. It uses analytic control on a larger disk
and still requires the actual [selected programme](SectorGap/CorrectedWords.lean).
[`conditional_of_grouped`](SectorGap/Application.lean) uses the same
family with a different ordered prescription after selection.
[`conditional_of_jets`](SectorGap/Application.lean) first fixes the
ordinary scheme by a symmetric choice of classical representative.
[`conditional_of_mixed`](SectorGap/Application.lean) uses the
[mixed charge argument](mixed-square.md) to remove the independent
axial-square hypothesis from this selection.
[`conditional_of_dipoles`](SectorGap/Application.lean) further
replaces current spin and the half multiplet by [one real test
on 137 ordinary pairs](reflected-panel.md), including the case of
vanishing normalization columns.
[`conditional_of_pairs`](SectorGap/Application.lean) also derives
the stress Ward law for words of every length from [a cumulative
estimate on pairs](stress-pairs.md) and the retained hypotheses.
The additional tables are finite at each field weight.
The [input inventory](closure.md) lists the estimates still needed.

| Step | Result |
|---|---|
| Before selection | [Zero lists and simultaneous subtractions](zero-lists.md) replace a prescribed analytic normalization. [Two real ratios](ratio-windows.md) in each rational window characterize the bounded-deficit sign on the strip. |
| Other family tests | [Finite centered moments](disk-moments.md), [signed current averages](current-sign.md) and [calibrated finite readings](finite-currents.md) give alternatives with different analytic inputs. |
| Ordinary and ordered words | [Exact means and the quartic correction](quartic-order.md) give the full contact comparison through weight twelve. For [grouped derivative strings](grouped-derivatives.md), a single contact correction works at every weight. |
| Ordinary scheme | [The symmetric lift](jet-representatives.md) provides grouped support for every classical label. Both tori retain all ordinary correlations through weight eleven. The estimates at higher weights must be supplied on the chosen scheme. |
| Magnetic pair | [One signed moment list](short-moments.md) replaces the earlier separate absolute-error test with the same positive margin. |
| Selected Hilbert space | [Closed charge products](closed-products.md) identify the joint second domain. Every nonzero real spinor charge has just the vacuum line as its kernel, before applying a gap theorem. |
| Additional continuum call | [Inverse moments](inverse-moments.md) and [projected readings](projected-readings.md) give scalar and spectator tests on that same registry. |

For exact pins, commands, failed attempts and the distinction
between module compilation and kernel replay see [replay.md](replay.md).

## What the statement says

Choose a single family on the stated grids and supply the disk estimates.
For each good coupling and each cofinal choice from the energy argument,
supply the fitted programme, the compatible word and reconstruction
estimates and the tests of the exact mass-zero words. These are universal
obligations, described in [the inventory](closure.md). They do not provide
a continuum sector, a spectral gap or an instance of the U18 registry.

The conclusion keeps a common cutoff selection for almost every
retained coupling. Within a fitted programme the same lattice name,
calibration $b$ and strict margin $\delta$ work for every convergent
subselection. One decomposition of each limit gives a common conull set
of sectors. There the named scalar has real values
$\pm\sqrt{t}$, $t=b^2\xi\ge\delta>0$, each sign with probability one
half. The mixture has extra ground states. The positive gap is in
each retained sector. The theorem includes nonfreeness, disjointness
across signs, an odd excitation, the four real supercharges and
a physical projection on the entire Hilbert space.

## What changes at U18

| Earlier application input | Construction here |
|---|---|
| Actual selected field and charge registry | [Energy bands, point blocks, covariance and a dense sequence of compact words](registry.md) on the reconstructed Hilbert space |
| Tag quotient, scalar, $\kappa=2$, physical stress and two odd bounds | [The physical compact chart and original tagged source](tagged.md), including the adjacent chiral and plus slots |
| Same selected $P/A$ square and normalization | [One cofinal path](matching.md) with the literal magnetic integrals, volume factors, calibration and a sharp condition for each prescribed subtraction |
| Physical conclusion | [Closed projection, support and energy inequality](physical-sector.md) at the threshold returned by the original terminal |

`actualRNU18Terminal` is the source of the positive threshold in
`CheckedSector`. The [finite plaquette moments](plaquette-moments.md)
give the bounds for `actualRNU18TerminalFromSource` on every magnetic
geometry. Its cut agrees on **every** vector
with the first cut. An independent call to
`XuGap.MultipletChart.gap_from_continuum` is available with
[extra continuum measurements](continuum.md). Its spectator, comparison
and locality inputs remain open. This work does not replace the
[official target](../mass_gap_formal_20261227/COMPLETION.md) or supply
an unconditional lattice limit.

## Other reductions used in the proof

* [Finite plaquette moments](plaquette-moments.md) at zero gauge
  parameter give a subtraction with compensated vacuum in $[1,2]$.
  The residual sign test for the marked pair uses one additional
  absolute moment list to control cancellations. These moments
  leave the actual A contact terms and renormalization unchanged.
* [Four real sign tests per fixed periodic word](period-words.md)
  suffice for joint extraction and the passage from mesh shifts to
  translations. The two limits use different uniformity arguments.
  Neither a cutoff uniform over tests nor a derivative order uniform
  over periods is imposed on the input.
* [Comparisons of A and P words](paired-words.md) replace the three
  theory inputs for transfer. At each weight, $d$ calibrated columns
  in an $m$-dimensional label space give $m-d+4d$ errors for the
  field equations and derivatives. For the expansion at output
  dimension $d$, each test is a scalar inequality on $d+1$ rows
  that can mix the two laws. A maximum determinant argument
  recovers the common field with the same exponent and at most
  a factor $d+1$ in the two bounds.
* [Finite free samples](free-jets.md) replace the field-equation
  count on the interacting theory. The application derives them from
  [the all-weight proof in #2121](../mass_gap_u18_normalized_sector_20261230/FreeRank.lean).
  There is no additional free-rank premise.
* [A finite set of periods](matching.md) can cover the magnetic
  inequality at large cutoffs in each period subsequence. This
  permits arbitrarily late failures at each individual period.
  The original pointwise margin implies the new test.
* [Three time-axis readings](three-entries.md) at zero mass supply
  both the anomaly probe and the four running limits. These are
  the scalar–partner pair, the temporal current diagonal and one
  spatial diagonal. The charge identity supplies the missing mixed
  entry. [A general matrix](two-points.md) also suffices.
  The order-twelve expansion transfers the two-point values from
  the mixture to the sectors.
* Alternatively combine [one ordered pair](one-pair.md) with
  [two-point tests at four positions](two-points.md) or the
  [reflected scalar inequality](finite-price.md).
  The [Ward obstruction](ward-obstruction.md) separately excludes a
  Gaussian field theory without an additional collision estimate.
* [Mixed ranks](mixed-ranks.md) and the [energy grid](energy-grid.md)
  give tests before disintegration. [Phases](phases.md) and
  [supercharges](supercharges.md) explain the conclusions after it.
* [One-field growth at the vacuum](one-field.md) is sufficient
  for the strong locality part of the additional continuum theorem.
  It suffices to control moments at powers of two with a divergent
  series of weights. This allows a logarithmic factor in the base.
  Positive energy removes the estimate on arbitrary word vectors.
  [Cumulants](sector-cumulant.md) and [collisions](collision.md) give
  alternative sufficient tests and explain why testing a mixture
  alone could be misleading. They are outside the main implication.

## Provenance and scope

The construction uses the statement and lattice decomposition of
Hope7Happiness (operator) and Claude Opus 5.6 (author), the reconstruction
and leaf proofs, and the registered original applications at the
[identified Git objects](replay.md). Adaptations of earlier Lean
arguments are identified at their use sites. The new proof calls
the original client on the produced registry. No terminal theorem
from a neighbouring sector is imported as a proof of this sector's gap.

[#2057](../mass_gap_u19_physical_sector_20261230/) addresses the
conditional U19 target. We use its finite magnetic positivity,
parameter comparison and small-box lemmas. Its reduction theorem
is not a premise. The [separate sector tests](../mass_gap_u19_sector_four_point_20261230/)
also study reflected moments. Here the final argument uses the
measured source, a summed square error and the Ward obstruction.
The [normalized-sector proof](../mass_gap_u18_normalized_sector_20261230/)
from #2121, adopted in #2126, supplies the free inequality. Its sector
and gap theorems are not used. These neighbouring projects identify
OpenAI Codex GPT-6 as AI author. They are not independent reviews of
this work.

[REVIEW.md](REVIEW.md) is an earlier internal AI assessment of
the proposed statement and decomposition only. It predates the
[subsequent U19 decision](../mass_gap_h1_u1_progress_20261228/SCORE.md).
The recorded U1 diagnostic is 75.00/100, including U18 at 1/2.
A distinct scientific and implementation review of these additions
is pending. The official Xu score and the milestone ledger are unchanged.
