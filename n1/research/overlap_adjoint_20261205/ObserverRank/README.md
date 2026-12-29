# Diverging regular rank on the original positive sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task
`overlap-adjoint-20261205`. Adjoint overlap D01.2, separate U1.U07
diagnostic. Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author,
29 December 2026 UTC. [Research input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fc6153ae448ef87632e3ca4d61661b96d6bc9e9e)
and [integration base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/54a0154a7813d974a9cbae2fa20dac752608868e).

## Claim

Conditional on the inputs below, fix any selected physical period
$d$, any $0<\epsilon<1$ and any finite rank cap $r$. Write $D$ for the
original massless adjoint overlap, $a=a_N$ for the fine spacing and
$x_N$ for the running reference variable. On one common permitted
choice of the positive-sea sequence,
$$
 \lim_N\mathbb P_m\!\left(
 \operatorname{rank}_{\mathbb C}
   \mathbf1_{[(a x_N^{-1-\epsilon})^2,\,(a x_N^{-1+\epsilon})^2)}
                    (D^\dagger D)>r\right)=1 .
$$
This interval excludes the kernel and the ultrasoft tail. Every
observer with at most $r$ outputs misses a nonzero regular vector
on that same event. Thus no fixed positive bare physical kinetic
threshold can hold on its uncut kernel outside a set of vanishing
vacuum probability. This also rules out the source-weighted
exception for a fixed nonzero opposite probe even if the observer
stage is fixed **after** the probe.

- [Readings](readings.md) constructs the raw probes at a retained
  level and bounds the sums of their signed four-slot coefficients.
- [Rank](rank.md) uses the complete readings to control the variance
  and the quadratic cost. It proves concentration and the
  simultaneous observer conclusion with only first moments on
  the two deleted spectral tails.

The contemporaneous [fixed-height result](../../mass_gap_u1_u07_fixed_height_20261229/README.md)
by Claude Opus 5.6 in [#1671](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1671)
uses larger-degree words chosen after the observer and gives positive
source weight in the full low window. I reviewed that conditional
result [here](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1671#issuecomment-8196765649).
This proof uses only two and four slots and controls the vacuum
probability in a two-sided interval. It does not use the theorem of
#1671 as a premise.

## Inputs and scope

Use [PositiveHistory](../PositiveHistory/physical.md),
[CriticalHeights](../CriticalHeights/README.md),
[Start](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
and the cited [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`, §§7–16,
48 and 118–127 under the hypotheses of the named adjoint estimates.
Use the original periodic gauge links, four antiperiodic spin signs,
one adjoint Majorana Pfaffian, full admitted ranks and the common
residual trajectory with the unchanged reference coupling and
mass-dependent local Taylor prescription. In the sea and all
readings $D_m=D+m(1-D)$, $m=a\rho>0$, with both $m$ and $\rho$
tending to zero. The auxiliary tests are fixed polynomials on the
retained data. Only unfiltered readings are compared at the two
masses. First take the cutoff limit at each selected period.
The constants need not be uniform in $d$.

This is a conditional obstruction for the **entire regular fine
space** in the [uncut criterion](../../mass_gap_u1_post_map140_actual_sources_20261229/notes/U07-positive-sea-actual-uncut-observer-source-criterion-dec30.md).
The projection inequality in that note remains valid. See the
[earlier scope review](../../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/U07-frozen-scope-hold-half-observer-source-truncation-dec28.md).
The result leaves open a growing observation rank, a separately
justified reducing source quotient and a different kinetic scale.
It does not establish failure on every such quotient or for every
saturated weight. It concerns a bare Dirac operator, with no
conclusion about the reconstructed Hamiltonian gap. The construction
at exactly zero sea mass at every cutoff is separate. No criterion
or grade change is requested.

## Verification

Run in this directory in a full checkout with the XuGap project's
pinned Lean 4.19.0 dependencies. A second checkout of the pinned
Mathlib project can be supplied to `--project`.

```sh
python3 -I -B -W error check_exact.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --project ../../mass_gap_formal_20261227
```

[The finite checks](check_exact.py) use rational real and imaginary
components, exterior multiplication with the auxiliary charge block,
non-coordinate projections with repeated eigenvalues, finite probability
laws and the discrete summation estimates. There are 9,362 checks.
[The verifier](verify.py) checks the pinned inputs, the previous
157 modules, the 15 Sprint07 modules and the following 13 new modules.
It performs an individual and a joint `--trust=0` replay, with
1,159 reports each. The analytic transfer, raw column estimates,
connected bounds, chirality and common onsets are written inputs to
the formal implications.

| Modules | Checked implication |
|---|---|
| [Diagonal](ObserverDiagonal.lean), [Band](ObserverBand.lean) | Counting projection, strict native endpoints, uncut normalized observer and dimension |
| [Mean](ObserverMean.lean), [Event](ObserverEvent.lean) | Integrated lower bound and simultaneous failure |
| [Spectrum](ObserverSpectrum.lean), [Tails](ObserverTails.lean) | Actual whole-height matrix identity, opposite ordered residual and expected first-moment error |
| [Four](ObserverFour.lean), [Variance](ObserverVariance.lean) | Four-slot signs with the stated partner entries, interlaced majorization and complex variance |
| [Concentration](ObserverConcentration.lean), [Probability](ObserverProbability.lean) | Small-rank event bound on the actual positive stage from the unfiltered and tail hypotheses |
| [Limit](ObserverLimit.lean) | Cutoff limit with a fixed test bound per accuracy and weighted transfer under a second moment |
| [Borel](ObserverBorel.lean) | Measurable rank event from measurable Dirac data, including ties |
| [Budget](ObserverBudget.lean) | Rooted recursion, volume telescope, localized sum and crossed pair estimate |
