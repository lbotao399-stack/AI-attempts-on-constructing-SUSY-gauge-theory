# Regular rank under the complete retained source measure

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task `overlap-adjoint-20261205`, adjoint overlap D01.2 and
separate XuGap U1.U07 research. Li Botao, operator.
OpenAI Codex GPT-6 `/root`, AI author, 29 December 2026 UTC.
[Analytic input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b3e811d506027e6e3257625707ccb2967b703ea1).

## Conditional theorem

Fix a selected period $d$, a retained level $s$, a rank cap
$r$ and $0<\epsilon<1$. Put $a=a_N$, $x=x_N$ and use the
massless adjoint half-overlap $D$ on the **original** fine
space. On one common positive-sea sequence with the onsets
specified in [Transfer §2](transfer.md), set
$$
 E=\mathbf 1_{[(a x^{-1-\epsilon})^2,(a x^{-1+\epsilon})^2)}
                 (D^\dagger D).
$$
Write $\nu_{m,s}$ for the sum of the measures of **all** signed
complete subsets of the uncut output, including the empty one,
each divided by the same vacuum. Then
$$
 \boxed{\displaystyle \nu_{m,s}\{\operatorname{rank}E\le r\}\to0 .}
$$
This controls the full exterior variation before integration of
the finer links. It includes saturated outputs, all admitted index
sectors and arbitrary bounded multipliers on the same history.
Every observer with a fixed rank bound misses arbitrarily many
directions in this band outside vanishing source weight, even
if chosen after seeing the history and the source. For a word of
vanishing mass the error is additive. No convergence of a ratio
with that word as denominator is asserted.

The [vacuum argument](../overlap_adjoint_20261205/ObserverRank/README.md)
of #1692 and the [larger-degree test](../mass_gap_u1_u07_fixed_height_20261229/README.md)
of #1671 address earlier versions of this question. A vacuum
exception cannot just be discarded under a saturated word.
See [the exact cases](check_exact.py) for a finite example of
the distinction. The new proof has three steps.

1. [Conditioning](conditioning.md) eliminates the occupied rows
   by an exact Schur formula, including singular blocks. One
   honest mass derivative controls the inverse cost of the
   resulting covariance under its own complete weight.
2. [Moments](moments.md) changes the final evaluation of a common
   marked vector. It bounds the variance about the **ordinary**
   vacuum mean. There is no division by the occupied weight.
3. [Transfer](transfer.md) spends at most twice the number of
   occupied rows in output dimension. This recovers the original
   fine spectral tails from the conditional estimate. The same
   proof pays the stated physical contact costs by Hölder.

[Active](active.md) proves a second conclusion for a common
low-rank approximation that must preserve each fixed probe window
in absolute mean. This includes an original reducing projection
formed from a growing catalog of retained rows, with the strict
weak-source cut on whole heights. [Channels](channels.md) gives
a complementary finite two-band test for higher Pfaffian degrees.

## Inputs and limits of the conclusion

Use periodic $SU(2)$ links with the original collar and Wilson
law, trivial imposed center and angle zero, four antiperiodic
spin directions and one adjoint Majorana Pfaffian. Keep
$D_m=D+m(1-D)$, $m=a\rho>0$, $\rho=L^{-\lceil\sqrt u\rceil}$,
both masses tending to zero, with the same reference fit and
the mass-dependent Taylor prescription. Use
[Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md),
[PositiveHistory](../overlap_adjoint_20261205/PositiveHistory/physical.md),
[CriticalHeights](../overlap_adjoint_20261205/CriticalHeights/README.md),
the interior tests and step bounds of
[Readings](../overlap_adjoint_20261205/ObserverRank/readings.md)
and their named startup, index, integration, variation and trajectory
hypotheses. This includes the cited adjoint applications of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`,
§§7–16, 48 and 118–127. The proof uses shared conditional draws
and one denominator. Only uncut integrated readings are compared
to zero mass. Take the cutoff limit at each fixed period before
any volume limit.

Rank divergence is compatible with the growing
[halo](../mass_gap_u07_uniform_actual_halo_criterion_candidate_20261230/README.md)
and with the original [moving observer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e296de2a715956c6760d7696765ddb83e059ac10/n1/research/overlap_adjoint_20261205/MovingObserver/README.md)
of #1703. The latter is complementary work after the input pin.
This proof gives no sufficient growth rate, exclusion for a
quotient serving just one small roster, or bound on absolute
variation after individually marking every inverse line at
arbitrary degree. No exactly massless sharp comparison, unconditional
lattice construction, Hamiltonian gap or grade change is claimed.

## Replay

[Conclusion](Conclusion.lean) states the precise formal implication
`VacuumRank.complete_source_rank` for varying finite laws and
dimensions. [Condition](Condition.lean) proves the Schur rank,
null-row and Hermitian identities. [Compression](Compression.lean)
through [FiniteLaw](FiniteLaw.lean) remove the two output spaces
and integrate the bound. [WeightedLimit](WeightedLimit.lean)
combines the finite weights. The separate finite coefficient
lemmas are indexed in [Channels](channels.md). The physical moment,
Pfaffian and analytic inputs above are written arguments. The Lean
files do not formalize their derivation from the path integral.

Run from this directory with the sibling XuGap package's pinned
Lean dependencies built and the input commit available locally.

```sh
python3 -I -B -W error -u check_exact.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error -u verify.py --jobs 1 --out /workspace/scratch/vp-formal-1
```

Use a new directory for `--out` or omit that option. All three
commands passed. Exact rational complex arithmetic gave 3,701
checks in 37 groups. The isolated Lean 4.19.0 build
(`6caaee842e94`, `-j1 --trust=0`) checked 21 modules, then
rechecked all 110 declarations together through one public import.
The individual and joint axiom reports agreed. Allowed axioms
were `propext`, `Classical.choice` and `Quot.sound`. SHA-256 values
for [the verifier](verify.py) follow.

| Scope | Digest |
| --- | --- |
| 120 cited repository inputs | `915b38f4c43a53d897376c3f554578f89d04d4990f8cfcaaa4910cf7d1a1f9b9` |
| Source, import and report manifest | `e77b21ceaac13b93205ea971c2e3d1806d7ec8f91aafd33a24e5db11cf48d962` |
| Sorted public reports | `ac775455ada6d210f152018485450a285fb816e23d3f5d2f4ee75fc05f6fcdc2` |

Independent scope review is requested, particularly for the
terminal evaluation in Moments §1, the compulsory derivative
and the common order of onsets. The remaining physical question
is sufficiency for the exact observer and source quantifiers of
the frozen criterion.
