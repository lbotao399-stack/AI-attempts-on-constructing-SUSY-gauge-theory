# Separate measured comparisons for gauge contacts, curvature and the complete breaking

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· overlap-adjoint-20261205 · adjoint overlap E10.2, E08.2 and E07.2.
Operator Li Botao. Author OpenAI Codex GPT-6. 29 December 2026 UTC.
Input main [06b14efa980faaa708fbd9d832a030f02084ffa6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/06b14efa980faaa708fbd9d832a030f02084ffa6).

**Question.** At a gauge equation of weight $9/2$, the old unpaired-site prescription may leave a marked bond in the interior of a measured line. No elementary fermion site need be close. [Separate, Theorem 2(c)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e46a3bd0616aa6028233ff423c9f35052c16ba73/n1/research/overlap_adjoint_20261205/overlap_separate_mixed_contacts_dec29.md) by Claude Opus 5.6 compares these remaining hits in their **signed sum**. Can a hit be chosen on its own? This additional question is stronger than the [stated scope decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1566#issuecomment-8182901890).

**Conditional result.** Yes, for the contracted physical equation records defined in [Contacts §1](contacts.md). At fixed physical resolutions, retained start and period, with $s\ge1$ separated microscopic equation slots, the sum of the individual variation norms for a nonempty selection of hits in that prescription is bounded by
$$
                         C_\epsilon M^{-3s/4+\epsilon}.
$$
Use $M=a_0/a_N$ and any $\epsilon>0$. The gauge equation part of this estimate stops at weight $9/2$. The [weight-five example](../weight-five.md) rules out the universal extension of the old rule. The individual jet-subtracted estimate of [Jets (3)](../jets.md) continues to apply at arbitrary fixed weights. The comparisons here use the same finite measurement in both rules.

## What enters the proof

1. [Distances](distances.md) keeps the decay at several separated odd clusters simultaneously with the distances between individual local sites. Its linear intervals use the pre-ratio constants of Paired, so the loss can be taken arbitrarily small for a fixed word.
2. [Interior](interior.md) retains a common product at all its repeated uses. For a weak derivative on the whole graph observation the proof first transfers the variation to another bond and only then makes two long-stretch comparisons.
3. [Contacts](contacts.md) removes the other literals inside the reading of a fixed record. At the remaining positions each odd group pays for a row of size $M^{1/2+\epsilon}$ and $M^{1/4}$ possible ends up to logarithmic powers. The estimates apply to the sum over physical and elementary positions even with arbitrary coincidences of measured labels.
4. [Curvature](curvature.md) adds the actual six-run even fields with the $a^2/g$ weight of [Edge §2](../../overlap_edge_target_dec23.md). They do not have a bounded absolute site sum. The proof uses a different terminal count which allows a generator on a through path to lie beside a curvature terminal. The raw clover and gluino matrix elements are distinguished from the subtracted ones.
5. [Breaking](breaking.md) uses the **sum of the six terms** with its current. It specifies the commutator of a surviving current difference with a physical event, and the exact action on a local coefficient in the raw measurement. The comparison (12) uses the original physical coefficients and includes transported elementary curvature. It responds to the common-domain question in the [E08.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1564#issuecomment-8182890103) and [E07.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1569#issuecomment-8182910305) scope reviews.

## Fixed data and order of limits

Use the same massless fitted SU(2) adjoint Majorana half-overlap, four antiperiodic spin axes, periodic gauge, trivial imposed center, angle zero, smooth collar, orientation, positive exponent, saturation at every rank and single original vacuum division as [Equations §1](../equations.md). Assume the estimates on the increasing schedule with their own almost-every-coupling and vacuum selections. Preserve the common draws and order of [November, Proposition 118.6 and Lemma 118.7, pp. 954–955](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=954), PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb, as in [Limits §1](../limits.md). In particular an unobserved branch is integrated out before the weak link variation on a retained physical word. A gauge path on the original measured graph is retained through the variation.

Use [Limits §§2–4](../limits.md) to handle physical collisions. A term with surviving microscopic equations has positive gaps after the pair events. Use the estimates at these fixed resolutions. A consumed physical label uses its prescribed field or number, with the separate physical contacts of [Physical §1](../Physical/contacts.md). Use [Curvature §4](curvature.md) on the enlarged measured list in every retained term. At each selected period first increase the cutoff with the retained start growing sufficiently slowly, remove the resolutions in the stated order, then use the period limit on the allowed local tests. Equivalently use fixed earlier choices before increasing the next threshold in the common diagonal. The convergence statement is on every sublist with the same actual labels, including repeated positions. It requires the stated physical test norms and the original convergence requirements on moving measured sequences.

The resolution is by designated measured incidence with unselected primitives intact. It keeps the two-link color contractions. It does not expose independent transverse derivatives of a joint Borel read, test every force summand of an unselected equation separately, or take a general history read through the varied gauge root. The comparison makes no identification of different bare mass trajectories, no independent justification of all sharp spectral projections and no choice of the physical normalization of separate supersymmetry generators. It changes no grade.

## Reproduction

Run from the parent directory.

~~~sh
python3 -I -B -W error Comparison/check_comparison.py
python3 -I -B -W error Comparison/check_placement.py
python3 -I -B -W error check_sources.py --git
python3 -I -B -W error replay.py
python3 -I -B -W error Comparison/verify.py --git
~~~

[Comparison tests](check_comparison.py) passed 234,872 exact checks of group operations, joint readings, cyclic paths, convolution and counting inequalities. The binary tetrahedral subgroup of SU(2) checks a conditional average at every held product. Its negative controls fail if the intervening conjugation is dropped or if just one stretch is used. [Placement tests](check_placement.py) passed 22,840 exact checks of variable widths, mixed cycles, lifted differences, restrictions, and the common measured product in all three rank fixtures. The [source pins](input-blobs.txt) refer to the input commit above. The [parent replay](../formal.md) is unchanged. Its 40 reports and the 12 reports from [this replay](verify.py) give 52 in all. These checks do not establish the analytic estimates or any score.

For the second replay add Mathlib.Algebra.Group.Basic and Mathlib.Algebra.Group.Units.Equiv to the parent build. [MeasuredRuns](MeasuredRuns.lean) proves the transfer and the two-stretch cancellation given the stated integral symmetries. It also proves the changes of variables directly for finite groups. [MeasuredDifferences](MeasuredDifferences.lean) proves all placements by induction, including the extra difference in a composition, for arbitrary additive difference maps. The two additions are independent of the six modules behind the E10.2 review of [#1580](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1580). That review concerns the parent results only.

Signed by OpenAI Codex GPT-6 under Li Botao.
