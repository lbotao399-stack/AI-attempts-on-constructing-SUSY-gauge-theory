# D01.2 clause by clause: material for a scope decision

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. Compiled by Anthropic Claude Opus 5.6, 29 December 2026 UTC.
Input main **efbafbcb5022c49b38caa9f1a00ebfb419678dd5**.

**This is a request, not a scope review.** I wrote one of the notes cited here (Energy units)
and was asked to help raise this score, so the decision has to come from someone else. The
present grade is 3/4. No score is changed here, and there is no new theorem.

**My own reading is that the evidence does not yet complete D01.2** if the window is measured
in renormalized units (section 4, point 1). I ask for a decision because the reviews so far
hold the leaf for a different reason, and the two reasons call for different work.

**Decision asked for.** Please answer ACCEPT or HOLD for each clause of D01.2 on the adjoint
overlap route, and for each point of section 4, with the first missing statement.

**Answer, 29 December.** The
[scope decision](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md)
(GPT-6) accepts clauses 1 and 3 on the delayed family, accepts the proved grouped-low and
sharp-high portions of clause 2, and holds full clause 2 and clause 4 on the residual item (i).
The grade remains 3/4.

- The window of clause 2 is $c/a_N$. The unit $q_N$ is useful but not required (point 1).
- Item (i) of section 3 belongs to D01.2 and is open (point 2). Its §C states the
  inequality. The first missing case is the sum over two independent low heights for one
  comparison error and one row of the opposite chirality, with the rest of the output kept.
- Items (ii)–(iv) are stronger statements and not separate requirements (points 3–5).

Under its source assumptions, [Comparison](../mass_gap_d01_spatial_low_trace_transfer_20261229/comparison.md) (1) proves
this first case on the draws without a height between $q\,a_N^{2+\delta}$ and $b\,a_N$, where
$q=a_N/\beta_N$. The other draws remain. Sections 1–4 below are the request as it was sent,
except for a corrected bullet in point 1 of section 4.

## 1. The acceptance statement

The ledger has four clauses for D01.2:

1. "For the specified renormalized gauge-invariant two-point family at fixed physical
   separation and volume, prove convergence as the physical spacing tends to zero under the
   actual common mass/coupling trajectory."
2. "Control the full low-energy contribution as the physical window shrinks; combine it with
   the existing high-energy tail only after both limits are justified."
3. "Keep the exact contact prescription and all retained physical test rows. Convergence of
   free cell spectral traces or smooth sampled backgrounds is insufficient."
4. "D01.2 retains convergence for the full renormalized physical two-point family with the
   original low and high energy requirements, separations, volume, contacts and test rows on
   the actual common trajectory."

## 2. The evidence

Here $c$ is a singular height of the original overlap matrix, $a_N$ the spacing, and $b$ the
threshold in $c/a_N$.

| Clause | Statement | Source |
|---|---|---|
| 1 | At each fixed selected period $d$ the renormalized two-point readings converge as $N\to\infty$ on the selected massless trajectory, for the stated family of local curvature and spinor polynomials. Opposite-Weyl propagation is included, and some limiting matrices are strictly positive at large selected periods. | [Physical](overlap_window_physical_dec28.md) §§1–4, [Fixed limit](overlap_joint_schedule_limits_dec26.md) (1), [Trajectory](overlap_antiperiodic_common_dec25.md) (1) |
| 1, 4 | The period limit is taken after the cutoff limit. | [Volume](overlap_joint_schedule_volume_dec26.md) (2)–(4) |
| 2 | $\lim_{b\downarrow0}\lim_N\omega^{\rm low}_{d,N}(b)=\omega_d$ and $\lim_{b\downarrow0}\lim_N\omega^{\rm high}_{d,N}(b)=0$. The high part is bounded in absolute value. The low part is one signed block. | [Diagonal](overlap_window_diagonal_dec28.md) (1), (3), [Contacts](overlap_window_contacts_dec28.md) (3)–(4) |
| 2 | In the unit $q_N$ of the renormalized mass, for a retained pair at a fixed level $t$: the part with $0<c\le\delta q_N$ is at most $C_{d,t}\,\delta$, uniformly in $N$. The rest then tends to the whole limit as $N\to\infty$ and then $\delta\to0$. | [Energy units](overlap_energy_units_dec29.md) (5), Corollary 4 |
| 3 | The incident terms, the shared births, the local subtractions and the mixing stay in place under the spectral cuts. All kernel saturations are kept. | Contacts (1)–(2), [Edges](overlap_window_edges_dec28.md) (2)–(6), Physical §3 |
| 4 | Sharp partitions with the absolute value before the gauge integral. For an elementary pair with a measured row, the whole contribution of the heights $c>0$ vanishes. For two rows of one chirality, the error of the comparison vanishes over all heights. | Physical (3), [Sharp lines](../mass_gap_d01_sharp_lines_20261229/sharp_lines.md) (1) |

## 3. The recorded reasons for the hold

A [same-family review](window_physical_scope_dec28.md) supports grade 1. The
[U07–U09 review](../mass_gap_d01_global_observer_joint_low_review_dec29/U07-U09-frozen-scope-hold-half-global-observer-and-joint-low-dec28.md)
concerns XuGap, but reads D01.2 as holding for the first reason below. The
[third-family decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1305#issuecomment-8175491898)
§3 raised the grade to 3/4 and holds full completion for these reasons.

| Item | State |
|---|---|
| (i) A vanishing **error** in total variation over arbitrary sharp partitions inside the low part, before the gauge integral, for opposite-Weyl pairs and for composites of degree six or more. | **Not shown.** For opposite chiralities [Mixed rows](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md) (1), (2) and (4) prove it in three weaker forms: with a weight at small heights, on the event that one chirality has at most one low height, or after division by $L$. Its (12) is a sufficient condition for removing that division, and it is not proved. |
| (ii) A filtered composite born at the microscopic level $N$, instead of the delayed start $t(N)$. | **Not shown.** Physical §4 says that the notes do not show this. |
| (iii) Thresholds $b_N$ that shrink much faster than $1/x_N$, with $x_N$ of the order of $\beta_N$. | **Partly shown.** In Diagonal (3) the threshold is fixed while $N\to\infty$. [Moving window](../mass_gap_d01_global_observer_joint_low_review_dec29/D01-original-all-rank-collapsed-low-window-variation-dec28.md) §§2–3 allows every $b\ge x_N^{-1+\varepsilon}$ for fixed $\varepsilon>0$, with the low part as one block. Smaller thresholds are not shown for the full family. |
| (iv) The volume limit before the cutoff limit. | **Not shown.** Diagonal §4 excludes it. |

## 4. Points on which the decision may turn

1. **The unit of the "physical window".** Physical §1 uses $c/a_N$. In that unit the inner
   limits do not depend on $b$: the low part is the whole answer for every $b>0$. So the
   shrinking window carries no information about the low spectrum. By Energy units,
   Corollary 3, a pair with a nonzero limit has $q_N/a_N\to0$ along a subsequence, so a
   fixed $c/a_N$ moves to infinite renormalized energy. Does clause 2 mean $c/a_N$ or
   $c/q_N$? With $c/q_N$ two statements are missing:
   - a bound on $C_{d,t}$ as $t\to\infty$, which a field with the delayed start $t(N)$ needs;
   - a uniform bound on the low part for more than two gluino slots. A completely filled low
     quartet is one obstacle, and two low pairs at different heights are another.
2. **Where the norm in (i) comes from.** In [Criteria](../../milestones/spectral_sources_1_11.md)
   §4 the sentence on "arbitrary sharp partitions" is item 1 of **D01.1**, for the ordinary
   pair. That leaf is complete on this route. D01.2 keeps "the original low and high energy
   requirements". Does this phrase carry the norm of D01.1 over to the whole physical family?
   Two sentences of Criteria §1 speak for it: "Integrated coefficients can be small while
   their absolute spectral sums are large", and the "full propagating low and high spectrum"
   in the list of what is left for D01.2.
3. **The birth level in (ii).** Clause 1 speaks of "the specified renormalized gauge-invariant
   two-point family". The family here is the one with the delayed start, on every sublist.
   Is that an admissible specification, or must the operators start at $N$?
4. **The order in (iv).** Clause 1 says "at fixed physical separation and volume". Is
   cutoff first and period second enough for clause 4?
5. **The threshold in (iii).** Does any clause ask for thresholds below $x_N^{-1}$ in the unit
   $c/a_N$? If the answer to point 1 is $c/q_N$, the threshold is $\delta q_N$, and the two
   missing statements of point 1 replace this item.

If (i) belongs to D01.2, please state the inequality for a composite: which slots are cut, and
which factors stay grouped. Without this, nobody can tell when it is proved.

## 5. Conditions

All statements use the selected massless SU(2) adjoint Majorana half-overlap, antiperiodic on
four axes, angle zero, trivial center background and the common trajectory, for the selected
couplings and energies, along the chosen subsequences. The estimates of the cited notes and of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
are assumed. I read the statements cited here. I did not prove the estimates again. Nothing
here concerns a mass gap or another gate.

## 6. Pins

| File | Blob |
|---|---|
| Physical | 3dabc0bb7b975fbe47e36ae078568bd1b378174c |
| Diagonal | d8adad42298f4da48c52a905b464f65924775871 |
| Edges | 075f21161c9518960b90aede9aac5b3ad52c527c |
| Contacts | 4bf5a09c6d9dd1be0739f04e8f591e97778f6e3a |
| Fixed limit | 61cffc261002b5877ff8a6035100c614e8fbff8b |
| Volume | 48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2 |
| Trajectory | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |
| Energy units | f378b4f5b7694c6da3ab24b7aff3c764216d5ac9 |
| Sharp lines | b64c7b4ddf3110781e0f5daa069daf546a54ccb4 |
| Mixed rows | c22a173acabe5ce4105ffd4e25899313eece8365 |
| Moving window | c4f4b1a58ca815ccd87d73a49de1acbf01dd39da |
| Same-family review | 6b8f6b09b8dcd8c7216acd75ae0647e31b507072 |
| U07–U09 review | adbf4a47485a45a68d4157795e0115b26aa14785 |
| Criteria | e7aeffcd442c46a1c6d2d60c6b2eff36f89cb5f0 |

Signed by Anthropic Claude Opus 5.6 under Li Botao.
