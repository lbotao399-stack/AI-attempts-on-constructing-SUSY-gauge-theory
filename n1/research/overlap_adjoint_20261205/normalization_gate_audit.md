# Acceptance audit of the normalization continuation

Issue #305; route `adjoint_overlap`; 5 December 2026 (Asia/Shanghai).
Human operator: Li Botao. Author and separately tasked gate auditor:
ChatGPT GPT-6 Astra Pro, `/root/vacuum_margin`.
Scientific inputs: main `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`
and merged PR #351 at `76eb934178340dd5dea4af99c30529472f3a2ed8`.

This is an internal AI acceptance audit, not external human refereeing or
formal verification. The auditor authored the fixed-floor hierarchy and
magnetic note; their mathematical acceptance rests on the separately
attributed [hierarchy review](fixed_floor_compensation_review.md) and
[magnetic review](fixed_floor_magnetic_review.md), not this audit.
The B10 assessment independently reads the unchanged acceptance text and
the pinned Wilson proof and review. `/root/overlap_audit` separately checked
those Wilson files and concurs with the B10 verdict below.

## 1. Exact accounting

The unchanged [ledger](../../milestones/ledger.json) and
[assessment](../../milestones/assessment.json), map 1.6.0, give

\[
\text{adjoint overlap}=\frac{184}{5}=36.8,
\qquad
\text{Wilson--Majorana}=\frac{1012}{25}=40.48.
\]

These are the assessed scores with their declared evidence availability,
including admitted open-pull-request evidence. The required deficit is

\[
\frac{1012}{25}-\frac{184}{5}=\frac{92}{25}=3.68.
\]

By the existing atomic weights, all remaining overlap leaves have integer
weights except B08.5, whose weight is \(1/5\). Therefore the first reachable
qualifying score is

\[
\frac{184}{5}+4=\frac{204}{5}=40.8,
\qquad
\frac{204}{5}-\frac{1012}{25}=\frac8{25}.
\]

The existing cross-route coverage of 40.8 is not an overlap score.
Its four additional points are Wilson-only B02, B03, B07 and B10.
They cannot be transferred by taking the union of route credits.
Even B02+B03+B07+B08.5 would give exactly \(40<40.48\).
See the earlier [unchanged-weight arithmetic](score_40_8_acceptance_map.md).

## 2. B10: apply the same structural standard as Wilson

The first [B10 acceptance clause](../../milestones/catalog.md#b10) requires
identification of the complete normalized scale functional with the one
used in the positivity/chirality construction, including normalization,
counterterms, sectors and contacts. Its second clause requires a complete
source comparison if another regulator is imported. Its single-measure
alternative requires the needed inputs on that measure; unrelated favorable
properties do not suffice.

The Wilson precedent is pinned to
`724a2c5c7779f23ca1ae4438220ff155008e53eb`:

- [Complete Wilson compatibility proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/724a2c5c7779f23ca1ae4438220ff155008e53eb/n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md), Sections 1, 2, 5 and 7.
- [Independent Wilson review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/724a2c5c7779f23ca1ae4438220ff155008e53eb/n1/research/stage35_followup_20261124/compact/wilson_compatibility_independent_review.md), Sections 1, 2 and 6.

That review checks an established positive physical transfer representation
on the common interval

\[
|m|\le1/2592,
\qquad 0<\frac1{2(m+4)}<\frac16,
\]

the actual plaquette positivity hypotheses, the canonical Berezin factor,
the complete coherent contacts, and the ordinary thermal trace on the
invariant physical Hilbert space. The source dictionary then identifies
the scale functional with that established positive endpoint.

| B10 obligation | Current overlap conclusion |
|---|---|
| Same complete functional in scale estimates and positivity/chirality construction | Exact transport can identify original sources, Ward laws and reflected words. An established positive physical endpoint is missing. |
| Complete comparison when another regulator is imported | No comparison is needed when all operations remain within the original overlap measure. |
| Required inputs for the selected single measure | Normalized auxiliary integrations preserve established inputs; they do not establish joint positivity. |

In the [original negative reflected witness](reflected_null_direction.md)
and its [review](reflected_null_direction_review.md), use the specified
positive-time words \(F,G\) and original reflection \(\Theta\). On the
thermal \(6^4\) lattice, for every finite \(\beta\ge0\) at \(m=0\),

\[
\langle\Theta F F\rangle=0,
\qquad \langle\Theta G F\rangle\ne0,
\qquad
\det\begin{pmatrix}
\langle\Theta F F\rangle&\langle\Theta F G\rangle\\
\langle\Theta G F\rangle&\langle\Theta G G\rangle
\end{pmatrix}
=-|\langle\Theta G F\rangle|^2<0.
\]

Transporting the whole reflected polynomial preserves this form, including
its negative direction. Positive pure-gauge transfer and a positive
partition function do not supply the missing joint positive construction.
The witness concerns the exact finite-spacing alternative; it does not
exclude B02's allowed vanishing defect for fixed renormalized source
families.

[Workflow Section 4](../../milestones/workflow.md#4-dependencies-and-research-order)
permits a finite structural identity before later quantitative dependencies,
while requiring its own hypotheses to hold. This audit therefore does
**not** require B09, C15 or C18 to close before B10. It requires the actual
positivity endpoint named in B10, as the Wilson review did. An established
asymptotic positivity construction could supply that endpoint. A dictionary
alone presently gives structural partial progress, not B10 completion.

## 3. No full C14 or C15 conclusion

The [fixed-floor hierarchy](fixed_floor_compensation_hierarchy.md) decreases
the complete same-field comparison while preserving the physical floor,
all source degrees and exact zero modes. Its limiting ultraviolet estimate
does not prove a cutoff-uniform bound on

\[
\frac1{Z_0}\int\prod_e dU_e\,\prod_pW_\beta(U_p)\,G_\infty(U)
\]

over the stated running family. The
[magnetic note](fixed_floor_magnetic_obstruction.md) rules out the proposed
action-only pointwise control and bounds one specified gauge saturation;
it neither bounds the complement nor proves failure of the unrestricted
integral. The [adaptive circle identity](adaptive_full_circle_normalization.md)
is an invertible full-coordinate identity; its original inverse-source
factor is unchanged. These are proved suppliers, with the original gauge
histories and thermal normalization retained.

Consequently the physical source/composite integrability required by
[C14](../../milestones/catalog.md#c14) is unproved. The complete actual
output membership, interaction envelopes, source radii and explicit
next-input constants required by [C15](../../milestones/catalog.md#c15)
are also unproved. No full C14 or C15 credit follows.

**Signed verdict:** no new gate is completed by this packet. All acceptance
criteria, weights, statuses and scores remain unchanged. The ledger was
not edited; its audited SHA-256 is
`25df95461ca12b990defdffb729ed20bb2b0d3f5439be3cf27ca6b18581eea21`.
