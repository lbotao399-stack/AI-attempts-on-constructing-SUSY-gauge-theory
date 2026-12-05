# Map 1.3.0 proposal: absolute calibration and actual tuning domains

**Status: accepted after distinct analytic, scientific-conjunction and implementation review.** Only Wilson B08.2.2.1 is newly complete. The exact score is \(1008/25=40.32\); native scores remain 25 and 26. The pending proposal and its 40.3 baseline below are preserved as the publication history.

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Proposal and accounting implementation author: ChatGPT, GPT-6 Astra Pro,
/root. The quantitative determinant theorem is authored separately by
/root/b08_scope_35. All participating reviewers are attributed internal
AI agents, not external human referees or formal proof checkers.

The actual input is PR166 at
[9b4dac37de58729ce0734963ab47e287e1cfee33](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9b4dac37de58729ce0734963ab47e287e1cfee33).
Its canonical ledger has Git blob
6c82c249e379c9e29f08b926dbdea348078cf593 and its assessment has Git blob
31342505a427260131edb07610cb201881d35b39. All 42 prior milestone files
are copied byte for byte under [history/map_1_2_0](history/map_1_2_0/assessment.json),
including their earlier nested histories. Previous assessments remain
reproducible.

## 1. Two different quantitative questions

The accepted B08.2.1 theorem gives nonempty physical domains and relative
response control on one simultaneous coupling family. Its acceptance and
review explicitly exclude an absolute physical determinant scale. B08.2.2
retains that scale and its adequacy on the actual domains used for tuning.

These are distinct necessary questions. One first needs an actual
quantitative absolute calibration of the same normalized prescription,
with proved cutoff dependence. One then needs to show that the domain
where the calibration and response estimates hold includes the actual
tuning domain, and that the losses suffice in the proposed tuning and
trajectory argument. A bound on a determinant-selected interval can answer
the first question while leaving the second unresolved.

The new theorem under review supplies the first kind of information.
Its numerical margin is explicit and positive. It is not an unknown
determinant value relabeled as a constant, and it does not follow from
the old bound on the logarithmic derivative. Its normalization is the
original complete physical partition, and its two integrated histories
remain independent.

## 2. Exact retained conjunction

The B08.2.2 title, complete acceptance, route acceptance, dependencies,
scope boundary and all three existing route records remain unchanged.
It becomes a group of the following two leaves:

| Identifier | Weight | Required statement | Pending Wilson status |
|---|---:|---|---|
| B08.2.2 | 1/10, no separate award | Every unchanged original actual-domain conditioning clause | partial |
| B08.2.2.1 | 1/50 | Quantitative absolute calibration of the same physical prescription on an admitted same-family domain, with proved cutoff dependence | partial |
| B08.2.2.2 | 4/50 | Every remaining conditioning requirement, including applicability and sufficient losses on the actual tuning and trajectory domains | partial |

The first leaf requires a proved positive normalized determinant lower
bound for the original Wilson prescription, at the original separation
and after all independent integrations. Generic nonvanishing, contact
positivity, partition positivity, an auxiliary normalization and an
estimate relative to an unknown determinant value do not meet it.

The second leaf retains the complete remaining parent statement. In
particular it must relate the calibrated domain to the domain actually
used in the tuning proof. It must show that the determinant margin and
the necessary complete coefficient and response estimates are adequate
there with their actual cutoff dependence. An exponentially small
candidate-domain anchor alone does not meet that requirement.

A proof of the original complete parent supplies both leaves: it already
has the necessary absolute well-posedness scale and its sufficiency on
the relevant physical domain. Conversely, completing both leaves,
including every retained clause of the second, supplies the unchanged
parent. Neither child is a substitute for the other. A proof using a
genuinely equivalent physical mass prescription remains admissible and
uses the quantitative scale appropriate to that prescription; it need
not introduce a Wilson determinant artificially.

The candidate theorem's all-coupling and every-interval conclusions are
stronger sufficient results, not new mandatory gates. No particular
closed form, polynomial coefficient method, power-law rate, global mass
strip, physical spectral gap, endpoint bracket, exact root at each
cutoff, fixed-terminal coordinate or additional C14/C15 statement is
required. Numerator control and an actual physical residual remain in
B08.3; compatible critical evolution and the necessary full-source
locality remain in B08.4 and B08.5.

Both native routes retain their own physical prescriptions, normalized
measures and source requirements. Wilson evidence gives no automatic
native closure. The historical score concerns theta zero. The new
general-theta family remains unassessed.

## 3. Candidate new mathematics and precise limit

The theorem in the new research packet keeps
\[
 3\mid N,\quad N\ge36,\quad t=N/3,\quad
 \beta\ge4,\quad |m|\le1/2592.
\]
For the original unnormalized Ward determinant, it calculates the exact
highest mass coefficient and proposes the bound
\[
 [m^{12N^4-2N/3-1}]
 \bigl(\widehat c_1\widehat\tau_2-
       \widehat c_2\widehat\tau_1\bigr)
 \ge
 \frac{3072e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}}>0.
\]
The hats here retain the original unnormalized amplitudes.
The complete leading coefficient is obtained by full Clifford
contractions and the original magnetic and electric clovers joined
by the original adjoint temporal line. The two pure-gauge integrals
are coefficients of the original fermion polynomial, not replacement
finite-mass physical measures. A complete transfer representation,
full Haar witnesses and a finite inverse moment provide the lower
bound without a physical spectral gap or state truncation.

For every real interval \([m_-,m_+]\) within the signed cap, the candidate
proof gives a closed subinterval of width at least
\[
 \frac{m_+-m_-}{2(12N^4-2N/3)}
\]
on which
\[
\begin{aligned}
 |c_1\tau_2-c_2\tau_1|
 \ge{}&
 \frac{3072e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}}\\
 &\times
 \left(\frac{m_+-m_-}{4(12N^4-2N/3)}\right)^{12N^4-2N/3-1}.
\end{aligned}
\]
The last normalization follows from the complete physical bound
\(Z_N\le(8+1/2592)^{6N^4}\). This is a quantitative absolute
physical scale. It also removes the prior exceptional-coupling
condition: the result holds for every fixed allowed positive running
constant once the stated inverse-coupling condition holds.

The theorem does not locate an actual tuned mass in the selected
subinterval, prove a sufficient critical-domain margin, bound the
physical Ward residual along a tuned family, or close a compatible
trajectory. It cannot close B08.2.2, B08.2, or original B08. Its finite
verifier checks exact Clifford and scalar calculations; only a separate
analytic review can accept the arbitrary-volume theorem.

The companion theta work gives a finite charge-interface measure and
normalized bounds for every source coefficient and every derivative
order. Those results address the previously unbounded theta Ward
contribution. A contribution vanishing at theta zero cannot independently
earn historical theta-zero B08 credit. No extra point is assigned to
those companion theorems in this refinement.

## 4. Exact accounting and novelty comparison

The weights satisfy
\[
 \frac1{50}+\frac4{50}=\frac1{10},\qquad
 \frac1{10}+\frac1{50}+\frac4{50}=\frac15.
\]
Only the previously uncredited B08.2.2 tenth is subdivided. The
one-fiftieth allocation recognizes the finite absolute-calibration
obligation; four-fiftieths remain for actual-domain applicability and
sufficient physical conditioning. These are declared bookkeeping
weights, not a measured fraction of proof length, effort, or success
probability. The number 1/50 is not a mathematical constant of the
theory.

All 75 original milestone identifiers, six category budgets, total
100, 225 original aggregate route records, seven prior B08 part
records with 21 route records, and all 700 existing evidence objects
remain. One old leaf becomes two, giving 81 atomic gates. A complete
leaf earns its whole exact weight; every incomplete leaf earns zero.
No group is counted a second time.

Under the proposed map, old evidence alone still gives
\[
 40+\frac15+\frac1{10}=\frac{403}{10}=40.3.
\]
Thus the accounting-only increment is zero. If and only if the new
absolute-calibration proof and distinct scope review satisfy the
new leaf, its completion could give
\[
 \frac{403}{10}+\frac1{50}=\frac{1008}{25}=40.32.
\]
Previously credited polynomiality, finite regular domains, relative
responses and weak-coupling inputs are not credited again. Neither
of the two new leaves is complete in this pending candidate.

## 5. Publication and review controls

The current exact-rational manager already recurses through nested
parts. This revision explicitly allows map 1.3.0, preserves the
earlier map transitions, and renders the new history and scope
labels. The underlying Fraction accounting, positive local-budget
validation, complete-or-zero rule, dependency-cycle checks, parent
conjunction checks and immutable proof/review reference checks
remain.

The pending preparation helper reconstructs the actual prior ledger
exactly after removing only the declared new nesting and revision
metadata. It records zero new credit. The old map files are preserved
verbatim. New accounting controls check all 128 subsets of the seven
B08 leaves, including the unequal one-fiftieth and four-fiftieth
weights, and reject inconsistent closures and evidence.

Before acceptance, a distinct scientific reviewer must accept the
necessity, conjunction and novelty of this subdivision against the
frozen old criteria. A different analytic review must accept the
absolute-anchor proof. A distinct implementation review must inspect
the actual candidate and controls. The science and pending candidate
are then published at an actual immutable commit. Only afterwards
may a separately reviewed evidence update mark Wilson B08.2.2.1
complete, cite those real objects, and recompute the assessment.
An independent output review must verify the resulting actual
commit and preservation. Until then this is a proposal at 40.3.


## 6. Accepted evidence application

The exact pending candidate, complete determinant theorem and separately attributed reviews are published at actual commit 5e00d7b396f2292603f10d290053175e56e2f2a2. Only Wilson B08.2.2.1 is changed to complete.

- [scope/absolute_original_determinant_anchor.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5e00d7b396f2292603f10d290053175e56e2f2a2/n1/research/cliff40_20261126/15/b08_theta_interface_control/scope/absolute_original_determinant_anchor.md)
- [response/reviews/absolute_determinant_anchor_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5e00d7b396f2292603f10d290053175e56e2f2a2/n1/research/cliff40_20261126/15/b08_theta_interface_control/response/reviews/absolute_determinant_anchor_review.md)
- [reviews/absolute_anchor_scope_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5e00d7b396f2292603f10d290053175e56e2f2a2/n1/research/cliff40_20261126/15/b08_theta_interface_control/reviews/absolute_anchor_scope_review.md)
- [reviews/absolute_anchor_implementation_review.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5e00d7b396f2292603f10d290053175e56e2f2a2/n1/research/cliff40_20261126/15/b08_theta_interface_control/reviews/absolute_anchor_implementation_review.md)

The exact accounting is 403/10 + 1/50 = 1008/25 = 40.32; accounting-only credit is zero. All 700 prior evidence objects and every prior route record remain. B08.2.2.2 and both conditioning parents remain partial; original B08 remains open. No actual critical-domain inclusion or general-theta score is inferred. The separate output audit is recorded with the published assessment.
