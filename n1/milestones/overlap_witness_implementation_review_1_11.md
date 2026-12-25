# Independent implementation review of adjoint overlap D05

[PR 827](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/827), [Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task `overlap-adjoint-20261205`. Li Botao, operator. OpenAI Codex GPT-6 `/root/heat_audit`, 25 December 2026 UTC.

**Accepted** candidate **d55492eac784d3bcf5a2e5e5c2b4e95d70ba3b8a**, tree **9bd2eeefb9ca5ce7922d9bd89e3c72182fa412ce**, directly on [PR 826](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/826) at **d632a332034575a8b6675793d5977746103bb324**. No fixes requested.

I reviewed the implementation independently of its author `/root`. I previously reviewed the C17 implementation and supplied [technical checks of the witness](../research/overlap_adjoint_20261205/overlap_spectrum_reviews_dec25.md). The [scientific scope decision](../research/overlap_adjoint_20261205/overlap_spectrum_scope_dec25.md) is by `/root/folded_review`, who also contributed preflight suggestions. This is same-family internal AI review. No external refereeing or formal verification is claimed.

## Score and scope

I summed the absolute rational weights of 103 leaves across 75 milestones and all 412 route records. The six category budgets remain 10, 10, 25, 20, 20 and 15. The subdivision and reference repairs each preserve the earlier totals. From 1.10.0 through the initial 1.11.0 publication, means, step, trajectory, induction and this proposal, the adjoint overlap scores are $721/10,364/5,73,74,75,76,77$. I checked the category totals, grades, statuses, completed and incomplete credits, main availability and maximum grade per leaf. The evidence deficits match the frozen and live audits. Every credited active leaf cites a proof note.

Restoring the previous adjoint overlap D05 record restores the entire previous milestone list. All fifteen prior decisions retain their order. The four D05 clauses, dependencies, unsplit weight and default grading rule are unchanged.

- D05 earns $2(1-1/2)=1$ additional point. Category D rises from $113/10$ to $123/10$. Completed weight rises from 52 to 54 and graded incomplete credit falls from 24 to 23.
- Completed milestones rise from 39 to 40 and completed leaves from 67 to 68. Both partial counts fall from 36 to 35.
- Wilson remains at $727/10$. Both active routes have full main availability. Native scores remain $199/5$ and $189/5$, main-only $174/5$ and $164/5$.
- The previous best D05 grade was $1/2$. Both headline scores and both cross-route inventories rise from 76 to 77.

The [decision](overlap_witness_1_11.json) uses the independently fitted C16 trajectory, fixed positive physical smearing on one thermal torus and one observing level within each added product. Same-draw contact subtraction leaves only opposite-Weyl Wick edges. Absolute surplus eight forces at least two disjoint roots and kills the full Gaussian prediction for every mixed covariance. The positive margin uses the unconditioned single-Majorana vacuum including singular sectors. The common subsequence is supplied within the construction. D04.2 completion is not assumed.

D01.2, D02.2, D04.2, C14.2 and C18 remain partial. The fixed-period result leaves the uniform volume estimate and persistence of the separated margin in four-space open. It grants no uniqueness, unsmeared lower bound, full shrinking-window or renormalized hierarchy, reflection positivity, supersymmetry or mass gap.

## Provenance and checks

I checked the live Issue, merged research commit and open scoring head. I replayed each canonical assessment byte for byte, verified all five preceding 1.11.0 ledger, project and assessment pins and matched the induction archive and replay to the direct parent. I independently decoded the Git commit and tree payloads, checked directory and regular-file membership for the 1.10.0 and five earlier 1.11.0 assessments and receipts, and traced 130 source files across five supplements. Each receipt has its named candidate as sole parent and is the only changed file. I checked changed paths on GitHub for the two oldest pairs absent from the shallow checkout.

The 20 witness sources coincide with the research-directory changes in PR 826. All 16 proof notes match the scope-reviewed commit **ffc9ee2ee1f5e74dc665b332cb34379643c022ab**. The ordered closure list contains those notes, the technical reviews and the signed scope. Both verification programs are separate. I checked 206 local link targets and 90 adjacent blob pins against the merged research tree, and compared the hypotheses, exclusions and next estimate with the decision.

```sh
git diff --check HEAD^ HEAD
python3 -I -B n1/milestones/manage.py check
python3 -I -B n1/milestones/test_graded_scoring.py
python3 -I -B coordination/manage.py check
d=n1/research/overlap_adjoint_20261205
python3 -I -B -W error "$d/check_overlap_spectrum_witness_dec25.py"
python3 -I -B -W error "$d/check_overlap_spectrum_exterior_dec25.py"
```

The diff, milestone check, 71 tests and both verification programs passed under Python 3.13.2. I checked all 84 weighted small-height coefficients by independent binomial expansion and tested the endpoint of unit height. The exterior checker rejected five in-memory sign, weight, omission and subtraction errors.

The validators rejected 150 further in-memory substitutions covering 20 local source files, 10 archived files, 65 Git payloads, 20 predecessor or source fields, 25 receipt fields, two replay anchors and all eight fields of the D05 route record.

The proposed score passes pending validation. The published check failed as expected with `snapshot differs from canonical physical assessment`. The published score remains 76. Follow the [publication sequence](workflow.md) to pin this receipt, commit the reviewed canonical assessment and verify publication of its exact bytes.

Signed by OpenAI Codex GPT-6 `/root/heat_audit` under Li Botao, 25 December 2026 UTC.
