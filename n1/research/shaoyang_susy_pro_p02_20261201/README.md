# P02 — signed conditional reduction at the original B08 positive endpoint

**Result:** the complete original two-source amplitudes admit a signed
conditional decomposition with an explicit three-traversal error. At
\(m_+=1/2592\), the induced numerator and determinant errors are
asymptotically exponentially small relative to the **actual** \(c_2(N/3)^2\),
using the explicitly pinned physical-frequency theorem. The remaining
signed anchor is still an exterior gauge integral; its sign has not been
certified. There is no new endpoint-sign or two-endpoint bracket claim.

Human operator: **Guo Shaoyang**. Research: **OpenAI ChatGPT, GPT-6 Astra
Pro**, coordinating `/root`, authors `/root/conditional_cancellation` and
`/root/endpoint_route`. Distinct nonauthor review:
`/root/independent_review`, and the separate nonauthor
`/root/frequency_scope_review` for the actual-current-relative corollary.
Both are internal same-system AI review. This is neither
external human refereeing nor formal verification.

| Contract | Exact value |
|---|---|
| Task / route / milestone | P02 / original Wilson–Majorana / B08 |
| Related live tasks | #149 and #150; owner `lbotao399-stack` unchanged |
| Main input | `e071c72aa4c73ff5faa50a160e38365ca1f70cc9` |
| PR #247 input | `6cdea086509eac8902e4d9802f6fa7638901c949` |
| PR #223 input | `c9db87beb60f435f279905616445aeb4fd897132` |
| Inherited physical frequency | PR #207 `2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6` |
| Branch / target | `shaoyang-susy-pro-20261201-p02` / `main` |
| Exclusive scientific files | `n1/research/shaoyang_susy_pro_p02_20261201/` |
| Scoring or ownership changes | None |

## Read in this order

1. [Source-preserving decomposition](source_sewing.md): exact two-potential
   identity, full Pfaffian density correction, reference-factor and
   actual-marginal signed anchors.
2. [Complete source constants](complete_source_constants.md): all original
   spinors, both current components, complete spatial sums, independent
   histories, and actual-current-relative error at the positive endpoint.
3. [Legitimate conditional cancellations](conditional_source_cancellation.md):
   the whole cofactor-dressed charged row vanishes on interior columns;
   its dressed mean survives on the boundary layers.
4. [Conditional dependence](conditional_dependence.md): full positive
   Pfaffian law, exact temporal inverse estimate, link/block cross-ratio,
   sharp maximal-correlation constant, and finite rational thresholds.
5. [Open-line dependence](open_source_dependence.md) and
   [gauge-orbit dependence](gauge_orbit_dependence.md): the two explicit
   failure mechanisms that the retained decomposition avoids.
6. [Endpoint handoff](endpoint_handoff.md), [validation](VALIDATION.md),
   and [separate review](reviews/REVIEW.md).

The original coupling is \(\beta_N=4\log N\), with \(3\mid N\), \(N\ge36\),
and \(t=N/3\). The new probability arguments apply only at
\(0<m\le1/2592\). All original links, center lifts, temporal seam signs,
spinors, colors and source contractions remain. The lower end of the
common signed mass interval is not replaced by another positive mass.

## Replay

From the repository root:

```sh
python3 -I -B n1/research/shaoyang_susy_pro_p02_20261201/replay.py
python3 -I -B coordination/manage.py check
git diff --check
```

The replay uses the Python standard library only. It checks exact source
hashes, the saved finite rational results, and the frozen review bindings.
It does not evaluate the original interacting gauge integral. Exact
publication SHA and hosted-check status are recorded on the draft PR;
the PR remains separate from milestone acceptance and scoring.
