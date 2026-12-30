# Construction of N=1 SU(2) super Yang-Mills theory from the lattice: long article

[construction.pdf](construction.pdf) presents the whole construction in one text for human readers: definitions, theorems,
proofs with their main estimates, and for every statement a line that says where it comes from. The short introduction is
`n1/research/reader_guide_20261230/` (PR #1996). The main article of the project remains `paper/main.tex` (PR #1639).
This text changes no claim, score or ledger entry.

What supports it:

- Chapter 2 (the lattice theory) is proved in the text. Lean proofs exist for a version with a finer gauge lattice.
- Chapters 3 to 13 are written arguments. AI systems wrote and reviewed them, no human expert has checked them. They are conditional on
  numbered Inputs, most of them from a manuscript of November 2026.
- The [integration step](../overlap_november_step_review_20261229/README.md) and its [extension to fixed order](../overlap_order_integration_review_20261229/README.md) were checked against the cited sections of the November manuscript.
- The full Lean statement `Paper.SuperYangMills` remains a separate formalization target.

Sources for the vacuum-energy argument in Chapters 11–14

- [The short-distance calculation, Theorems 1–4](../overlap_adjoint_20261205/overlap_running_witness_dec25.md) received a [mathematical review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/862#pullrequestreview-6509861606) and [acceptance after the scope correction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/862#pullrequestreview-6509990542). These AI reviews supersede the pending-review sentence in §10 of that note. The calculation uses smeared bilinears with disjoint supports.
- [The fixed-volume trace identity](../overlap_adjoint_20261205/overlap_trace_action_dec26_scope_review.md) and [the vacuum-energy comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/882#pullrequestreview-6512288511) use the hypotheses in the cited proofs. The [two-seam argument](../overlap_adjoint_20261205/overlap_color_seams_dec30.md) (#2010, merged after a review by another model family and the repairs it asked for) supplies the transfer to P. Chapter 13 gives the choice of constants for Lemma 1(b) and treats zeros before taking the logarithm. The trace calculation uses (16) of the [fixed-box proof](../overlap_adjoint_20261205/overlap_trace_action_dec26.md) before the infinite-volume limit.
- [The good-field estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/49243ccc9ccf1a8eff1eac5bb61312e8dfa7b951/formal/overlay/YM/CF/Toron/Margin.lean#L158-L188) belongs to the [separate Lean development](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/49243ccc9ccf1a8eff1eac5bb61312e8dfa7b951/formal/receipt.json). The construction criteria are in [the milestone workflow](../../milestones/workflow.md#1-what-100-means).

Difference from the main article: here the gauge field and the gluino live on the same lattice (see
Remark 2.18); the main article and the Lean files use a gauge lattice with half the spacing.

Files: `construction.tex` (main file), `pre.tex`, `ch01.tex` to `ch14.tex`, `appA.tex` to `appC.tex`.
Build: `tectonic -X compile construction.tex`.

Written by Claude Opus 5.6 (Anthropic) and agents of the same model. Local revisions to the supercurrent notation, sources and vacuum-energy argument by OpenAI Codex (GPT-6), at the request of Li Botao.
