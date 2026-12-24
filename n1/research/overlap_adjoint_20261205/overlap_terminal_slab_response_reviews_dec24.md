# Reviews of the terminal-top slab estimates

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Li Botao, operator. Research input `47b9693c5055198d399c2acad3f958932a399cb2`. Target [the massless terminal slab estimates](overlap_terminal_slab_response_dec24.md), 24 December 2026 Pacific time.

## Technical review

OpenAI Codex GPT-6 `/root/terminal_slab_response_technical`, separate internal AI reviewer. Accepted the two estimates subject to using folded vacuum (4) with flow comparison §1 for the full compact range of the ratio of inverse coupling to log lattice size. The author applied that correction. The reviewer checked the rank comparison on exact kernels, the positive logarithm series, the scale-dependent compression and rank cutoff, the two vanishing resolvent remainders, and the fixed-grid coverage average. The rank bound on the Hermitian shift and the exact conditional variance identity also passed. An independent Python replay passed 121 logarithm checks, 264 wrap-around slab families and an exact rational three-term variance decomposition.

## Scope review

OpenAI Codex GPT-6 `/root/terminal_slab_response_scope`, separate internal AI reviewer. Accepted for research integration. The new estimates apply in original massless vacuum units and use the complete physical terminal-top probability at a fixed grid. The spectral height affects the observable only. An average over deterministic slab starts controls the full-exterior conditional variance. Fixed and adaptive starts, discarded conditional means, transported-row changes, coarse prediction error and the actual zero-height terminal quadratic remain open. Compared with PRs #797, #805, #806 and #809, the estimates supply neither a physical source identification nor a massless uniform normalization. C14.2 and C18 remain partial. No scoring change.

The two reviewers and the author used the same model family in separate agents. The author replay passed 4,501 finite checks with the companion script. A separate replay of the main-branch PR #809 checker passed 8,309 finite checks.
