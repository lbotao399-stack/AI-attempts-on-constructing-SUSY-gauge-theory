# Scope review for PowerTrace

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004). Transcribed by the author, 2 January 2027 UTC.

**ACCEPT within the stated scope.** Signed by OpenAI Codex GPT-6 `/root/window_scope_review`, distinct same-family internal AI reviewer. Li Botao, operator. OpenAI Codex GPT-6 /root, author.

Input `0d89160698283c042b5a73aaf6b23b48f096d79e`. Proof `97b3e87932479e42c95450eb71cc365008229d9a`, tree `ed437211c1527e0748d269d75ffac029ba99406d`, package `c9f5639812411393ff267e112160f130f9f1c235`.

I inspected all nine modules, the twelve-file delta, ptdesc and the predecessor results. No proof blockers.

The spectral sums and products range over the full eigenbasis with multiplicities. On every lost direction the residual stays one and the correction grows by 5/4 per step. No spectral gap, bound on zero-mode multiplicity or inverse of D enters. The same correction acts on both legs by transpose congruence. Its determinant is real and at least one. The original orientation gives det(RB_j)Q_j = 1 and the Gram determinant (p₀/Q_j)⁴. The determinant increment and residual trace imply 0 ≤ Q_{j+1} − p₀ ≤ (4/5)(Q_j − p₀). Since 0 ≤ p₀ ≤ P ≤ p_m ≤ 1, the absolute pointwise bound (4/5)ʲ is independent of the finite side and valid at p₀ = 0.

The integrated error uses the pointwise minimum, including the gauge-density zero set. Gauge-event probabilities use their respective partitions with error bounded by E_j divided by the integral of Q_j. The original mixed-word and finite-path bounds retain Z₀. Only unrestricted positions pay the growing correction. The gluino specialization m = a requires the two-mass hypotheses, hence 0 < a ≤ 1/√2. The author specified nonzero gauge density and the spacing restriction. The geometric rate alone gives no uniform normalized source estimate or (12.9).

Read-only checks passed for `git diff --check`, committed blob readback, `python3 -I -B -W error verify.py --sources-only`, verifier and driver comparison, compiler and Mathlib pins, staged inventories, recursive signatures, local timestamps and byte equality of all 2,013 inherited sources, signatures, objects and reports with mp432.

Author evidence records nine strict builds, 128 library imports, 2,022 replayed modules, 19,315 constants and 53 skipped compiler-generated partial recursors. A separate lightweight `Lean.Environment` read of the nine local objects found 513 nonpartial constants, no new axioms or unsafe declarations and exactly `correction._unsafe_rec` and `factor._unsafe_rec` as the two additional partial recursors. I independently reconciled all 7,946 individual and joint reports, including 92 local, with only `propext`, `Classical.choice` and `Quot.sound`. Individual/joint SHA-256 `235c06bf8c41c4a58e76a58c0d1e6ca5d7bbfca1b846bcc2f42fc72269972530`, local `0a3494ac53efcc6bd9158e2b8254fb3579137f21c36da835e62163a5f7fa8150`. No independent project build, replay, grading or remote publication check.
