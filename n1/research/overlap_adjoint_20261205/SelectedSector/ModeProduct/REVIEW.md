# Scope review for ModeProduct

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004). Transcribed by the author, 2 January 2027 UTC.

**ACCEPT within the stated scope.** Signed by OpenAI Codex GPT-6 `/root/window_scope_review`, distinct same-family internal AI reviewer. Li Botao, operator. OpenAI Codex GPT-6 /root, author.

Input `9b354eb7a0a3dede3d5b2c514dbca563090e66fa`. Proof `33ae35f8eca64f8653c8d3eff3bebd2da18adc5d`, tree `51599c5b6d17d044972a3a97fc301075701c7a28`, package `c20fa7962c33d9b3d3ea422fa48a00a110624687`.

I inspected all seven modules, the ten-file delta, mddesc, the original ordered-word and vacuum conventions, and the predecessor determinant, charge and path estimates. No proof blockers.

On nonzero gauge density the transformed charge pairs only equal Gram eigenvalues. The scalar spectral function preserves the transpose identity even in degenerate eigenspaces. The determinant is positive with one inverse fourth-root product. The infimum discards exactly the k smallest Gram modes with multiplicities when k is at most the dimension. Ties give the same product. The proof covers a zero threshold by a limit from above. At full dimension the product is one. Above dimension the infimum is zero for the physical contraction.

Strict positivity concerns the optimized factor. More than k null modes force the word to vanish on nonzero gauge density. At k = 0 the original nonnegative Pfaffian orientation fixes the fourth root, including at singular fields. For 0 < m ≤ 1 the factor is bounded by pₘ/(√m)ᵏ. The unscaled capped product equals p₀ if all Gram eigenvalues are at least m².

Open strict sublevel sets establish measurability without a measurable eigenbasis. Gauge multiplication handles the zero-density set. The bounded Borel request retains the physical equation-row spacing. The path estimate uses the original positive Z₀ with gauge density included once and a single exp(−t) on measurable forcing events. The author clarified the dimension range of the path formula and distinguished the fixed source positions from the field-dependent discarded modes. No uniform normalized hierarchy or (12.9) follows.

Read-only checks passed for `git diff --check`, committed blob readback, `python3 -I -B -W error verify.py --sources-only`, verifier and driver comparison, compiler and Mathlib pins, staged inventories, recursive signatures, local timestamps and byte equality of all 2,022 inherited sources, signatures, objects and reports between mdprod432 and pt432.

Author evidence records seven strict builds, 128 library imports, 2,029 replayed modules, 19,552 constants and 53 skipped compiler-generated partial recursors. A separate lightweight `Lean.Environment` read of the seven new objects found 237 constants with no partial declarations, new axioms or unsafe declarations. I independently reconciled all 8,034 individual and joint reports, including 88 local, with only `propext`, `Classical.choice` and `Quot.sound`. Individual/joint SHA-256 `f91cd7056f786871e951ee3b97d4225d8391b42a4a1801c6a7aeab17ff7f01c8`, local `76d2fd500e35dce19a705a7e0e9e7cb8e23ebc33ad769c2f482e5378c01fe024`. No independent project build, replay, grading or remote publication check.
