# Outer Haar and predictor averages at a fixed internal tree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/dd03c8761d09d5d7de77c6cd8a3b7419ecfbc015) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d4d02951781b7e88cd250c3d749aae23f76451ad) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For (12.5)–(12.9), pp. 152–156, [Actual](Actual.lean) integrates the signed whole-space result over the frozen links and both finite predictor assignment spaces, for a fixed tree and fixed frozen roster. Each link has the original probability measure `gaugeHaar`. The two uniform normalizations are the cardinalities of the full frame and bond assignment spaces, including empty rosters. The conditional likelihoods stay inside the integrand. [Tags](Tags.lean) separately proves that their retained product has mass one for measurable entries, even when the bond law depends on every frame.

[Prefixes](Prefixes.lean) uses nested intervals along the actual ordered word, common to the frozen sample. For each translated suffix [Component](Component.lean) requires the fixed-sample estimate [Combined](../SeedIntegral/Combined.lean) for the same uncut functions, with the displayed uniform prices. The cylinder can depend on the output and the frozen sample. At order zero the original density times each insertion must be jointly measurable in the sample and the original Gaussian argument.

The link turns compose by addition along a single direction. Difference quotients give measurability of the successive derivative sections from values alone. [Exchange](Exchange.lean) proves the translated derivative formula before each dominated differentiation. Thus the ordered derivative equals the frozen Haar integral of the two normalized tag sums of the signed returned jet integral. The inner jet and its integrated complex value are integrable at their respective stages.

[Result](Averaged.lean) retains the original unsplit bound, the estimates for each exact set of new edges, the sum of branch derivatives and both finite marked estimates for arbitrary real marking parameter. The joint output bound incurs no factor counting outputs, frame choices or bond choices. Absolute jets are bounded by iterated nonnegative integrals in the stated order. No exchange of the integration order for those jets is claimed.

The physical identification of all insertions, the uniform hypotheses along translated words, the internal tree distribution and tree-dependent rosters in §§7.1 and 11.1, full uniform (12.9), and regular and forced histories remain open.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/FrozenIntegral
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,597 upstream and 17 local modules use 101 library imports. Replay counted 13,600 constants, 6,222 named roots including 59 local, and 50 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `c7226d3a0c9090f44d51a5fbcb962ce5f413dea9c0a316f504b75c537067f03b`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
