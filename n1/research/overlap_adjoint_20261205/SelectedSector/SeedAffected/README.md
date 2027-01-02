# Physical column costs and inner seed payment

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d8ce1e7958cc25619abbf012f04c53994ea4ef96) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3b855d3cf88c9c43df1acd78d4d85c0732cabc12) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For §10.2, (10.5), (10.9), (10.11)–(10.14), `joint` derives the remaining component loss bound used by SeedReserves. The left side sums the actual coarse loss plus the absolute values of the mismatch and signed defect. The third coarse branch uses $b_c$ itself. Its upper bound distributes $\max(0,b_c)/3$ over the six coordinates and uses $t'\le2t$.

Each affected row reads the fine and noise variables through the absolute physical $M$ entries and native doubled curvature coordinates. The coarse channel uses the same comparison boxes as the third-range witnesses. Fine and noise column prices use the respective $M$ row bounds, color multiplicities, path column sums and comparison-box entry and reuse bounds. `charge_rows` spends those prices only on assigned inputs above the two thresholds. Bounded inputs use absolute row sums. The actual Gram defect costs the identity plus the two absolute Gram products.

For $k$ coarse slots per site the $4r/5$ test gives at most $k\,3^4r^4m_{\rm large}$ affected anchors. At most $4k\,5^4r^4$ anchors per typed seed lie in the inner mask. The complement excludes the third coarse range and uses the local flat patch estimate. On the original $20r$ component and its $2r$ mask, `inner` consequently gives $2ct^2$ per typed seed from the six actual rows.

The explicit native and patch data, thresholds, comparison boxes and reuse, transport ranges, incidence and assigned-read closure, typed registration, and the displayed column and per-anchor inequalities remain hypotheses. In particular this does not construct the physical uniform $C_J L^{-2}$ column bound. Full stage realization, signed integration, RG and scoring remain open.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SeedAffected
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,546 upstream and 21 local modules use 101 library imports. Replay counted 13,178 constants, 6,086 named roots including 109 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `c45bc152a3df9e52794740f1db370c74c0b92896e7ce5567a759925330e295a2`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
