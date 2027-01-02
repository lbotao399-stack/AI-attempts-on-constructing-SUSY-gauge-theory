# Positive native reserve and sharing in (10.11)–(10.14)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4f67419e0223961df325a456be2721b306d52d08) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3219ef16be03c5a2c75fed0883c0bb42fce75870) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The calculation here uses §7.2 and §10.2, in particular (10.5) and (10.11)–(10.14). In the original comparison band, `large` is the exact power $g_0^{49/50}$. For fixed constants, `late` proves the joint delay needed for the box comparison, patch size, affected-anchor cost, flag reuse and complementary loss. The relaxed selector uses the same logarithmic range as the native rows.

On one genuine six-row input, `gross` invokes the native lower bound with omitted-row closure and strong selector assignment derived from the strong-input geometry, diameter and cutoff. The surviving quarter of the fine linear reserve and the noise square cover the two physical sums in (10.14), a further $a t t_{\rm large}$ for each very large input, and three shares of $ct^2$ per paid test. Each medium coarse witness covers four incident sites. Each very large input can be charged at most $4J$ further flags, where $J$ is the comparison-box overlap. `actual` gives

$$
2ct^2\,\#\mathrm{seeds}\le \mathrm{rawOwner}.
$$

This conclusion requires the stated scale and floor inequalities, path, carry and label bounds in `Native`, actual typed witness registration, (10.5) boxes with bounded reuse, closure of strong reads and the remaining loss bound

$$
\mathrm{lossOwner}\le \mathrm{charge}+
H r^4 t^2 m_{\rm large}+U r^4 t\big((rt_{\rm large})^2+e^{-\sigma r}\big)\#\mathrm{seeds}.
$$

The left side includes the coarse loss, absolute mismatch and absolute defect on this owner. Its derivation, the geometric assignment and physical realization of the hypotheses, and the integrated hierarchy remain open here. No score change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SeedReserves
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,530 upstream and 16 local modules use 101 library imports. Replay counted 12,944 constants, 5,977 named roots including 52 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `8dc84c7f0c98784a442b2d71dd30c8a2b39e721f988197216a8ad53db2d44393`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
