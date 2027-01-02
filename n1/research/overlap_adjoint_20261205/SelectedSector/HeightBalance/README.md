# Joint height bounds on the original massless law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9fe067395dbb224d10f05f0e051c78f4e9145c58) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/572d606b74c6a92821dd6284c4f3183869fc2689) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Consider $k$ physical rows at the actual spacing $a>0$. Use smeared gluino rows at positions $i\in s$ and massless equation rows elsewhere. At each position require a measurable test $f_i$ with $a^2\|f_i\|_2\le B_i$ wherever the gauge density is nonzero. Write $x_i$ for the singular height at position $i$ in an [ordered assignment](../HeightLabels/README.md).

## A joint condition on heights

For a measurable complex multiplier $w$ of the gauge field and height tuple, require at every nonnegative tuple on this support

$$
|w|\prod_{\substack{i\in s\\\mathrm{gluinos}}}\sqrt a
\prod_{\substack{i\notin s\\\mathrm{equations}}}\sqrt{x_i}
\le M
\prod_{\substack{i\in s\\\mathrm{gluinos}}}\sqrt{x_i}
\prod_{\substack{i\notin s\\\mathrm{equations}}}\sqrt a ,
\qquad M\ge0 .
$$

[Rows](Rows.lean) uses the projected test norm in every position. The gluino costs $\sqrt a/\max(r,\sqrt{x_i})$ and the equation costs $\sqrt{x_i}/\sqrt a$ relative to that physical test norm, at every positive comparison floor $r$. [Absolute](Absolute.lean) compares their product before removing the floor and summing over spectral assignments. The inequality uses no division by a vanishing height.

## Normalized bound

[Physical](Physical.lean) keeps the original massless law and denominator on every even side at least two. The normalized integral of the weighted absolute sum and the modulus of the normalized weighted integral are each bounded by

$$
 M\left(\text{pairing count at degree }k\right)
 \prod_{i\in\mathrm{source\ positions}} B_i .
$$

A gauge event retains the corresponding massless vacuum fraction. Under the stated conditional path law a measurable event forcing height at least $t$ gains $\exp(-t)$.

[Limit](Limit.lean) takes the indicator of the closed region defined by the displayed product inequality with unit multiplier. It includes equality, even if both products vanish. The selected and complementary terms recover both the signed original word and the full sharp variation exactly. For fixed degree and row types, with common norm bounds, the normalized selected variation tends to zero along any actual stages with $M$ tending to zero.

This condition allows the costs at different positions to compensate. General unrestricted low heights on the complementary region remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/HeightBalance
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,069 upstream and 4 local modules use 128 library imports. Replay counted 21,124 constants, 8,453 named roots including 36 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `d85020072e953dfe24e9e68bdba354fb8cbe3f3d4b4d28038a644095878bbd7a`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
