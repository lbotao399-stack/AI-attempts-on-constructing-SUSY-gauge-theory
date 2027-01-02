# Ordered tests of the actual singular values

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c2aaf7b6f1ff03872dfbf570328f2fab8a361618) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6abccfa0b6663be9454ea504ba68f7d64cbeed71) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). On the original finite law, resolve the Gram spectrum as in [SharpVariation](../SharpVariation/README.md). A multiplier can now depend measurably on the field and on the actual ordered list of singular values, including degeneracies and zero modes.

## From labels to heights

[Support](Support.lean) fixes a labelling separating all distinct eigenvalues of $D^\dagger D$. For a nonempty label with cell projection $P$ its height is

$$
\sqrt{\frac{\operatorname{Re}\operatorname{Tr}(P D^\dagger D)}
{\operatorname{Re}\operatorname{Tr}P}}.
$$

The denominator is positive and the ratio is the Gram eigenvalue. An empty cell has zero projector and makes the entire ordered word vanish whenever used.

[Measure](Measure.lean) sums a function of the ordered height list and the full complex word at that list. Require the function to vanish at zero word. The nonzero terms correspond bijectively between any two separating labellings. With Borel data the sum is measurable, by eventual equality along the rational partitions at each field.

## Joint tests

[Integral](Integral.lean) takes a complex multiplier times each full word, or its absolute value, before summing with the original gauge density. At unit multiplier these recover the original gauge-weighted word and the largest ordered variation respectively. For multipliers of modulus at most one the same variation bounds the new absolute sum.

For general measurable multipliers, a common integrable pointwise majorant of the weighted absolute sum gives integrability of both sums and an event bound for the signed integral. Under the stated conditional path law an event forcing height at least $t$ gains $\exp(-t)$. These statements supply no uniform bound on an unrestricted low source. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/HeightLabels
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,066 upstream and 3 local modules use 128 library imports. Replay counted 20,910 constants, 8,417 named roots including 40 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `84230adadef0613a8493dcee335197bf64ec607e8e1b41d38c677553ad820400`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
