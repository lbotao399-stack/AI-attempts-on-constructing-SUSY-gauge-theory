# High gluino and low equation windows at zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1e843d3fef15de55d086d32f094bdffc782ed66e) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3cfeec3d713ae839708026aee96f2ac115bc899b) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Take the original one-link adjoint overlap at spacing $a>0$ on an even lattice of side at least two. Let $D$ denote this overlap and $\sigma$ a singular value. Fix an ordered list of $k$ measurable, possibly field-dependent tests $f_i$. On the support with nonzero gauge density require $a^2\|f_i\|_2\le B_i$. Assign each position its own threshold $t_i>0$.

## Costs on the original massless law

[Rows](Rows.lean) estimates the projected operators after the [change of basis](../ModeProduct/README.md). For any auxiliary floor $r>0$ use

$$
\frac{1}{\max(r,\sqrt\sigma)}\le\frac{1}{\sqrt{a t_i}}
\quad(\sigma>a t_i),\qquad
\frac{\sigma}{\max(r,\sqrt\sigma)}\le\sqrt{a t_i}
\quad(\sigma\le a t_i).
$$

[Original](Original.lean) applies these inequalities to the physical rows. The two choices and their bounds are

| Position | Projected row | Cost |
|---|---|---|
| $i\in s$ | $a^2\sqrt a f_i$ on $\sigma>a t_i$ | $B_i/\sqrt{t_i}$ |
| $i\notin s$ | $a\sqrt a f_iD$ on $\sigma\le a t_i$ | $B_i\sqrt{t_i}$ |

Since these costs are independent of the floor, optimization gives precisely the massless vacuum factor. At every field where this factor vanishes, so does the gauge-weighted word.

[Window](Window.lean) bounds the modulus of the actual normalized source functional by the product of the costs. For the [integrated variation](../CellMeasure/README.md) divided by the same partition function, multiply this product by the pairing count at degree $k$. This holds for every further finite Borel partition. Under the specified conditional path law, an event forcing height at least $z$ gains $\exp(-z)$.

## A shrinking low window

[Limit](Limit.lean) permits the lattice, period, tests and partition to vary at every stage, with a common list of norm bounds. Keep all gluino thresholds bounded below by positive constants and the equation thresholds bounded above. If a single equation threshold tends to zero, both the cutoff functional and normalized integrated variation tend to zero. The estimate retains the square root of that threshold.

An unrestricted low gluino does not carry the equation factor $D$. Its general low-tail estimate and the interacting source hierarchy remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SpectralWindows
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,059 upstream and 4 local modules use 128 library imports. Replay counted 20,700 constants, 8,346 named roots including 28 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `597f75e50d8a98a409dc198d5624c2495c49be6a8c01c427decb3a723089668f`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
