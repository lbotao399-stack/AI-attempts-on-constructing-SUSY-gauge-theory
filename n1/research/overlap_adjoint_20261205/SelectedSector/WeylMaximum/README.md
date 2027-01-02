# The exact two-source maximum for opposite Weyl chiralities

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/700dd806223ab88f653ac176810a0cad0d862f81) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9ee4564f0158c8a464a582ba3572d617bb1d93a2) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the [original smeared gluino tests](../MeasurableMaximum/README.md) on an even lattice of side at least two, with spacing $a>0$, $\beta\ge0$ and massless partition $Z_0$. Each Borel row may depend on all links and satisfies $a^2\|f_i\|_2\le1$ pointwise. Require $f_1\Gamma=f_1$, $f_2\Gamma=-f_2$ for the grading $\Gamma$. The singular values allowed at position $i$ are at most $b_i$. Write $\sigma$ for the least singular value of the overlap at the given field.

On any gauge event $E$ the three maxima coincide. Take the modulus after integration, integrate the modulus, or first sum the absolute values over both independent ordered height labels and then integrate. With the original normalization each maximum is

$$
 \frac{a}{Z_0}
 \int_{E\cap\{0<\sigma\le\min(b_1,b_2)\}}
 \mathrm{gaugeDensity}(\beta,U)\,
 \mathrm{vacuum}(U,0)\,
 \frac{\sqrt{1-\sigma^2}}{\sigma}\,dU .
$$

Here $dU$ is product Haar. The massless vacuum is the oriented real Pfaffian. One bounded Borel family attains all three maxima on every event with a nonnegative real signed value. On the full field space the signed integral is the original U1 source functional. The formula assigns zero to a singular field by the [ordered cofactor identity](../TwoCofactor/README.md).

[Least](Least.lean) identifies the common row constraints and measures the least height by a projection trace. [Negative](Negative.lean) bounds the odd response by the displayed factor and produces a unit vector of negative chirality at the least height when the bound is positive. The conjugate response lies at the same height with positive chirality.

[Integral](Integral.lean) normalizes that response and applies compact measurable selection. [Sharp](Sharp.lean) uses the independent sign symmetries for each spectral cell and Parseval. At two positions the pairing count is one. A triangle inequality in the other direction gives attainment of the absolute variation. The absolute value retains all contractions within a given pair of labels.

The maximizer need not be a prescribed continuum test. The uniform low-tail and the all-degree supplier remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WeylMaximum
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,096 upstream and 4 local modules use 128 library imports. Replay counted 22,973 constants, 8,796 named roots including 57 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `be6935c064b113906d4dd3b0bc3dfa490afbf70a36de2565c212cbc618a35ea8`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
