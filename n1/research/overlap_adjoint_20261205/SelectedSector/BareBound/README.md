# The interacting vacuum law and bounded Borel sources on a tree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/257760914e9a5d25f0ddfcf4a17991a9b6ed7c0e) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c54e7ddff4be778793f27197db0063d3041df297) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For November §§7.1, 11.1 and 12.1, [Square](Square.lean) sums the Cauchy product of the original sign series when summable. [Contraction](Contraction.lean) also treats Mathlib's nonsummable case, where the totalized series is zero. [Mass](Mass.lean) separately applies genuine U01 convergence on nonzero gauge support. Both the massive Dirac and Majorana matrices have operator norm at most $\max(1,|m|)$ on every configuration.

[Dominated](Dominated.lean) integrates the undivided word when the product of the row bounds is integrable against the gauge weight. With $N$ physical slots, $k$ ordered rows bounded by $B_i$ and $r=(N-k)/2$ for an allowed word, the finite [numerator estimate](Finite.lean) is

$$
\frac{N!\max(1,|m|)^r}{2^r r!}\left(\int |\mathrm{gaugeDensity}|\,d\mathrm{linkMeasure}\right)\prod_i B_i.
$$

The parity and oversized zero branches are included. [Sections](Sections.lean) proves integrability for **every** fixed array on either side, and both Fubini orders. [Requests](Requests.lean) applies this to the actual massless finite source functional with the [original microscopic rows](Rows.lean), including arbitrary mixtures and Borel restrictions. General rows are evaluated on the restored field and rotated by the common frame.

[Positive](Positive.lean) uses U02 flat invertibility, charge orientation and the original massless positivity theorem. For even $n\ge2$, $0\le m\le1$, the original denominator is real and strictly positive. At positive mass, a vanishing real vacuum weight forces the gauge weight to vanish. The [retained integral](Retained.lean) has this same value. [Disintegrate](Disintegrate.lean) proves that the full normalized interacting vacuum becomes the product of independent tree Haar and the normalized retained marginal. No pointwise Pfaffian is divided out.

The 31 added Ward 4.32 inputs are checked against the [input tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/257760914e9a5d25f0ddfcf4a17991a9b6ed7c0e/n1/research/target_ward_calibration_20261231/research/XuGap). The staging function adapts proof syntax in 16 modules and appends 309 public theorem and lemma audits. The trial initially failed strict warning checks for unused tactics and renamed Mathlib lemmas. Only checked corrections appear in the compatibility table. The factorial bound is volume dependent. This result makes no claim on moving likelihoods, random trees, conditional jet prices, uniform limits or the U1 grade.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/BareBound
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,712 upstream and 20 local modules use 121 library imports. Replay counted 14,736 constants, 6,809 named roots including 70 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `ce54d8ccd75469f357bd4f25e8141afa8737750c77eb2af73ef7935ece14f274`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
