# Exact even-degree maximum of the ordered word

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5cb9fec2dea12aa7feb3f4ecf9defd9a0c032062) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f37d0aec387e053edebd1b40c5ffa3defddd7395) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Fix an original massless configuration with nonzero gauge density. Let $D$ be the overlap, $N$ the slot count and $\lambda_i$ the eigenvalues of $D^\dagger D$ in increasing order with multiplicity, numbered from one. For every even $k\le N$, the ordered undivided word satisfies

$$
 \max_{\|F_i\|_2\le1}\left|\mathrm{fieldWord}(F)\right|
 =\prod_{\substack{k<i\le N\\\mathrm{Gram\ modes}}}\sqrt[4]{\lambda_i}.
$$

[Product](Product.lean) evaluates the Pfaffian with the original pairing orientation. In [paired coordinates](../SkewPairs/README.md) the first $k$ coordinate rows remove exactly $k/2$ pairs, leaving a Pfaffian whose norm to the fourth power equals the remaining Gram product.

[Heights](Heights.lean) sorts the Gram diagonal and identifies this product with the fourth power of the [optimized bound](../ModeProduct/README.md). The combined unitary intertwines every real scalar function of the Gram matrix with its sorted diagonal, including indicators at repeated eigenvalues.

[Actual](Actual.lean) takes the first $k$ rows of the adjoint of this unitary in the original slot order. All have unit length. The ordered congruence preserves the absolute value and each row lies at the corresponding singular height. This proves attainment even at singular fields and when the listed product vanishes. The maximization is pointwise over unrestricted rows. No fixed physical test family or uniform estimate follows from this step. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MaximumWord
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,082 upstream and 3 local modules use 128 library imports. Replay counted 21,660 constants, 8,601 named roots including 37 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `50e29b09abac3a2c75534d2f78bd49b94c3db02cc60b3cf19537419ab015624f`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
