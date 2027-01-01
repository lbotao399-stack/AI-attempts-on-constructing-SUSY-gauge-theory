# Signed observed marginal and uncut free integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a53d8b4cd683f6cd36da57b1db0d9eac8d76b49c) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/926b4da0418f6fd89d54cb5eab6c1d840340d8ce) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For fixed ordered link directions, work with the physical integrand
\[
 p_{g^2 C(V)^{-1},\,\beta}(y)\,F_i(V,y)
        \prod_{\gamma}(\exp\phi_\gamma(V,y)-1).
\]
Here \(C(V)\) is the restricted covariance on the complete colour blocks, taken before inversion. The complex density uses its original partition. Each selected label appears once, with its original ordered intermediates and endpoint multiplicities.

* `Observe`, `Equivalence`, `Transfer` identify the moving observed region with the returned integral on a common ordered-word neighborhood. This includes integrability of the complex integrand. The change of variables keeps the \(g^{-3|s|}\) and reciprocal chart densities from (12.6) and the same \(\beta g^2\) after scaling. Eventual equality transports the nested regularity clauses and the successive derivative, including order zero.
* `Result`, `Sheet`, `Uncut` identify each derivative with the integral of its returned jet. Both the sum of the absolute jet integrals and the sum of the norms of the differentiated integrals are bounded by the same finite `MovingIntegral.Limit` with rate \(D_1+D\) and joint output budget \(B\). On the full Gaussian array with held coordinates the cylinder must be used and `Inner` must hold uniformly near the base point for every sample at which the insertion is nonzero.
* `Support`, `Localized`, `Hard`, `Free` establish the bound with a tail test on surviving centered jets. For each failed old block the insertion may vanish on a neighborhood depending on that sample and output. The distinct old blocks are charged together. Hard decisions on held links and free coordinates need measurability, a joint pointwise bound and the central event implication. They pay \(D_1=0\). With no held links the integral is over the entire array for arbitrary bounded measurable fixed tests when the old set is empty. Selecting old blocks still requires their event implication.
* `Stage` and `Actual` use the admitted intact sector, masks, compatible roster, common anchor, comparison band and site budget of the moving-ratio construction.

The held sheet alone does not identify an uncut hard test. The same group element can have several logarithm lifts. A displacement-sensitive protector must enforce inner support. General moving insertions still require their price and exclusion evidence. These finite integrated estimates leave the full mixed product, normalized history, (12.9), all-stage RG and U1 score open.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ObservedIntegral
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,369 upstream and 16 local modules use 101 library imports. Replay counted 11,299 constants, 5,398 named roots including 45 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `c365678ef73ab44cd9e4d7cbda11c443b3e7c4761cd50ff01b3e4a3fb7658209`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
