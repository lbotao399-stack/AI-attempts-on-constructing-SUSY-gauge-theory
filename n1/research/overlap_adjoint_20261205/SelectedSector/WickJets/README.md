# Signed Wick derivatives from varying link paths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8d5e71f2f284982974c59186943174ddbfc0e9bd) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d6ffeec593bb61531e43199399bffcea4189aa23) · [Internal same-family AI review](REVIEW.md).

## The complete ordered table

Use [Components §§3–4](../../overlap_occupied_components_dec24.md) and [November (12.6)–(12.9)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For $n$ occurrences and the concatenated slot list, [the lifted table](Lifted.lean) uses one channel per slot. The receiver carries a scalar channel of physical value one. The contraction is multilinear on independent rows. A single table keeps the cross-occurrence pairs, destination tests, exterior sign and the power of $h$ for the output divided by that for the input. The [coefficient reading](Coefficients.lean) includes scalar occurrences. The exponential divisor is $n!$.

For each exterior output choose an independent unit-ball test of the multilinear map. The previous [absolute table estimate](../SignedRows/README.md) is independent of those choices, so it bounds the sum of the operator norms. Insert the varying rows only after this step. Let $D$ bound the common rate per coefficient and per row. The derivative of order $k$ costs at most
$$
  ((n+\mathrm{length})D)^k
  \frac{\mathrm{price}}{\mathrm{hold}} ,
$$
where length counts the concatenated slots and the right side sums over outputs. [Build](Build.lean) constructs the [held extension](../InteriorJets/Extension.lean). The argument changes on the held coordinates by the supplied [offset](Displacement.lean) divided by $g$, retaining every other coordinate. No derivative of a hard decision occurs.

## Link and inverse estimates

[Transport](Transport.lean) and [Readback](Readback.lean) retain the ordered link products, reverse steps, repetitions and seam factors. [Area](Area.lean) assumes a weak chart throughout the variation. For [Gram](Gram.lean) take $P^2=P$, $AP=A$, two-sided path bounds $d$ on $PB$ and $0\le q<1$ on $1-AB$, with a pointwise left witness for $P-BA$. With $D$ now the walk rate, at length exponent $\alpha$ require $\epsilon>0$ and $K\epsilon\le\alpha$. At $k\le K$ both endpoint sums of the entrywise derivative norms of
$$
 PA^*(AA^*)^{-1}
$$
are bounded by $[D(1+\epsilon^{-1})]^k d/(1-q)$. These are separate realization results. The final series theorems take the walks as inputs.

[PathJoint](PathJoint.lean) and [PathSeries](PathSeries.lean) spend $K\epsilon\le\alpha_0-\alpha$ in the path exponent. A walk rate $D_2$ then costs $D_2(1+\epsilon^{-1})\le C_1$. With span dependence $(1+\mathrm{size})^p$, the centered derivative of order $e$ uses moment $j+(p+1)e$. The real directional recursion for $e<K$ uses the top moment $j+(p+1)K$, a common neighborhood across words, fixed output, masks and pick sets. The chart, marginal and owner values are fixed. The path and coefficient extensions can depend on the word. Physical coherence, moving laws and closure of the integrated hierarchy still require proof. No grade change.

## Verification

Pinned Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Supply an absent stage path outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WickJets
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

Individual builds, the staged audit and a fresh empty-stage build passed at trust zero with fatal warnings. Each kernel pass replayed 429 frozen and 54 local modules, 5,280 constants and 2,070 named roots including 194 local. They skipped 32 generated partial recursors. Individual and joint reports agreed, SHA-256 `9f1fa5c184fa50a75734d09232885c5ce8c187ef51e8c892391f0756ea7f5eef`. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
