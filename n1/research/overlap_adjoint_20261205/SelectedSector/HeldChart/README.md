# Holding the physical link fixed in the moving Gaussian integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c99d2b3b87e4fa912be715a5bad9eb21710cf64f) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ed593b2bc59ddc6f313e5fba45c6a25c25a5b812) · [Internal same-family AI review](REVIEW.md).

[Components §§3–4](../../overlap_occupied_components_dec24.md) · [November (12.6)–(12.9)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

## One held link

In the original [color basis](Basis.lean), the Lie matrix of the three real coordinates of $x$ is

$$
\begin{pmatrix}
 i x^2 & i x^0+x^1 \\
 i x^0-x^1 & -i x^2
\end{pmatrix}.
$$

Write $\exp(x)$ for its link exponential. [The local logarithm](Logarithm.lean) inverts this map on the protected sheet. At argument $u$ let $U(u)$ be the copied link, $\bar a(u)$ the mean, $g>0$ the comparison coupling and $Z$ the real Gaussian coordinate. For $x=\bar a(u)+gZ$ the [change](Affine.lean) to argument $w$ is

$$
\begin{aligned}
x'&=\log\big(\exp(x)U(u)U(w)^{-1}\big),&
Z'&=g^{-1}(x'-\bar a(w)),\\
\exp(x')U(w)&=\exp(x)U(u),&
\det\frac{\partial Z'}{\partial Z}&=\frac{j(x)}{j(x')}.
\end{aligned}
$$

Here $j$ is the density of the [original Haar probability](Haar.lean). [Averaging](Averaging.lean) fixes its value at zero. Its [pushforward](Probability.lean) uses [the factor $g^3$](ScalarMeasure.lean) per link. The two powers of $g$ in the tangent calculation cancel. Free Gaussian blocks are unchanged.

## Signed integral

The [observed set](Observed.lean) is exactly the moving image subject to the sheet condition. [Decoding](Decode.lean) returns the old variables of the hard decision. [Integrability](Integrable.lean) holds in both directions under the change of variables. Recovering the full-space integral requires the [inner support](Coverage.lean) condition.

For the supplied mean, copies, marginal and owner and path bounds, [physical_series](Physical.lean) proves integrability for all words and picks at fixed output on a common neighborhood. It gives the first real directional derivative of the signed moving integral. [physical_tails](Tails.lean) bounds centered derivatives through the specified order on the fixed chart. Extending the moving derivative result to all orders, supplying the actual physical inputs, absorbing the size costs and closing the all-depth construction remain separate. No score change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Use an absent stage directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/HeldChart
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

Staged and empty-stage trust-zero kernel replays agreed on 547 frozen and 55 local modules, 5,997 constants and 2,494 named roots including 224 local. Both skipped 32 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `510ae2a52db965df670602f8fb38c7348d96f400249960b1ee7689ca91e67eca`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
