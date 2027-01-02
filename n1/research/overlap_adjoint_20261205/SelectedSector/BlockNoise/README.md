# Normalized shared-tag Wilson kernels through finite depth

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/434ab7d7a99cbb9503ca4487ae47f5e067eee4fc) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/037d78dccf19244884c42dda24304d77348cbffd) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the kernel of November §7.1. For each complete tag tuple, the fixed-predictor [bond product](Law.lean) has the form

$$
\frac{\exp\bigl(-\beta\kappa
  \sum_{e\in E'} r(V_e Q_e^{-1})^2/2\bigr)}
     {Z_{\beta\kappa}^{|E'|}}.
$$

Here $E'$ counts the positive physical bonds. [Single](Single.lean) proves strict positivity of the Haar partition and unit mass after right translation. [Mixture](Mixture.lean) evaluates the original raw predictor and the exact conditional bond weights on the **same** site and bond tuples. Its uniform-reference expression keeps each physical likelihood once. [Normalized](Normalized.lean) proves joint measurability and unit mass at each input.

[Raw](Raw.lean) requires the finite [path and site threshold conditions](../NativeTags/Route.lean), $\delta_Q\le1$, an eligible axial label at every failed site for each input, nonempty finite order, tag and box sets, nonzero sides and $\beta\kappa\ge0$. The output sections are continuous. At fixed output volume the lower and upper bounds are $(e^{-2\beta\kappa}/Z_{\beta\kappa})^{|E'|}$ and $Z_{\beta\kappa}^{-|E'|}$. [Composition](Composition.lean) preserves the last step's two bounds and [Iterate](Iterate.lean) proves equality to successive integration at every output.

[Chain](Chain.lean) builds a nonempty finite composition solely from these raw transitions. For any such composition, with $P$ its density and $f$ an integrable incoming mark in a real Banach space, [Preserve](Preserve.lean) and [Contract](Contract.lean) give

$$
\int dV\int dU\,P(U,V)f(U)=\int dU\, f(U),\qquad
\int dV\left\|\int dU\,P(U,V)f(U)\right\|\le\int dU\,\|f(U)\|.
$$

[AllDepth](AllDepth.lean) applies this to one common composition for the massless U01 undivided ordered requests with bounded Borel rows and the actual real U02 vacuum for even input side at least two. Integrating the two outputs recovers the exact original numerator, denominator and functional. The coarse vacuum is strictly positive at **every** output, including for original masses between zero and one. No pointwise Pfaffian division occurs.

A direct elaboration of the joint density exhausted the standard limit. Separate coordinate proofs give the checked result. This finite forward argument leaves the actual geometric registration and fallback proof, tree and gauge covariance, reverse moving-field analysis, and the regular and forced multiscale estimates of (12.9) open. It proves no continuum limit or grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/BlockNoise
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,776 upstream and 18 local modules use 125 library imports. Replay counted 15,245 constants, 6,996 named roots including 64 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `132f4a50f85797ec725f21ef0af2cfd2a4ad75056e478306cf9f29fbc6369c57`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
