# Ordered Gaussian ratio terms on the physical sector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/53bb5f5d9e1098072eed337fa1c51d03dd93f0f9) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e03437400023ec0b86d0d520db7cec704ef79f7a) · [Internal AI review](REVIEW.md).

[November §10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), §7.2 and §11. The first missing step after [ActiveLaw](../ActiveLaw/README.md) was the estimate on distinct native ratio terms under their joint Gaussian. [Actual.lean](Actual.lean) starts with the same selected rows and tagged support condition, including the nonzero ordered derivative alternative.

## Checked identities

* [Paths](Paths.lean), [Signed](Signed.lean), [Active](Active.lean) and [Exponent](Exponent.lean) sum each full list of intermediate link and color coordinates. At $\beta=g^{-2}$ the linear coefficient is $-g^{-1}(A\bar a+j)$ and the layer of positive length $n+1$ is $(-E)^{n+1}A/2$ with $E=AC-1$. The sum over lengths converges to the inherited active quadratic form of $(C^{-1}-A)/2$. Together with the affine constant this is the [actual exponent](../ActiveLaw/Tilt.lean) of (11.2).
* [Selection](Selection.lean) embeds an arbitrary finite injection into finitely many full layers. [Endpoints](Endpoints.lean) counts both occurrences of a repeated endpoint. [Decay](Decay.lean) and [Residual](Residual.lean) take square roots term by term, using the true transposed mean residual and symmetrized covariance residual.
* In the arguments of [Small.total](Small.lean), the full Gram and defect have exponential majorant costs $M,B$, the linear residual has cost $L$, and $S$ is the torus displacement sum bound at half the decay exponent. The uniform charge at each scalar endpoint is at most

$$
\sqrt{|-\beta g|L}+2\sqrt{|\beta g^2/2|}\,
\frac{\sqrt{B}S}{1-\sqrt{B}S}\sqrt{M}S .
$$

* [Marginal](Marginal.lean) and [Physical](Physical.lean) take the principal covariance of the same full window matrix and invert it after restriction. For every finite injected selection and its endpoint coordinates, [Mayer](Mayer.lean) and [Fourth](Fourth.lean) give (10.27) at order zero

$$
\left\|\prod_{\gamma}(e^{\phi_\gamma}-1)\right\|_{L^4(N(0,C_I))}
\le \prod_\gamma e^{2+8K}\sqrt{|\operatorname{coeff}_\gamma|},
\qquad K=\texttt{PhysicalWindows.absolute}+1/(2M).
$$

* [Band](Band.lean), [Exponential](Exponential.lean) and [Threshold](Threshold.lean) give a common numerical test at fixed controls for all $0\le t\le1$, $g\ge c g_0$, $c>0$, $|\beta g^2|\le D$ and $r\ge(\log(g_0^{-2}))^2/2$ once $g_0$ is sufficiently small. The proof pays $g_0^{-1}$ directly from half of the exponential. A fixed power of $r$ would fail to dominate the threshold in the §7.2 table. The selected sector and its window must satisfy their respective hypotheses at the physical radius.

## Scope and reproducibility

The native occurrence draft initially failed on universe levels, included instances, simplification and rewriting. The checker restricts its section variables to the universe of the original window roster, removes unused instances and applies exact, occurrence-checked proof edits. The unchanged draft and four other new upstream inputs are pinned in [sources.tsv](sources.tsv). No numerical definition is replaced. The chain is over the full matrix, including inactive identity completion.

This proves endpoint estimates at order zero. It does not identify every principal law as a pushforward, exchange arbitrary infinite regroupings, pay complete history support or supply differentiated Mayer bounds. The positive flat reference, Haar and all-history interacting RG inputs remain open. No grade change. The next step is to substitute these literal ratios and their inherited covariance into the generated component integral, preserving the owner and Wick data.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RatioWords
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 1103 upstream and 21 local modules use 101 library imports. Replay counted 10034 constants, 4643 named roots including 61 local, and 47 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `7006c861aa49b07f3904b6f381672f7518579f2465fcdb680dc2be1e0bbcd6cd`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
