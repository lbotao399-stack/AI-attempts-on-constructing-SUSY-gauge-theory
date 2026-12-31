# The normalized moving marginal in the signed series

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d6ffeec593bb61531e43199399bffcea4189aa23) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c99d2b3b87e4fa912be715a5bad9eb21710cf64f) · [Internal same-family AI review](REVIEW.md).

[Components §§2–4](../../overlap_occupied_components_dec24.md) · [November (12.6)–(12.9)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

## Relative density

For positive real covariance $A(w)$ at argument $w$ and complex $\beta$ with $\operatorname{Re}\beta>0$, use precision $A(w)^{-1}$. Let $Z(w)$ be the moving Gaussian position. Write $u$ for the original argument, $g$ for the comparison coupling, and $j_i(w)$ for the Haar factors. The [held density](Jacobian.lean) divides the normalized complex marginal by $g^{\dim}\prod_i j_i(w)$. [Real whitening](Whiten.lean) and the [partition quotient](Normalization.lean) give

$$
\begin{aligned}
\frac{\mathrm{held}(w)}{\mathrm{held}(u)}
&=\left(\prod_i\frac{j_i(u)}{j_i(w)}\right)
 \det\!\left(A(w) A(u)^{-1}\right)^{-1/2}\\
&\quad{}\times\exp\!\left[-\frac{\beta}{2}
  \left(Z(w)^t A(w)^{-1} Z(w)-Z(u)^t A(u)^{-1}Z(u)\right)\right].
\end{aligned}
$$

The determinant uses the positive real square root. At $w=u$ the quotient is one. The [original Gaussian](Generated.lean) supplies exactly $g^{\dim}\prod_i j_i(u)$ times the held density at $u$. [Relative cofactors](Cofactor.lean) and [the exponential bound](Density.lean) estimate order $e$ at the center by

$$
(\mathrm{jacRate}+\mathrm{rate})^e
\left(1+\sum_{\substack{i\\\mathrm{Gaussian\ coordinates}}}Z_i(u)^2\right)^e .
$$

The rates use the marginal entry derivatives, its inverse entries, position velocities and the protected Haar bounds in [Motion](Motion.lean).

## Varying the complete product

[Compulsory](Compulsory.lean) retains the original frozen factors. [Native](Native.lean) constructs the moving owner bound from row, mean, profile and determinant data. The energy uses $1-M^t M-N^t N$, the negative current square and the positive mean square. [Selection](Selection.lean) retains each selected linear or quadratic exponential minus one. A repeated endpoint contributes both incidences. No likelihood or profile is divided out.

[PathJoint](PathJoint.lean) retains the fresh-event and connected estimates through order $K$ for one common [Wick table](../WickJets/README.md). [PathSeries](PathSeries.lean) differentiates the signed integrated order-$e$ contractions for $e<K$. Its largest span moment is $j+K$ for initial moment $j$. A single neighborhood suffices for all words. The off-center integrable bound spends part of the real Gaussian decay. The centered estimate uses the original covariance. [Unsplit](Unsplit.lean) restores the full signed integral after summing the choices.

The theorem requires its geometry, support, path and incidence bounds, a fixed chart, an extension of the owner data and the specified motion. Physical realization of those inputs and uniform absorption of their costs into the all-depth bounds remain separate. No score change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Use a new stage path outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/KernelJets
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and empty-stage build passed at trust zero with fatal warnings. The replay covered 468 frozen and 79 local modules, 5,638 constants and 2,270 named roots including 242 local. It skipped 32 generated partial recursors. Individual and joint reports agreed, SHA-256 `2f16bf233da60c30ff1b92a043282c8105fb0623ecfb6d9561d0ffd598084f8f`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
