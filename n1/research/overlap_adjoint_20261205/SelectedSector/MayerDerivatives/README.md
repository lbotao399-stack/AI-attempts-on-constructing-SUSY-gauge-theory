# Joint fourth norms of differentiated physical ratio factors

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ed11843631ea79fea1a18ee46b3927eb9bb9eed0) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8e29470786ab7ff25c66806baf4cc1f0868e6797) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Actual](Actual.lean) and [Band](Band.lean) prove both derivative versions of (10.27) for the admitted selected rows of [RatioDerivatives](../RatioDerivatives/README.md). At fixed Gaussian coordinates write $p_\gamma$ for its square-root envelope, $P_\gamma(Z)$ for one plus the sum of the endpoint squares with multiplicity and $F_\gamma=\exp(\phi_\gamma)-1$. The [scalar proof](Scalar.lean) keeps the same positive majorant after taking any of the indicated derivatives,

$$
|\partial^n F_\gamma|\le s_\gamma^n p_\gamma\exp(2p_\gamma P_\gamma(Z)).
$$

Here $s_\gamma$ is the [order cost](Share.lean) $(N+1)\,\mathrm{expense}(N,\exp,0)$ times the spatial direction weight at the projected start. The [continuity theorem](Continuity.lean) varies the Gaussian coordinates as extra arguments, giving them zero velocity in each derivative.

For any finite injection of distinct labels and one joint real centered Gaussian with positive definite covariance bounded above by $K I$, [Whole](Whole.lean) and [Separate](Separate.lean) give

$$
\begin{aligned}
\left\|\partial^n\prod_\gamma F_\gamma\right\|_4
&\le \left(\sum_\gamma s_\gamma\right)^n\prod_\gamma e^{2+8K}p_\gamma,\\
\left\|\prod_\gamma \partial^{k_\gamma}F_\gamma\right\|_4
&\le \prod_\gamma s_\gamma^{k_\gamma} e^{2+8K}p_\gamma .
\end{aligned}
$$

In the first line one raw ordered list has $n\le N$. In the second each factor has its own order $k_\gamma\le N$, list and origin. The theorem includes zero orders, overlapping endpoints, coincident endpoints, and the empty selection. The physical marginal is the principal restriction of the symmetrized window covariance, taken before inversion.

[Incidence](Incidence.lean) obtains diagonal smallness from $32e^{-\sigma r/400}\le1/(2K)$. [Reserve](Reserve.lean) gives the [site control](../RatioGas/Control.lean) for $L e^{2+8K}p_\gamma$ at every fixed $L\ge0$ and output exponent $\alpha\ge0$, with allowance $e^{2+8K-\sigma r/800}$ after the coupling delay. This reserve concerns a fixed factor per label. The spatial rates above remain explicit. Differentiation of a moving Gaussian, exchange with an integral or infinite sum, history-dependent support identification and the interacting RG hierarchy are separate problems.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MayerDerivatives
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,306 upstream and 13 local modules use 101 library imports. Replay counted 11,024 constants, 5,205 named roots including 36 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `61109ea334ee4b669da596af16e9b99663fddb47d2046d88871b28b4d6adf051`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
