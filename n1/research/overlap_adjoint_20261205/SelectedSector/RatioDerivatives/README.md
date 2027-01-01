# Ordered physical derivatives of the Gaussian ratio exponents

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d43d277b7a9c45fa1666252d7d6ac62cb10027ca) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5daafe97a573e0376feb035f980c6e814d1cd5d8) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Actual.lean](Actual.lean) and [Band.lean](Band.lean) prove the numerical bound of (10.25) on the selected physical charts. The inputs include the admitted geometry, kernel costs, tagged active mask, frozen log bounds, admissible common samples and a nonzero sector value or raw sector derivative. Differentiate the exact complex coefficients at fixed Gaussian coordinates. The synthesis keeps the transposed window mean, full precision, symmetrized covariance, all intermediate fine coordinates and color choices, and the rightmost precision entry.

For fixed order $N$, direction weight power $P$ and $t_0\le tW$, let $\sigma$ be half the weighted window rate. Write $D$ for the chart rate in [Band.lean](Band.lean). The square-root envelope $p_\gamma$ is the [uniform ordered envelope](../RatioSupport/Scales.lean) with the constants of [Physical.lean](Physical.lean), multiplied by $\sqrt{(1+\mathrm{rate}(N,D))^N}$. [Chain.lean](Chain.lean) absorbs transporting the derivative weight across each residual edge before multiplying by the tail. The derivative rate does not grow with the length of the ordered word.

[Raw.lean](Raw.lean) proves existence of the actual successive derivatives in the original order. For $n\le N$, centering the raw generators at the projected start gives

$$
|\partial^n c_\gamma|\le p_\gamma^2,\qquad
|\partial^n\phi_\gamma(Z)|\le p_\gamma^2
\left(1+\sum_{i\in\mathrm{end}(\gamma)} Z_i^2\right).
$$

The sum runs over occurrences, counting an equal endpoint twice. An arbitrary center contributes the $n$th power of its direction weight at the start. The scalar bound holds for all $\lVert\beta g^2\rVert\le D_0$ and $g\ge c g_0$, with $c>0$, at sufficiently small positive $g_0$ and $r\ge \log^2(g_0^{-2})/2$. For fixed integer $H\ge0$ take $S_\gamma$ to be the union of radius $Hr$ neighborhoods of **all** entries of `ratioFullReads`. [Sites.lean](Sites.lean) gives summability and, for every site $y$ and fixed $\alpha\ge0$,

$$
\sum_{\gamma:\ y\in S_\gamma} e^{\alpha d_r(S_\gamma)}p_\gamma
\le e^{-\sigma r/400}.
$$

The scalar threshold precedes the period, injection and chain choices. Uniformity across stages requires common admitted scalar bounds. Masks and discrete choices are held fixed. The theorem does not identify every history or selection dependency with these halos, move a derivative through the Gaussian integral, prove differentiated (10.27), or close the regular and forced RG hierarchy.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RatioDerivatives
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,293 upstream and 13 local modules use 101 library imports. Replay counted 10,974 constants, 5,169 named roots including 38 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `1912159b8effb897191e59c56f204a167bf22a91b1577524a3e8ceed435b9abd`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
