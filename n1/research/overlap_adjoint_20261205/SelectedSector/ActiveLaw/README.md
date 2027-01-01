# Gaussian substitution on the active links

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4bdff3a074a465441289e6523b64efb74c4bf636) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/69c24442b208a843c6c9137428a7fb40ec61fdfd) · [Internal AI review](REVIEW.md).

[November §§10.4 and 11](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Physical theorem](Actual.lean) · [Measure and insertions](Results.lean) · [Determinant expansion](../WindowLog/README.md).

## The affine factor of (11.2)

Fix the selected data of [WindowLog](../WindowLog/Actual.lean). Let $n_a$ count regular real coordinates. [Restriction](Restriction.lean) drops the identity block from determinants and commutes inversion with active restriction. [Inherited](Inherited.lean) identifies the mean and covariance with the original column definitions on this carrier. The reference probability law $d\gamma_C$ is the original normalized Gaussian with precision $(C|_{\rm active})^{-1}$.

For a strongly measurable insertion $F$ into a complete real normed space, [Observable](Observable.lean) proves equivalence of weighted integrability on both sides. When integrable,

$$
\begin{aligned}
\int e^{-\|La+f\|^2/(2g^2)} F(a)\,da
&=(\sqrt{2\pi g^2})^{n_a}\sqrt{\det C}
\int e^{-\|L\bar a+f\|^2/(2g^2)
+j_{\rm res}^{\,t}Z+\frac12 Z^t(C^{-1}-A)Z}
F(\bar a+gZ)\,d\gamma_C(Z).
\end{aligned}
$$

Here $f$ denotes the unchanged affine constant of the selected rows. [Tilt](Tilt.lean) evaluates the quadratic correction by the convergent ordered series with terminal $A$. [Density](Density.lean) proves equality of measures. [Partition](Partition.lean) obtains the exact Gaussian denominator by a real linear change of variables. At $g>0$ the mass on the left with insertion one is

$$
(\sqrt{2\pi g^2})^{n_a}\sqrt{\det A^{-1}}\,
\exp\left(-\frac{\|L(-A^{-1}j)+f\|^2}{2g^2}\right)>0.
$$

[Finite](Finite.lean) proves finiteness and strict positivity on both sides. [Normalized](Normalized.lean) divides by these masses for the same observable.

## Scalar comparison

[Factor](Factor.lean) counts three coordinates per live link and partitions the non-tree links into live and frozen. For positive input $j(0)$, $s_g=(\sqrt{2\pi g^2})^3j(0)$. [Scalar](Scalar.lean) extracts the logarithmic remainder (11.4) assuming positivity of the reference Gram. The physical specialization uses unit fields and empty seeds with the same geometry, tree, policy and kernels.

The radius condition is still required at the sector radius. Positivity and tree independence of the flat reference, the Haar chart law, the full interacting blocked measure, dependency sums for the ratios, and the history-uniform hierarchy remain open here. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the two named Lean compatibility edits in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ActiveLaw
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 1,081 upstream and 17 local modules use 100 library imports. Replay counted 9,820 constants, 4,558 named roots including 68 local, and 45 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `cbbb19f4b6f7b8096b7618f89721352f285cfbf404794fd8260e767da188736d`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
