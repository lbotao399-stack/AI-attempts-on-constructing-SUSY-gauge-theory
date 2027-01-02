# Nonnegative coefficients of the actual mass polynomial

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/67a4e98deb14a9d7a5aea7efb558a26dccda4eb2) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f63ae3bdc5f2a0ef81018ce4efd10f17f0c824c6) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the [same Gram spectrum and ordered Majorana word](../ModeProduct/README.md). Here $p_m$ denotes the real part of the actual finite vacuum at mass $m$, evaluated at a fixed gauge configuration. The conclusions about signs at a configuration require nonzero gauge density, even side $n\ge 2$ and the original charge orientation.

## Coefficients of the original partition

[Pfaffian](Pfaffian.lean) expands the original ordered permutation formula, including its divisor. The entries are affine in $m$. The result is a real polynomial with

$$
p_m^4=\prod_{i\in\mathrm{Gram\ modes}}\left(\lambda_i+(1-\lambda_i)m^2\right),
\qquad p_1=1.
$$

The identity on $0<m\le1$ determines the polynomial at all real masses. [Positive](Positive.lean) proves that every coefficient of $p_m$ is nonnegative. Indeed every real polynomial divisor of an interior quadratic factor is constant or a scalar multiple of the quadratic, since it has no real root. At the two endpoints the factors are $m^2$ and $1$. The property that every divisor has its coefficient signs aligned with its value at one passes to products by splitting divisors. Apply it to $p_m$ dividing its fourth power.

Write $Z_j$ here for the gauge integral of the coefficient of $m^j$, including the original gauge density. [Coefficients](Coefficients.lean) proves measurability by successive removal of the constant term and polynomial division by the variable. Every weighted coefficient is bounded by the gauge density. With $N$ the number of gluino slots, [Source](Source.lean) obtains

$$
\operatorname{Re} Z(m)=\sum_{\substack{0\le j\le\lfloor N/2\rfloor\\\mathrm{mass\ powers}}} Z_j m^j,\qquad Z_j\ge0,\qquad Z_0=\operatorname{Re} Z(0)>0 .
$$

Here $Z(m)$ is the existing denominator. No division by the vacuum at a field occurs. Coefficient positivity makes no assertion about the sign at negative mass.

## A finite number of coefficients for any fixed word

For $k$ unrestricted rows take $S$ to consist of $k$ smallest Gram modes. The factors on $S$ have product of degree at most $2k$ and value one at mass one. The constant term on the complement is the fourth power of the optimized product in [ModeProduct](../ModeProduct/README.md). Keep the terms from this constant term and all degrees of the first product. For $0<m\le1$ their sum bounds $m^{2k}\prod_{i\in S^{\mathrm c}}\lambda_i$ from above. [PartialSum](PartialSum.lean) and [Filter](Filter.lean) bound the retained part by the fourth power of the partial sum for $p_m$ itself. Thus

$$
(\sqrt m)^k\prod_{i\in S^{\mathrm c}}\sqrt[4]{\lambda_i}
\le \sum_{\substack{0\le j\le2k\\\mathrm{mass\ powers}}} [m^j]p_m\,m^j .
$$

The bracket extracts the indicated coefficient. Above the slot count the optimized product is zero. For $0<m\le1$, with $W$, $E$, $t$, the path density and row bounds as in [ModeProduct](../ModeProduct/README.md), the normalized absolute crossing integral is at most

$$
e^{-t}\frac{\sum_{\substack{0\le j\le2k\\\mathrm{mass\ powers}}}Z_jm^j}{Z_0(\sqrt m)^k}
\prod_{i\in\mathrm{source\ positions}} B_i .
$$

Omit the exponential for the original unrestricted integral. This is a finite-cutoff bound. Uniform control of the normalized low coefficients along the physical trajectory is a separate question. No proof of (12.9) or grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MassPolynomial
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,029 upstream and 6 local modules use 128 library imports. Replay counted 19,730 constants, 8,105 named roots including 71 local, and 53 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `b50e529d0e20e6db207715b167f93926461fd118ef9da899e8d475c3eefecc0d`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
