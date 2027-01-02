# Fourfold Gram multiplicity and the shrinking two-row window

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a635a057ab7ca473d05e65afc50c2e9e9cc02751) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/65d54d03dd5f501d9e9725fa3e6eb4c86aa6a9ac) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Take the original massless adjoint overlap $D$ on an even box of side $n\ge2$ at $\beta\ge0$. At each link configuration of nonzero gauge density, every spectral subspace of $D^\dagger D$ has dimension divisible by four.

## Multiplicity

Let $p$ be the ordered Pfaffian in the mass variable and let $\lambda_i$ be the Gram eigenvalues, including repetitions. By [mass reflection](../AdjointIndex/Parity.lean), $p$ is even. [Counts](Counts.lean) proves
$$
p(X)=q(X^2),\qquad
q(X)^4=\prod_{i\,\mathrm{Gram\ modes}}\bigl(\lambda_i+(1-\lambda_i)X\bigr).
$$
For $x\ne1$, translate $X$ by $-x/(1-x)$. The order of vanishing at zero of the translated product equals the multiplicity of $x$. The fourth power makes that order divisible by four. Subtracting the rank away from one from $12n^4$ includes the endpoint one.

## Shrinking windows

Write $\sigma$ for the smallest singular value and $M_k$ for [ModeProduct.density](../ModeProduct/README.md) with $k$ rows removed. [Windows](Windows.lean) gives, including $\sigma=0$,
$$
M_k=M_4(\sqrt{\sigma})^{4-k}\quad(0\le k\le4),\qquad
M_2=\sigma M_4,\qquad M_2^2=M_0 M_4 .
$$
At zero gauge density these density identities hold because all terms vanish. With lattice spacing $a>0$, link measure $dU$, and original massless denominator $Z$, the two attained common-window maxima for measurable normalized rows at threshold $t\ge0$ obey
$$
\frac aZ\int_{\sigma\le t} M_2\,dU
\le \frac ta\,\frac{a^2}{Z}\int_{\sigma\le t} M_4\,dU
\le \frac ta\,\frac{a^2}{Z}\int M_4\,dU .
$$
[Limit](Limit.lean) proves the comparison with the last expression and exhibits an unprojected four-row test attaining the factor after $t/a$. The same upper bound holds for the absolute variation of opposite-Weyl pairs resolved by independent heights. A uniform bound over the indicated unprojected adaptive four-row tests implies decay when $t/a\to0$. Proving such a bound on the interacting trajectory remains open. This implication concerns the specified low windows in U08–09. It leaves the uniform estimates and grades unchanged.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SpectralFour
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,248 upstream and 3 local modules use 130 library imports. Replay counted 25,346 constants, 9,659 named roots including 24 local, and 65 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `d8eb8bd8e9e567ca0934a1ab285265416a5fe00fb32e730e3c1676ba2c7a77fe`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
