# No comparison mass keeps the balanced multiplier bounded

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bb759d501562abe7526e5bffca1866691c856c87) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/def2faa6103710ee96cb60e5bfd1d9d1c030089d) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the [oriented mass polynomial and its integrated coefficients](../MassPolynomial/README.md), on an even lattice of side $n\ge4$. Fix the physical side $L=na>0$ and any number $k>0$ of unrestricted positions.

## Every coefficient

For a polynomial $p$ with $p(1)=1$, [Split](Split.lean) studies the coefficients of
$$
(1+X^2)p'(X)-p'(1)Xp(X).
$$

For $p=x+yX^2$, $x,y\ge0$, $x+y=1$, this equals $2y^2 X+2xyX^3$. For $p=X$ it equals $1$. The product rule preserves nonnegative coefficients of this expression for factors with nonnegative coefficients. The proof applies the product rule to every divisor with value one at one, first splitting the divisor and rescaling the two parts to preserve the product. A Gram factor with zero constant term is $X^2$ and is treated separately. This permits passage from the Gram product to its original fourth root, including zero modes.

At fields of nonzero gauge density the [trace deficit](../WilsonDeficit/README.md) gives [Adjacent](Adjacent.lean)
$$
p'(1)=\frac{12n^4-\operatorname{Tr}(D^\dagger D)}2\ge \frac{3}{49}n^4 .
$$
Take the coefficient of $X^{j+1}$ in the displayed differential expression and integrate over the original gauge law. [Jet](Jet.lean) gives
$$
\left(\frac{3}{49}n^4-j\right)Z_j\le(j+2)Z_{j+2}
\qquad (j\ge0).
$$

## Any positive comparison mass

Set $\ell=\lceil k/4\rceil$ and $c=3/(196\ell)$. Once $4\ell\le3n^4/49$, iteration yields $Z_{2\ell}\ge(cn^4)^\ell Z_0$. The [balanced sum](../BalancedMass/README.md) contains both its constant term and this term since $2\ell\le\lfloor(k+3)/2\rfloor$. For every $m>0$, [Limit](Limit.lean) uses the constant term when $n\sqrt m\le1$ and the other term otherwise, obtaining
$$
\left(\frac{\sqrt a}{\sqrt m}\right)^k
\frac{1}{Z_0}
\sum_{\substack{0\le j\le\lfloor(k+3)/2\rfloor\\\mathrm{mass\ powers}}}Z_jm^j
\ge c^\ell(\sqrt{nL})^k.
$$

Thus even allowing the comparison mass and coupling to vary with the cutoff, this multiplier tends to infinity. The original upper estimate used $m\le1$. The lower estimate holds for all $m>0$. It concerns the multiplier alone. It gives no divergence statement for the [capped factor](../CappedModes/README.md), for a quantity multiplied by shrinking test norms or for a physical observable. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MassGrowth
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,048 upstream and 4 local modules use 128 library imports. Replay counted 20,351 constants, 8,242 named roots including 32 local, and 54 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `99bfd55ff55339658513fc0428aa5234d6e8c86624eb055cfa5663e4dafbea36`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
