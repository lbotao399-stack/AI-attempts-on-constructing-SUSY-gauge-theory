# Fewer mass coefficients for physical gluino words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d1d4494c64e10b6bae95d992ffcef178a1b4153c) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/88104f933513a5631974de790a5c426a937166a9) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For $0\le\beta$, use the actual polynomial $p$ and its integrated mass coefficients $Z_j$ from [MassPolynomial](../MassPolynomial/README.md), with even side $n\ge2$. At fields of nonzero gauge density the polynomial $p$ has value one at mass one, and every divisor has the sign property proved there.

## A balanced split

[Transfer](Transfer.lean) treats a divisor $q$ of $p^2$ for which every nonconstant divisor contains a factor of degree one or two. Factor $q=xy$ with $x,y$ dividing $p$ and minimize the larger degree. If $\deg x>\deg y+2$, write $p=yw$ and split $x$ between $y$ and $w$. The part falling in $w$ has positive degree. Move one of its factors of degree at most two from $x$ to $y$. Both new degrees are strictly less than $\deg x$, contradicting minimality. Thus

$$
2\deg x\le\deg q+2,\qquad 2\deg y\le\deg q+2 .
$$

Apply the result twice to the product of Gram factors for $k$ discarded modes. This is a divisor of $p^4$ of degree at most $2k$. Each resulting divisor of $p$ has degree at most $\lfloor(k+3)/2\rfloor$.

For a splitting $p=xy$, normalize the two factors by multiplying them by $y(1)$ and $x(1)$ respectively. The product stays $p$ and both factors have nonnegative coefficients. For $0<m\le1$ the partial sum through $\deg x$ dominates $m^{\deg x} x(1)y(0)$. [Fourth](Fourth.lean) multiplies the four inequalities. [Integrated](Integrated.lean) takes the fourth root and integrates with no loss in the constant.

## Physical rows

Let $a$ be the original spacing, $0<a\le1$. Use $m=a$ in the bound, keeping the actual observable and denominator at mass zero. For each of the $k$ smeared gluino positions bound $a^2\|f\|_2$ by $B_i$. At every remaining equation position bound $a\sqrt a\|f\|_2$ by $B_i$. The test array $f$ may depend on the position and field. Use bounded Borel rows. [Path](Path.lean) gives

$$
\frac{\int |W|}{Z_0}
\le
\left(\sum_{\substack{0\le j\le\lfloor(k+3)/2\rfloor\\\mathrm{mass\ powers}}}
\frac{Z_j}{Z_0} a^j\right)
\prod_{i\in\mathrm{source\ positions}} B_i .
$$

Here $W$ is the full undivided massless word with gauge density, integrated against product Haar. The displayed normalized absolute integral already bounds the modulus of the physical request. For the [forcing event](../ModeProduct/README.md), include the path density and multiply the right side by $e^{-t}$. For zero unrestricted rows the earlier exact vacuum estimate is at least as strong. The finite reduction provides no cutoff-uniform estimate of the displayed sum or proof of (12.9). No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/BalancedMass
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,035 upstream and 4 local modules use 128 library imports. Replay counted 19,850 constants, 8,132 named roots including 27 local, and 53 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `cfe57ed148c77dddce8bf3089871cf78dbb92085fe11f90f0671d670a8398bca`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
