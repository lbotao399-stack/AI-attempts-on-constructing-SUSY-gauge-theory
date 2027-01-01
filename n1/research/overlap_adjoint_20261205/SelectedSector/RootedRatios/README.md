# Uniform local comparison after the original affine normalization

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f85c7327950a49758bacb94718471ede219ec09d) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2a373bb3edd9c65f11254f8ef48186841507725c) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Let $\sigma$ be the spectral window decay in [Band](Band.lean), $K$ the covariance ceiling, and $L=e^{2+8K}e^{-\sigma r/200}$. At fixed admitted data, for all sufficiently small $g>0$ take $\beta=g^{-2}$ and an integer radius $r\ge(\log(g^{-2}))^2/2$. [Actual](Actual.lean) uses exactly the original tagged rows.

For $f$ measurable in at most $n\le e^{\sigma r/800}$ active real coordinates, write $F(z)=f(w+gz)$ with $w$ the actual window mean and $\nu$ the active window Gaussian. For $F\in L^{4/3}(\nu)$, [Decay](Decay.lean) gives

$$
\left|
\frac{\int e^{-\mathrm{squares}(x)/g^2}f(x)\,dx}
     {\int e^{-\mathrm{squares}(x)/g^2}\,dx}
-\int F\,d\nu\right|
\le \|F\|_{L^{4/3}(\nu)}e^{-\sigma r/400}.
$$

## Signed cancellation

For any excluded site set $D$ restrict the same [activities](../IndependentRatios/Activities.lean) to selections with support disjoint from $D$. Write $Z(D)$ and $J(D)$ for the resulting vacuum and inserted sums. Let $S$ include the radius-$r$ neighborhoods of the arguments of $f$.

[Reach](Reach.lean) uses only selected labels. [Table](Table.lean) proves uniqueness of the attached part and disjoint complement. With $A(Y)$ the full support of a selection, [Identity](Identity.lean) gives the absolutely convergent sum

$$
J(D)=
\sum_{\substack{Y\ \mathrm{attached\ to}\ S\\ A(Y)\cap D=\varnothing}}
w_F(Y) Z(D\cup A(Y)\cup S).
$$

[OneSite](OneSite.lean) applies the pointed estimate after removing the empty attached selection. [Deletion](Deletion.lean) inducts down from the fully excluded torus. For every $D,T$ this proves $Z(D)\ne0$ and

$$
\left|\frac{Z(D\cup T)}{Z(D)}\right|\le e^{2L|T|},
\qquad
\left|1-\frac{Z(D\cup T)}{Z(D)}\right|\le e^{2L|T|}-1.
$$

[Reserve](Reserve.lean) spends the spare cover exponent on the additional excluded sites. [Correction](Correction.lean) and [Physical](Physical.lean) give

$$
\left|\frac{J(D)}{Z(D)}-\int F\,d\nu\right|
\le \|F\|_{L^{4/3}(\nu)}(e^{3L|S|}-1).
$$

At $D=\varnothing$, [Observable](Observable.lean) restores the determinant-normalized affine integral. [Finite](Finite.lean) uses $|S|\le n(2r+1)^4$, and [Delay](Delay.lean) applies the smallness test at $\sigma/4,K+1$.

The translated norm can vary. These estimates concern the affine sector with fixed external data. Derivatives, variation across histories and the full interacting hierarchy remain open. No U1 grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/RootedRatios
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,275 upstream and 18 local modules use 101 library imports. Replay counted 10,910 constants, 5,131 named roots including 63 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `b83f01ab151af94182b2c802803f50078b5063e263c236f38ba37cd1d83137d6`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
