# Separation and normalization of Gaussian ratio activities

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a047fa04a829318b46456d87ea212e34d8f38941) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0502f008b6c95edd132c8d27d33676616a117262) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Actual](Actual.lean) uses the original real coupling $\beta=g^{-2}$ and [radius-$r$ covariance range](../LocalRatios/Actual.lean) at the admitted tagged fields. The active Gaussian has covariance $C$ on the selected coordinates. For a finite selection $Y$ let $P_Y$ be its product of [Mayer factors](../MayerSeries/Products.lean). [Weight](Weight.lean) uses the original Gaussian integral

$$
w_F(Y)=\int P_Y(z) F(z)\,dN(0,C)(z).
$$

## Independence

[Diagonal](Diagonal.lean) derives the two inverse blocks and the product of the two partition functions. [Projection](Projection.lean) and [Joint](Joint.lean) prove the product integral for measurable factors with individually integrable normalized densities. This includes $\Re\beta>0$ and positive $g$ for the scaled version. The real Gaussian result is [Law](Law.lean).

Take an observable $f$ depending on the active coordinates $s$. For the fixed window mean $w$, set $F(z)=f(w+gz)$. Let $S$ include the radius-$r$ balls of all the coordinates in $s$, and $A(Y)$ be the union of the [twenty-radius supports](../RatioSupport/Labels.lean). If $Y$ and $U$ are disjoint and $(A(Y)\cup S)\cap A(U)=\varnothing$, [Supports](Supports.lean) forces zero covariance between the two sets of arguments. [Factor](Factor.lean) gives

$$
w_F(Y\cup U)=w_F(Y)w_1(U),\qquad w_1(\varnothing)=1.
$$

Repeated endpoints retain their powers. [Activities](Activities.lean) supplies absolute summability and the [anchored and pointed bounds](../RatioGas/Tails.lean) with costs $\|F\|_{4/3}$ and $1$.

## Exact quotient

[Affine](Affine.lean) removes one common scalar $\exp(-\mathrm{energy}(w)/g^2)$ from both sums. [Quotient](Quotient.lean) retains the determinant identity, positivity of the original partition and nonvanishing of the activity denominator. For every measurable $f$ with $F\in L^{4/3}$,

$$
\frac{\int e^{-\mathrm{squares}(x)/g^2} f(x)\,dx}
     {\int e^{-\mathrm{squares}(x)/g^2}\,dx}
=\frac{\sum_Y w_F(Y)}{\sum_Y w_1(Y)} .
$$

The dependence statement concerns Gaussian arguments at fixed external fields and mean. Uniform control after division, derivatives, changes between histories and the full interacting sum remain open here. No U1 grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/IndependentRatios
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,258 upstream and 17 local modules use 101 library imports. Replay counted 10,813 constants, 5,068 named roots including 54 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `27e803c0fb2971f90a4b14b258883c74f95533047cd0621b92f1d4aea3af7753`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
