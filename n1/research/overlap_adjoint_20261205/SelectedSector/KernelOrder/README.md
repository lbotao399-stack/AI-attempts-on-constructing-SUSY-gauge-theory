# Exact Pfaffian order and kernel saturation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a949dfc47058a9e6431aef9136b94ad90c38c6ea) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6e7d403d1a1bedf57bb6540e37b758051dfa1224) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). At an even side at least two, fix an original field with nonzero gauge density. Write $D$ for the overlap, $\lambda_i$ for the eigenvalues of $D^\dagger D$ with multiplicity and $p$ for the [oriented Pfaffian polynomial](../MassPolynomial/README.md) in the mass. Let $d$ be the number of zero eigenvalues and $j$ the least degree with nonzero coefficient.

## The first surviving coefficient

[Pfaffian](Pfaffian.lean) compares the first nonzero terms on both sides of

$$
p(X)^4=\prod_{i\in\mathrm{Gram\ modes}}\left(\lambda_i+(1-\lambda_i)X^2\right).
$$

Each zero eigenvalue gives exactly $X^2$. The other constant factors are strictly positive. The orientation and coefficient positivity give

$$
4j=2d,\qquad
[X^j]p=\prod_{\substack{i\in\mathrm{Gram\ modes}\\\lambda_i>0}}\sqrt[4]{\lambda_i}>0.
$$

This is the [optimized product](../ModeProduct/README.md) with exactly $d$ slots removed.

## Which ordered sources can contribute

[Saturated](Saturated.lean) doubles the kernel coordinates alone. The massless skew form is unchanged and the determinant is $2^d$. On a sharp projected word with $q$ zero-height positions, the rows give $2^q$ by multilinearity. Hence every nonzero term has exactly $q=d$.

[Comparison](Comparison.lean) proves that no massless equation row can occupy such a position. For [physical rows](../HeightBalance/README.md) with smeared gluinos at positions in $s$, a contributing term therefore has $2j=d\le |s|$.

The set of fields with nullity $2j$ is Borel by the trace of the kernel projector. Restrict the gauge-weighted coefficient of degree $j$ to this set and integrate against the original link measure. This gives a nonnegative moment bounded by the full mass coefficient integral, equal to the original massless partition at degree zero. No interpretation of these sets as topological or vacuum sectors is assumed. Uniform control of the higher normalized moments remains open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/KernelOrder
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,073 upstream and 3 local modules use 128 library imports. Replay counted 21,264 constants, 8,495 named roots including 42 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `bfba8885cae5b20195fb90804bf97b3e5e93a62f8fecc4cd6166abb5c414c5fe`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
