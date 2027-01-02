# Optimal singular-value bound for massless mixed words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9b354eb7a0a3dede3d5b2c514dbca563090e66fa) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/33ae35f8eca64f8653c8d3eff3bebd2da18adc5d) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Keep the [original massless overlap law](../MassPair/README.md). Let $\lambda_i$ be the eigenvalues of $D^\dagger D$, including multiplicities. Each $\lambda_i$ belongs to $[0,1]$. Thus $\sqrt{\lambda_i}$ is the singular value and $\sqrt[4]{\lambda_i}$ its square root.

## Exact optimization at one field

For $r>0$, [Spectral](Spectral.lean) and [Basis](Basis.lean) apply the scalar function $x\mapsto1/\max(r,\sqrt[4]x)$ to $D^\dagger D$. Denote this matrix by $T$. On nonzero gauge density,

$$
\begin{aligned}
T^{\mathsf T}CDT &= C D T^2,&
\|DT^2\| &\le 1,& \|DT\|&\le1,& \|T\|&\le r^{-1},\\
(\det T)^{-1}&=\prod_{i\in\mathrm{Gram\ modes}}\max(r,\sqrt[4]{\lambda_i}).
\end{aligned}
$$

The transpose identity follows in an eigenbasis because the transformed charge has zero entries between distinct eigenvalues. The square root in each factor is fixed by the Majorana congruence.

For $k$ unrestricted slots, let $S$ contain $k$ smallest eigenvalues, with any choice at ties. [Optimal](Optimal.lean) and [Rank](Rank.lean) prove

$$
\inf_{r>0} r^{-k}\prod_{i\in\mathrm{Gram\ modes}}\max(r,\sqrt[4]{\lambda_i})
=\prod_{i\in S^{\mathrm c}}\sqrt[4]{\lambda_i}.
$$

Each comparison scale bounds the right side. The reverse bound takes $r$ to the largest omitted fourth root from above, or to zero when $S$ is empty. For $k$ larger than the dimension the infimum is zero. [Nullity](Nullity.lean) proves that for $k$ at most the dimension the product is positive exactly when at most $k$ eigenvalues vanish. For any $0<m\le1$ on the physical support it is bounded above by $p_m/(\sqrt m)^k$. The unoptimized product at $r=\sqrt m$ equals $p_0$ when $\lambda_i\ge m^2$ for every mode.

## Original words and integrals

[Word](Word.lean) bounds the modulus of each massless word by this optimized factor times the row norms. On a row of the form $fD$, use $\|f\|_2$. Use the full row norm on each of the $k$ unrestricted rows. Thus more than $k$ zero modes force the entire word to vanish. The statement about strict positivity concerns the **bound**. Repeated source rows may still kill the word.

[Path](Path.lean) proves measurability from open strict sublevel sets of the infimum. It integrates without choosing eigenvectors measurably. Write $d\mu$ for product Haar measure times the original gauge density and $Z_0$ for the original massless partition. For $k$ at most the dimension, with fixed unrestricted source positions and row bounds $B_i$ as in [MassPair](../MassPair/README.md), the full undivided massless word $W$ including the gauge density, the path density $p$ and any measurable forcing event $E$ at height $t$ satisfy

$$
\frac{\int_E |pW|}{Z_0}\le
e^{-t}\frac{\int\prod_{i\in S^{\mathrm c}}\sqrt[4]{\lambda_i}\,d\mu}{Z_0}
\prod_{i\in\mathrm{source\ positions}} B_i .
$$

Here $S$ contains the discarded Gram modes and depends on the field. Above the dimension replace the product over its complement by the optimized infimum, which vanishes. The left measure is product Haar times path reference measure. Without a path restriction omit the exponential. For $k=0$ the integrated product equals $Z_0$. For general $k$ uniform normalized control of the integrated product and the physical row factors is open. No proof of (12.9) or grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ModeProduct
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,022 upstream and 7 local modules use 128 library imports. Replay counted 19,552 constants, 8,034 named roots including 88 local, and 53 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `f91cd7056f786871e951ee3b97d4225d8391b42a4a1801c6a7aeab17ff7f01c8`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
