# Sharp all-rank bounds for ordered Majorana sources

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a63f55510447ff1680ea080a623ef380a7b5206f) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1e478dd6836160016d36cced27733391ec4ee901) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Use the original ordered Berezin coefficient of [U01](../../../u04_original_full_incident_native432_20261230/XuGap/ActualFiniteSU2OverlapU01.lean). [Read](Read.lean) identifies the first $k$ source positions and the remaining $r$ pairs in $N=k+2r$ slots. Write $W_k(A,f)$ for that coefficient with matrix $A$ and ordered source rows $f$. For every complex matrix with Euclidean operator norm at most one, [Bound](Bound.lean) proves

$$
|W_k(A,f)|\le\prod_{j\in\mathrm{source\ positions}}\|f_j\|_2 .
$$

This includes singular matrices, repetitions, zero rows, the empty word and the degrees declared zero by U01. The bound has no factorial or volume prefactor. [Sharp](Sharp.lean) proves that the full-degree word is exactly the determinant of the row matrix. The coordinate rows attain equality. No skewness hypothesis is needed.

For valid degree, the top alternating form in [Basis](Basis.lean) gives

$$
W_k(T^{\mathsf T}AT,fT)=\det(T) W_k(A,f).
$$

For $k>0$, [Align](Align.lean) makes the first row a multiple of the first coordinate by a unitary change of basis. Its coefficient has modulus $\|f_0\|_2$. [Pivot](Pivot.lean) deletes this row and coordinate, compressing both the remaining rows and matrix. For $k=0$ and $N=2(r+1)>0$, [Trace](Trace.lean) opens the first pair and sums over its first coordinate. With $e^i$ the corresponding dual basis vector and $A_i$ the corresponding row,

$$
\begin{aligned}
\sum_{i\in\mathrm{ordered\ slots}} W_2(A;e^i,A_i)
&=\frac{2^{r+1}(r+1)!}{2^r r!}\,W_0(A)\\
&=N W_0(A).
\end{aligned}
$$

The sum of the two-row bounds costs at most $N$. These two reductions close the induction in the slot dimension.

[Mark](Mark.lean) applies this directly to the original Majorana matrix at $|m|\le1$ on every field. The smeared gluino row has norm $a^2\sqrt a\,\|f\|_2$, and the equation row has norm at most $a\sqrt a\,\|f\|_2$ for spacing $a\ge0$. At even side at least two, positive spacing and nonnegative coupling, let $B_j$ bound the Euclidean norm of each bounded Borel row of a massless request. Its absolute numerator is bounded by the integral of the gauge density times the product of the $B_j$. Its normalized estimate still divides by the original massless partition.

[BareBound](../BareBound/Finite.lean) used component bounds and a factorial. Here the Euclidean row norms may themselves depend on volume. A relative source estimate at the same gauge field and the all-scale bounds in (12.9) remain separate. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/OrderedBound
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,988 upstream and 8 local modules use 128 library imports. Replay counted 18,110 constants, 7,713 named roots including 72 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `2fa42c82791727632aab2e62d5035a4d206a356d6223af4c7eeb8fe38c729d84`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
