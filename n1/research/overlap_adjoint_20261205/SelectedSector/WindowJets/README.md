# Selected Gaussian columns on the moving chart

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ed593b2bc59ddc6f313e5fba45c6a25c25a5b812) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9401e1ac2f33a6e455c1a1c3d541d977aa28c7a1) · [Internal AI review](REVIEW.md).

[November (10.17)–(10.23), (12.6)–(12.9)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Components §§2–4](../../overlap_occupied_components_dec24.md) · [Sprint19 rows and windows](../../../u04_original_full_incident_native432_20261230/OriginalActualFullIncidentNativeCombined432.lean).

## One Gram matrix

For the original active projection $P$, selected weighted affine rows $L,f$ and the exponential row and column bounds $H,N$ of [Rows](Rows.lean), [Gram](Gram.lean) and [Anchors](Anchors.lean) give

$$
A=PL^*LP+I-P,\qquad j=PL^*f,\qquad
M=1+NH,\qquad mI\le A\le MI .
$$

The lower inequality is a [centered hypothesis](Native.lean), with $0<m<M$. For shift $v\ge0$ and the complete window $O_i$ of coordinate $i$, [each column](Columns.lean) uses

$$
(\widetilde R_v)_{ji}
=\mathbf1_{j\in O_i}\big[(A|_{O_i}+vI)^{-1}\big]_{ji},
\qquad E_v=(A+vI)\widetilde R_v-I .
$$

Here $j$ in a matrix subscript labels a coordinate. Compression retains crossing rows. The [common envelope](Principal.lean) gains $M/(M+v)$ for the value and its square for every positive inverse derivative through order $K$. The [defect](Defect.lean) vanishes inside the column window. Outside, [the distance margin](Locality.lean) supplies exponential decay with one shift factor.

## Mean and precision

For the selected coordinates $I$ and comparison factor $y>0$, [the physical parameters](Read.lean) are

$$
\bar a=-\widetilde R_0^*j,\qquad
C=\tfrac12(\widetilde R_0+\widetilde R_0^*),\qquad
(yC|_{I\times I})^{-1}.
$$

The [zeroth-order discrepancy test](Floor.lean) gives $yC|_{I\times I}\ge y/(2M)$ times the identity at the center. On a [common neighborhood](Supply.lean) the lower bound is $y/(4M)$ and each inverse entry has absolute value at most $4M/y$. The [smooth extensions](Safe.lean) agree locally with the original rows. [Transfer](Transfer.lean) preserves the observation and the moving derivative.

Under the stated copy, coverage, owner, path, Wick and summability hypotheses, [selected_series](Selected.lean) gives integrability on a common neighborhood and the first real directional derivative of the signed series on moving observations. [selected_tails](Tails.lean) bounds centered fixed-chart mixed derivatives through $K$. Nonconstant endpoint weights, higher moving derivatives and the complete physical hierarchy in (12.9) remain open here. No score change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Use an absent stage directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WindowJets
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

Staged and empty-stage trust-zero replays agreed on 613 frozen and 53 local modules, 6,505 constants and 2,724 named roots including 173 local. Both skipped 34 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `ae4dd5ad3267943adef5d9f0917dd4ed7f80b6b53572b32f62c3af7f77dfd71f`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
