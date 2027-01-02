# Physical window logarithms and the Gaussian ratio exponent

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 1 January 2027 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a5e626b0fbef7a7df6856d5b0948d9a4bc90e9c1) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/82f457287b060ea52415d9b390d6a04c093db405) · [Internal AI review](REVIEW.md).

[November §10.4](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Physical theorem](Actual.lean) · [Expansion](Expansion.lean) · [Ordered derivatives](../OrderedLinks/README.md).

## Convergence at the original radius

The spectral interval is $[\mu,M]$. In [Margin](Margin.lean), $B$ is the order-zero inverse row bound, $\sigma$ the decay rate, and $r/25$ the separation from the exterior. In the maximum absolute row-sum norm, the two errors of (10.18)–(10.19) obey

$$
\begin{aligned}
\|\widetilde R_u\|&\le \frac M{M+u} B, &
\|E_u\|&\le \frac M{M+u}e^{-\sigma r/25}MB,\\
\|AC-I\|&\le MB\left(e^{-\sigma r/25}MB\right)\le \tfrac12, &
\left(e^{-\sigma r/25}MB\right)^2
&=e^{-\sigma r/25}MB\left(e^{-\sigma r/25}MB\right)\le\tfrac12 .
\end{aligned}
$$

The second line follows from the existing [covariance floor test](../PhysicalWindows/Width.lean). [Exchange](Exchange.lean) bounds the integral of the absolute diagonal entry for $n\ge1$ by

$$
B(e^{-\sigma r/25}MB)^n
\int_0^\infty \left(\frac M{M+u}\right)^2\,du
=MB(e^{-\sigma r/25}MB)^n .
$$

[Local](Local.lean) integrates the resolvent difference on the full matrix and each genuine principal window. [Patch](Patch.lean) uses one window for all three colors. The [trace](Size.lean) of its central log block belongs to $[3\log\mu,3\log M]$. [Conjugate](Conjugate.lean) writes $C=X^*X$ with $X$ invertible and conjugates $I-AC$ to $I-XAX^*$. This gives the trace series for $\log\det C$ even when $AC$ is nonsymmetric.

## Signs and physical inputs

[Colors](Colors.lean) keeps the outer link sum and the trace of each ordered diagonal block. [Neumann](Neumann.lean) retains the left $\widetilde R_u$ in $\widetilde R_u(-E_u)^n$ and the right $A$ in $(-E)^n A$, where $E=AC-I$. The natural index in Lean is offset by one. [Affine](Affine.lean) expands the original weighted row energy with its constant and inactive completion. The mean is $-\widetilde R_0^{\,t}j$. [Zeros](Zeros.lean) proves inactive contributions vanish before summation or integration.

[Scale](Scale.lean) takes $t_0\le tW$ and $t>0$. Replacing the raw generator by $t^{-1}h$ in the $t$-flow gives equality of the paths, nested regularity and successive derivatives. The physical hypotheses of [OrderedLinks](../OrderedLinks/Actual.lean) remain. At the sector radius one must still check the radius inequality with those data. The derivative estimates through (10.23) and undifferentiated (10.24) hold on that same sector.

The normalized change of measure, differentiated sums over individual paths with complete dependency supports, and the common regular and forced hierarchy require further work. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the two named Lean compatibility edits in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/WindowLog
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked the staged compilations with `--audit-stage` and ran the separate kernel driver with trust zero. The 1,057 upstream and 24 local modules use 100 library imports. Replay counted 9,717 constants, 4,490 named roots including 114 local, and 45 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `da54079249dfbf80cfc6b9b2065718ba3ddc678332f9c2340f0c95c78a9a1abc`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.

The staged replay reused 21 individually compiled local modules with identical verified sources, reports and dependencies. It compiled Size, Expansion and Actual against those objects before the joint and kernel checks.
