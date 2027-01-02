# Two-mass comparison for all ordered massless words

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8935dd8667d4b9e075a81025c8e404ed63491529) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/35f1a4acf0510f59232519706efe26caeb032e48) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). Keep the original massless [SU(2) regulator](../RelativeWord/README.md), gauge density, source order, spacings and transition laws. For the auxiliary comparison take $0<m$, $v^2=2m^2$ and $0<v\le 1$. Let $D_m=D+m(1-D)$ for the physical half-overlap $D$ and $p_m=\operatorname{Pf}(C D_m)$ in the original orientation. The following pointwise formulas use nonzero gauge density, where both auxiliary Pfaffians are strictly positive.

## Cancellation at two masses

[Forms](Forms.lean) obtains $p_m^2=\det D_m$ from the ordered binomial change of basis. Continuity gives $p_0^2=\det D$ even for singular $D$. For the inverse $K_m=D_m^{-1}$, [Filtered](Filtered.lean) uses the original overlap circle to prove

$$
\begin{aligned}
X&=1-(D K_m)^\dagger D K_m
=m^2\big((1-D)K_m\big)^\dagger (1-D)K_m,\\
(D_v K_m)^\dagger D_v K_m&=1+X,\\
G&=(D K_m)(D_v K_m),&
G^\dagger G&=(1-X)(1+X)=1-X^2 .
\end{aligned}
$$

Here $X$ is the Gram defect of the massless matrix multiplied by the massive inverse, and $G$ is the displayed product. The signed comparison factor $p_m^2/p_v$ occurs once. [Estimate](Estimate.lean) and [Sandwich](Sandwich.lean) give

$$
\begin{aligned}
\det(G^\dagger G)&=\left(\frac{p_0 p_v}{p_m^2}\right)^4,\\
0\le \frac{p_m^2}{p_v}-p_0
&\le \frac{p_m^2}{p_v}\min\{1,\operatorname{tr}(X^2)\},\\
\operatorname{tr}(X^2)&=m^4\operatorname{tr}\left[\left(
\big((1-D)K_m\big)^\dagger(1-D)K_m\right)^2\right].
\end{aligned}
$$

The scalar inequality follows by bounding one minus the product of the eigenvalues of $G^\dagger G$ by the sum of their deficits. The fourth power of $m$ multiplies a mass-dependent trace. At a zero of $p_0$ the minimum is one.

## All ordered rows

Use the positive-mass binomial branch for the square root in $R=D_v^{1/2}K_m$. [Cost](Cost.lean) and [Monotone](Monotone.lean) show

$$
\begin{aligned}
R^{\mathsf T} C D R &= C G,&
\det(R)\frac{p_m^2}{p_v}&=1,&
\|G\|&\le1,\\
\|R\|&\le\sqrt{\sqrt 2/m},&
\|DR\|&\le1,&
\frac{p_m^2}{p_v}&\le p_m .
\end{aligned}
$$

Consequently the original field word on rows $F_j$ has modulus at most $(p_m^2/p_v)\prod_{j\in\mathrm{source\ positions}}\|F_j R\|_2$. [Borel](Borel.lean) and [Mixed](Mixed.lean) restore the gauge density including its zero set, and prove measurability and integrability.

Take $B_j$ as in [RelativeWord](../RelativeWord/README.md), with the unrestricted rows at the positions in $S$. Write $W$ for the original undivided massless word including the gauge density, $Z_0$ for the actual massless partition, $d\mu$ for the product Haar measure times the gauge density, and $p$ for the product of the transition densities. The left integral uses product Haar measure times the path reference measure of `PathMaximum.Law`. For a measurable event $E$ forcing the [running maximum](../PathMaximum/README.md) to reach $t$, [Path](Path.lean) proves

$$
\frac{\int_E |p W|}{Z_0}\le
e^{-t}
\left(1+\frac{\int (p_m^2/p_v)\min\{1,\operatorname{tr}(X^2)\}\,d\mu}{Z_0}\right)
\left(\sqrt{\sqrt 2/m}\right)^{|S|}
\prod_{j\in\mathrm{source\ positions}}B_j .
$$

The integral over all fields without path restriction has the same estimate without $e^{-t}$. No smallness of the trace integral, uniform bound on the physical tests or all-scale (12.9) estimate follows. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MassPair
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,004 upstream and 9 local modules use 128 library imports. Replay counted 18,802 constants, 7,854 named roots including 84 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `6f349c4cc704dc2307be5d75afc13e670f630dc1c340056ab7d09ca6e4439d7f`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
