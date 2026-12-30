# The exact signal of a continuous open transporter

[Main theorems](SeaEndpoint/Result.lean) · [Haar reduction](SeaEndpoint/Diagonal.lean) · [Optima](SeaEndpoint/Half.lean) · [Verification](REPLAY.md)

Adjoint overlap construction [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Input on main `3becd85c1d700a0dc796d8ba34d41f4c2f832845`. Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the proof, Lean implementation and verification.

Can an open word have a positive signal with **both rows and the test continuous**, even when the exact singular height alone yields zero? Yes. A single adjoint matrix entry reads one third of the diagonal budget in modulus. The best bounded test of the entire open holonomy together with the height reads one half. A single bit suffices for this optimum.

## The measured pair

Use the [original residual stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean) with $\rho>0$, $m=a_{\rm lat}\rho\le1$ and side $n\ge2$ on the four-antiperiodic torus. Keep the original link integral, vacuum divisor and [ordered height projection on the first slot](../overlap_d01_height_spectators_20261230/README.md). Take $f=e_{x,i,a}$ with [diagonal budget](../overlap_d01_projected_sea_rows_20261230/SeaRows/SameSea.lean) $B=B(f)$. For any fixed [walk](../overlap_d01_root_orthogonality_20261230/SeaRoots/Walk.lean) $p:x\to y$ with $x\ne y$, let $H_p$ be the ordered fundamental transporter and $R$ the real adjoint representation. For final colour $b$ use

$$
w(U)=\sum_{k=0}^2 R_{kb}(H_p(U))\,e_{x,i,k},\qquad
g(U)=C\overline{w(U)},\qquad
r(U)=R_{ab}(H_p(U)).
$$

Here $C$ is the [original charge matrix](../overlap_d01_root_orthogonality_20261230/SeaRoots/Control.lean). The [reverse row](SeaEndpoint/Reverse.lean) is the full rooted segment on the reverse walk with its fixed seam phase divided out. All three colours enter the word. Both rows have unit Euclidean norm everywhere. The ordered pair $(f,g)$ stays fixed throughout the table.

| Information and test | Reading or optimum |
| --- | ---: |
| Exact height alone, any complex test of modulus at most one | Maximum modulus $0$ |
| The continuous polynomial test $r$ | Signed reading $-B/3$ |
| The bit $d=2\mathbf{1}_{r\ge0}-1$ | Signed reading $-B/2$ |
| The event $\mathbf{1}_{r\ge0}$ | Signed reading $-B/4$ |
| Whole transporter and exact height, any complex test of modulus at most one | Maximum modulus $B/2$ |
| Same information, any real test in $[0,1]$ | Maximum modulus $B/4$ |

Both optima hold for every intermediate record that sees the bit and is measurable from $(H_p,c)$, where $c$ is the exact height. The transporter records the **product** of the link matrices. A list of all intermediate values could carry more information.

The [coordinate bound](../overlap_d01_coordinate_budget_20261230/README.md) gives one coordinate per stage, chosen before sampling $U$, with $B\ge m g(n)>0$, where $g(2)=4/597$ and $g(n)=2/199$ for $n\ge3$. This choice works simultaneously for every such walk and target colour. In particular, each of the four forward links and each final colour gives a [continuous test](SeaEndpoint/SmoothRows.lean) bounded by one with response at least $m g(n)/3$ in modulus. The earlier [sign in the second row](../overlap_d01_record_rotations_20261230/README.md) used a different measured pair.

## Proof

**Average at the free endpoint.** Rotate the frame at $y$ by $u^{-1}$ and fix the other vertices. Internal factors telescope even if a vertex or edge is revisited. The ordered product changes to $H_p u$. The original product of Haar measures is invariant. An [endpoint-invariant weighted reading](SeaEndpoint/Weight.lean) therefore factors against every bounded Borel function of $H_p$. This applies to [finite packets](SeaEndpoint/Packet.lean) rooted away from $y$ as well. For joint tests of $(H_p,c)$, [joint measurability and domination](SeaEndpoint/Joint.lean) justify the [two changes of integration order](SeaEndpoint/Swap.lean) on the same stage.

**Resolve the second row.** At each height [expand its three coefficients](SeaEndpoint/Components.lean) and retain their signs. After endpoint averaging, the remaining test depends only on height at fixed $u$. For $k\ne a$ a separating twist reverses the charged pair and fixes that test. Thus [only colour $a$ survives](SeaEndpoint/Resolve.lean). Write $V(f,g;q)$ for the original normalized value and $g_0=C\bar f$. For every Borel disk-valued $\phi$ one gets

$$
V(f,g;\phi(H_p,c))
=\int_{\mathrm{SU}(2)} R_{ab}(u)\,
 V(f,g_0;\phi(u,c))\,du .
$$

The diagonal variation equals $B$ and the diagonal word equals $-B$ by [chirality](../overlap_d01_record_rotations_20261230/SeaFrames/Sharp.lean). The [ceiling](SeaEndpoint/Ceiling.lean) is $B\int |R_{ab}|\,du$. The [bit](SeaEndpoint/Tag.lean) attains it. The unmarked word vanishes since the roots differ. Applying the bound to $2h-1$ halves the upper bound for $0\le h\le1$, with equality for the indicated event. The same root separation gives zero even for arbitrary height tests.

**Compute both Haar constants.** In a fixed row the three entries $X,Y,Z$ have identical laws by cyclic rotation, and $X^2+Y^2+Z^2=1$. Thus [the second moment is $1/3$](SeaEndpoint/OneThird.lean), which evaluates the continuous test. To compute the first absolute moment, right multiply by the [diagonal fundamental rotation of half angle](SeaEndpoint/Orbit.lean). Its two adjoint coordinates have derivatives $-Y,X$. Differentiating the invariant integral of $Y h(X)$ for a continuously differentiable $h$ gives $\mathbb E[X h(X)]=\mathbb E[Y^2 h'(X)]$. The [other tangent identity](SeaEndpoint/Tangent.lean) and cyclic permutation replace $Y^2$ by $Z^2$. Compactness bounds the derivative in the integral. Adding gives

$$
\mathbb E\big[2X h(X)-(1-X^2)h'(X)\big]=0 .
$$

For [the function $h(x)=x/(1+|x|)$](SeaEndpoint/AbsTest.lean) the derivative is $(1+|x|)^{-2}$, including at zero. The integrand becomes $2|X|-1$. This proves the [exact half](SeaEndpoint/Half.lean) directly from the group action.

## Remaining question

The open matrix entry depends on the endpoint frames. A physical measurement restricted to gauge-invariant data needs its own contraction or registration. This finite-stage proof supplies neither a uniform lower limit as $m\to0$ nor an estimate for higher simultaneous matchings. No status or score change is requested.
