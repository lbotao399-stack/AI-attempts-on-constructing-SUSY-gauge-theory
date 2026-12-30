# Two fixed microscopic rows with the entire gauge field available to the test

[Lean entry](SeaLocal/Result.lean) · [Exact supremum](SeaLocal/Extrema.lean) · [Mass interval](SeaLocal/Interval.lean) · [Examples](LIMITS.md) · [Build and audit](REPLAY.md)

For **any two coordinate labels** in the original four-antiperiodic regulator, a single empty-vacuum estimate controls the height-resolved ordered pair. The test may inspect every gauge link as well as the height. Taking absolute values before the height sum and the gauge integral gives the same cost as optimizing over these tests. The comparison includes the strictly massless polynomial with its original divisor.

## The observable

Write $n$ for the side in lattice units and $M=12n^4$. Fix two slots $j,k$ including sites, spin and color. Let $g$ be the original gauge density, $D$ the half-overlap, $D_x=xI+(1-x)D$, $p_x$ its oriented vacuum Pfaffian and $Z_x=\int gp_x$. The integral uses the original probability Haar links. Use one whole projection $E_c$ of $D^*D$ for each distinct height $c$ with eigenvalue $c^2$. For $x>0$ on the support of $g$ the [native atom](SeaLocal/Packet.lean) is

$$
A_x(U,c)=-g(U)p_x(U)\langle e_j,E_c K_x e_k\rangle,\qquad
K_x=D_x^{-1}(I-D).
$$

The sign and ordering follow from [the two-slot source](../overlap_d01_projected_sea_rows_20261230/SeaRows/Original.lean) and [its pairing](SeaLocal/Piece.lean). The first microscopic row is projected and centered. The second is the original charge partner of the unit row at $k$, so its mate is $e_k$. This choice does not require a transported link or a prescribed separation. At $x=0$ take the undivided polynomial of those same fields. In particular $p_0(U)=0$ does not authorize setting the atom to zero.

Write $T_x(q)=Z_0^{-1}\int\sum_c q(U,c) A_x(U,c)$. A unit test is Borel with $|q|\le1$. The [common-divisor identities](SeaLocal/Common.lean) identify $T_0$ with the existing bare observable and $T_x$ with $Z_x/Z_0$ times the positive-mass observable. Let $V_x=(Z_0/Z_x)T_x$ denote the reading with its own divisor.

## Quantitative finite theorem

Fix $0<y\le1$ and assume **only the following extra scalar bound** on the given regulator,

$$
Z_y\le (1+e)Z_0.
$$

Put $t=y/2$, $D_*=3n^4y^2/2$ and $w_t(c)=\sqrt{(1-c^2)/(c^2+t^2(1-c^2))}$. Uniformly for $0\le x\le t$,

$$
\begin{aligned}
\frac1{Z_0}\int\sum_c w_t(c)|A_x(U,c)| &\le e/D_* ,\\
\frac1{Z_0}\int\sum_c |A_t(U,c)-A_x(U,c)| &\le \frac e{2n^2y}.
\end{aligned} \tag{1}
$$

These are [Lean inequalities](SeaLocal/Half.lean). For the first, the left side equals the maximum of $|T_x(q)|$ over Borel $|q|\le w_t$. For the second it equals the maximum of $|T_t(q)-T_x(q)|$ over a single unit test shared by the two masses. The test can depend on the two masses, the labels and the cutoff. The [Borel proof](SeaLocal/Borel.lean) reconstructs each moving atom on the diagonal from the finite polynomial. The [optimizer](SeaLocal/Dual.lean) conjugates the phase of the atom or of the difference, using one at zero. The interpolation identity here proves measurability and integrability. None of its potentially large coefficients enters (1).

For unit tests supported on $c^2\le d^2<1$, [the low-window bound](SeaLocal/Readouts.lean) is

$$
|T_x(q)|\le \sqrt{t^2+d^2/(1-d^2)}\, e/D_* .
\tag{2}
$$

This follows from the minimum of $w_t$ on the window. In particular the test on the kernel alone costs at most $e/(3n^4y)$. The earlier [quadratic estimate for an adjacent pair](../overlap_d01_inverse_height_20261231/README.md) uses a smaller record and remains stronger on that class. Two unrelated inner masses cost at most twice the second bound in (1) by the triangle inequality. With [separate normalizations](SeaLocal/Own.lean),

$$
|V_t(q)-V_x(q)|\le \frac e{2n^2y}+e\sqrt{e/D_*}.
\tag{3}
$$

## Why the full record is allowed

Put $k_x(c)=c^2+x^2(1-c^2)$, $m_c=\operatorname{rank}E_c$, and $S_x(v,c)=\|K_x^*E_c v\|$. The circle identities give $k_x(c)S_x(v,c)^2=(1-c^2)\|E_cv\|^2$. For $0<x\le t\le1$ the [one-line estimate](SeaLocal/Removal.lean) gives

$$
p_x^2 k_t(c)\le p_t^2 k_x(c),\qquad
p_x S_x(v,c)\le p_t S_t(v,c).
\tag{4}
$$

Interior heights have multiplicity divisible by four. At zero the polynomial identity $p_x^4=\prod_c k_x(c)^{m_c}$ gives $4\mid 2m_0$, so $m_0$ is even. A factor $x^{m_0/2}$ pays the zero-height comparison, including $m_0=2$. No index divisibility beyond that fact is required. For $0<t<y\le1$, first multiply the [block inequalities](SeaLocal/Slope.lean), then discard nonnegative cross terms. This gives

$$
(y-t)p_t\frac t2\sum_c m_c\frac{1-c^2}{k_t(c)}\le p_y-p_t .
$$

The sum equals $\sum_j\|K_t^*e_j\|^2$. All $M$ integrals $B_j=\int gp_t\|K_t^*e_j\|^2$ agree by the [original coordinate symmetries](SeaLocal/Coordinate.lean). Equality is used only after integration. Thus

$$
B_j\le\frac{Z_y-Z_t}{6n^4t(y-t)}.
\tag{5}
$$

Equation (4) bounds $w_t(c)|A_x|$ by $gp_t S_t(e_j,c)S_t(e_k,c)$. Summing, using twice the product bounded by the sum of the squares and integrating gives the first bound in (1). For the second, use the [exact identity](SeaLocal/Resolvent.lean) $K_x-K_t=(t-x)K_xK_t$ and normality. Split the atom difference into a vacuum change times the $t$ line and a resolvent change times $p_x$. For every $R>0$, Young's inequality and (4) give the [integrated estimate](SeaLocal/Bounds.lean)

$$
\int\sum_c|A_t-A_x|
\le\frac{Z_t-Z_x}{2R}+\left(\frac R2+t-x\right) B_j.
\tag{6}
$$

The second term of (6) is at most $(Z_y-Z_t)/(2R)$ if $R(R+2(t-x))\le 6n^4t(y-t)$. This condition is [exact for this scalar split](SeaLocal/Balance.lean) over arbitrary nonnegative increments. At $t=y/2$ take $R=n^2 y$, valid already at $n=2$. Add the two successive increments and use $Z_x\ge Z_0$. The [pointwise polynomial limit](SeaLocal/Bare.lean) proves the same bounds at $x=0$ before integration. Finally (5) and an unweighted Cauchy estimate give $\lvert V_t(q)\rvert\le\sqrt{e/D_*}$. Expanding the divisor change then gives (3).

## Physical substitution and boundary of the claim

In the notation of [Positive §1 (1)](../overlap_adjoint_20261205/SharpResonance/positive.md) set $y=a_N^2 e^{-\tau}$, $\tau=\sqrt{x_N}$ and $e=K_N(e^{-2\tau}+w_N)$, with $w_N=a_N^{1-10^{-9}}$. The [original plateau schedule](../overlap_adjoint_20261205/overlap_window_interval_dec28.md) makes $w_N\le e^{-2\tau}$ eventually. For fixed period $P=na_N$, (1) yields respectively $4K_N/(3P^4)$ and $K_N e^{-\tau}/P^2$ as upper bounds. Formula (2) then costs at most $(2|d|+y/2)\,4K_N/(3P^4)$ for $d^2\le1/2$.

The [uniform theorem](SeaLocal/Result.lean) takes the scalar budget, a fixed period, $\tau\to\infty$, an eventual polynomial bound on $K_N$ in $\tau$, and the stated bound on $w_N$. After multiplication by any fixed power of $\tau$, the common-divisor variation tends to zero uniformly over both labels and all pairs of masses in $[0,y/2]$. The two labels are fixed before integration. The joint test can use the whole observed field. The identification of the schedule with these hypotheses uses the cited written estimates.

No independent proof of the interacting vacuum budget is included. The proof does not supply a maximum over the coordinate labels *inside* the integral, the complete retained exterior output, additional independent rows, physical contact terms or an estimate at the larger probe $q_N$. The [source comparison hold](../overlap_adjoint_20261205/SharpResonance/ROOT_SCOPE_HOLD.md) remains applicable. The [algebraic examples](LIMITS.md) explain why improvements need more information on the law.

## Provenance

Adjoint overlap [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Input [0d3c9f3e6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0d3c9f3e6b3a8e0e2cfe0449fb9f137d695d0811) in [#2169](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2169). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematics, formalization and verification. No score change is requested.
