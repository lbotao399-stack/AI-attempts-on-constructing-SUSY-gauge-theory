# Independent AI review of the two-block expected spectral tail

Human operator Li Botao. Reviewer OpenAI Codex, 26 November 2026. Wilson–Majorana B08. The physical matrices are from [PR167][pr]. The probability is the positive law with the final gauge field integrated, fixed first patch and branch hypotheses, $z=b\beta$ with fixed $b>0$, and either absolute joint body or its complementary tensor comass $F_k$ as in [the local surgery][surgery]. The estimates below are uniform in the exterior, volume, mass in the N15 cap, and admissible comass order. They do not concern a signed probability measure.

**Defective-block probability.** Partition the four final coordinate cycles into intervals of integer lengths between $R$ and $2R$, using boxes small enough for the fixed-patch surgery collars to embed. Call a box defective if at least half its nine-cells fail the good-cell test. Use the same bulk cost $A=\min\{\epsilon^2/[8(D+1)^4],b\eta^2/2\}>0$ as in the surgery. There are at least $R^4/2$ bad cells on this event. Its unnormalized integral carries a cost at least $\beta A R^4/2$. On the denominator side fix fine and intermediate angle caps small enough that the total bulk cost is at most $\beta A R^4/8$. The fine Wilson mixed plaquettes cost at most $C_1\beta R^3$. The two Haar interpolation factors cost at most $C_2 R^4$ in the logarithm: cap radii and patch are fixed, and there are at most fixed multiples of $R^4$ links of each species. The same constants work for every $F_k$, by the tensor-valued interpolation and degree bounds 48 and 24. All unaffected tag factors cancel after the expanded variable intermediate collar is chosen and the intermediate cap interpolation is done before the fine cap interpolation. Thus by fixing $R_0$ with $C_1/R_0\le A/8$ and subsequently $\beta_0$ with $C_2/\beta_0\le A/8$, for $R\ge R_0,\ \beta\ge\beta_0$ the defect probability of each block is at most $\exp[-\beta A R^4/8]$. There is no union-volume price in an expected *fraction*.

**Nondefective block.** Let $X^2=\|x\|^2$ and $Y^2=\|y\|^2$ be the squared norms on all fine and intermediate sites of the block. Write $J_0$ for its joint Hermitian form at mass zero, using only internal fine kinetic bonds, $W$ for the corresponding Wilson half-gradient, and $B=\|Q_1x-\sqrt3y\|$. Each good nine-cell has full local lower constant $c=121997/4104000$. Keep half this lower estimate on every good cell and keep half the original nonnegative fine energy and first-row penalty throughout the block. Thus $X_{\rm good}^2\le2J_0/c$ and $W+B^2\le2J_0$.

With one fine site per entry write $f_i=\|x_i\|$, and let $\bar f$ be its average on all $n$ fine sites in the block. The good cells contain at least $n/2$ sites. The triangle inequality on good sites gives $n\bar f^2\le4\|f_{\rm good}\|^2+4\|f-\bar f\|^2$. The first positive Neumann eigenvalue for an unweighted path of length $L$ sites is $4\sin^2(\pi/(2L))\ge4/L^2$. Tensoring the four path graphs therefore gives
$$
\|f-\bar f\|^2\le(18R)^2 W/2 .
$$
Here each scalar edge difference is bounded by the norm of the covariant fine difference, also at a thermal seam. Consequently
$$
X^2\le [8/c+5(18R)^2]J_0,\qquad
Y^2\le(2/3)(B^2+X^2).
$$
For $R\ge1$ this implies $J_0\ge(a_0/R^2)(X^2+Y^2)$, with
$$
a_0=\big[(5/3)(8/c+5\cdot18^2)+4/3\big]^{-1}
=365991/1152823688 .
$$
Writing $\delta=\max(-m,0)$, the actual mass changes $J_0$ by $mX^2$, retaining the joint lower bound $a_0/R^2-\delta$.

**Rank and expectation.** Require $y=0$ in defective boxes. In each such box, the three-cell variance bound $X^2\le(49/2)W+\|Q_1x\|^2$ makes its fine-only form at least $(2/49-\delta)X^2$. Since $a_0<2/49$, the preceding lower bounds sum across the whole lattice; the omitted fine edges are nonnegative. For $u\ge0$ assume $a_0/R^2>\delta+u$. Substituting the actual Schur lift $x=\sqrt3L_1^{-1}Q_1^\dagger y$ gives a lower form strictly above $u\|y\|^2$ on this intermediate test space. In particular it bounds the full image norm from below there. For either the Hermitian eigenvalues of $\operatorname{Re}L_2$ at most $u$, or the singular values of $L_2$ at most $u$, their count is at most 972 times the **number of final nine-cells** in defective boxes. Each such cell has 81 intermediate sites of twelve complex components. Dividing by the total dimension $972V_2$ and taking expectations gives $\exp[-\beta A R^4/8]$: the sum gives each block its own deterministic size divided by $V_2$, and these weights sum to one. There is no assumption of independent neighboring blocks.

On a fine $N^4$ torus take $R$ to be the integer part of a fixed sufficiently small positive fraction of $\min\{(\delta+u)^{-1/2},N/9\}$. For boxes which cross a coordinate seam use their periodic lifts. Choose the fraction below $\sqrt{a_0}$ and small enough that even the longest box and its collar embed. With $\delta+u$ sufficiently small and $N$ sufficiently large, $R\ge R_0$ and its integer part is at least half the original positive real choice. At $\delta+u=0$ use only the size bound. Up to a fixed positive constant $a$ in the exponent, the expected relative count in either window is bounded by
$$
\exp[-a\beta\min\{(\delta+u)^{-2},N^4\}].
$$
On rectangular tori $N$ in the size cutoff is the smallest fine period. The bound is in the original singular units; the spectral window for $L_2^\dagger L_2$ would be $[0,u^2]$.

**Fixed-stiffness weak limits.** Take $m=0$, fixed $\beta\ge\beta_0$, and let $\nu$ be any subsequential weak limit of the normalized expected singular-value distributions as the smallest period tends to infinity. Such subsequences exist because $\|L_2\|\le4+3/(1/54-1/2592)$ uniformly. For sufficiently small $u\ge0$ and $t>0$ use the relatively open interval $[0,u+t)$ in the nonnegative real axis. Portmanteau yields
$$
\nu([0,u])\le\liminf_j\nu_{N_j}([0,u+t))\le e^{-a\beta/(u+t)^2}.
$$
Letting $t$ decrease to zero excludes an atom at zero and gives the same bound with $u$ for $u>0$. The same reasoning applies to the Hermitian distribution at $m=0$, for which the global recentering bound gives nonnegative support. For any $p>0$ and sufficiently small fixed $u_0>0$, the layer-cake formula bounds the inverse moment by
$$
\int s^{-p}\,d\nu(s)\le u_0^{-p}
 +p\int_0^{u_0}u^{-p-1}e^{-a\beta/u^2}\,du<\infty .
$$
In fact $\int e^{t/s^2}\,d\nu(s)<\infty$ for $0<t<a\beta$. A quantitative finite-volume variant concerns clipped inverse moments: if $\Lambda_N\to\infty$ and $\Lambda_N e^{-a\beta N^4}\to0$, then the integrals of $\min(s^{-p},\Lambda_N)$ converge along the weakly convergent subsequence to its inverse moment. To see this, cap first at a fixed $M$, pass to the weak limit on the resulting continuous bounded test, and bound the remaining integrated tail by $\int_M^\infty e^{-a\beta t^{2/p}}\,dt+\Lambda_N e^{-a\beta N^4}$. The estimate makes no claim about inverse moments without clipping on finite tori. For negative fixed $m$, the $\delta$ term permits positive limiting weight at the origin.

This independent analytic AI review verified the Poincaré factor, the defective-box masking and the weak-limit direction. No cluster calculation or external posting was made.

[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[surgery]: log_sign_surgery_review.md
[good]: absolute_joint_mean.md
