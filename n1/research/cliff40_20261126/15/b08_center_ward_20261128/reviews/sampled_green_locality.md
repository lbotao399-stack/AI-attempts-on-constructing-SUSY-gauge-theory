# Exponential decay of sampled joint and second-lift Green blocks

Independent review by OpenAI Codex, issue 149, 30 November 2026. Fix the October patch order, the calibrated small cutoffs (or the proved closed uniqueness margin), two factor-three steps, $9\mid N$ and outgoing stiffness $z=4\kappa\log N$, $\kappa>0$. Let $\mathcal L(m)$ be the joint fine/intermediate precision with the terminal fermion at zero and let $L_2(m)$ be its intermediate Schur complement. For every fixed $s>0$ there are $C_s,\mu_s>0$ such that on sufficiently large tori
$$
 \mathbb E\!\left[\|\Pi_X\mathcal L(m)^{-1}\Pi_Y\|^s\,\middle|\,U\right]
 \le C_s e^{-\mu_s d(X,Y)} .
 \tag{1}
$$
Here $\Pi_X,\Pi_Y$ project onto the fine and intermediate sites of the rectangles specified below, and $d$ is the ordinary rectangle graph distance. The estimate holds uniformly over fine fields and $m\ge0$, under the original outgoing gauge law and under each of its normalized nonnegative absolute joint Pfaffian or full raw source-comass tilts. The intermediate compression yields (1) for $L_2^{-1}$. The constants can also be chosen uniform at $m=-12/(25\beta)$ on fine fields satisfying $\operatorname{Re}D_W(m)\ge cI/\beta$ for fixed $c>0$. [Original two-step matrix][matrix] · [Sampled cell estimates](sampled_superbox_gap.md) · [Tilted local probabilities](joint_pfaffian_inverse_moments.md)

**Local floor and joint tails.** Partition the final lattice into rectangles of side between $A$ and $2A$ in each direction, for a sufficiently large fixed integer $A$ depending on the patch. Choose a deterministic interior final cell in each rectangle. It may be taken far enough from the rectangle boundary that its centered nine-cell and the fine anchor-path enlargement in the sampled bound are inside that rectangle. Call the rectangle good if its chosen cell's 216 internal noise chords all pass the fixed tolerance. Every right-hand test row uses its complete shared gauge tag. Conditional on a tag, distinct chosen cells have disjoint noise bonds. Under a source tilt, the local one-link tail holds conditionally on the other outgoing bonds. Iterating the single-cell estimate therefore gives, for every prescribed set of $b$ distinct rectangles,
$$
 \Pr\{\text{all }b\text{ rectangles bad}\mid U\}\le q^b,\qquad
 q\le N^{-\kappa\tau^2}
$$
eventually for the fixed chord tolerance $\tau>0$ from that estimate. The result survives the actual tag marginal. Choose the starting cutoff large enough for $16q^{1/4}\le1/2$.

Write $\Pi_{\rm good}$ for the direct sum of the good rectangle projections. Use the single approved anchor and the interior fine paths in each good rectangle to bound the joint kinetic form, first penalty and second penalty there from below by $g\Pi_X$, with $g>0$ independent of $N$. Summation only over good rectangles gives $\operatorname{Re}\mathcal L(0)\ge g\Pi_{\rm good}$. A version with overlapping fine enlargements uses exactly the bounded multiplicity factor in the original propagation proof. This estimate applies even when arbitrarily many other rectangles fail.

For every $v>0$, the smallest eigenvalue $\lambda$ of $\operatorname{Re}\mathcal L(0)$ satisfies $\mathbb E[\lambda^{-v}\mid U]\le C_v$. To see the distinction from a bound on the Schur matrix alone, in the two-endpoint determinant proof each passing small-threshold anchor gives $c_B t^2(\|x\|^2+\|y\|^2)$ for the **joint** quadratic form on a second partition of fixed width $B$, before any Schur substitution. The source-tilted probability bound is $N^4[C(1+z)^{5508}t^{1/4}]^{B^4}$. At the fixed threshold its separate rectangular bound is $N^{-p}$ with any prescribed $p$. Integrating the tail of $\lambda$ from zero to $N^{-1}$ and then to the fixed threshold gives the assertion by taking $B^4/8>v+4$ and $p>v$. These auxiliary partitions need not coincide with the locality partition. On the unweighted outgoing law one uses the same argument with exponent $3$ in place of $5508$. [Joint anchor inequality before Schur elimination](two_endpoint_inverse_moments.md) · [Full-comass fibre bounds](joint_pfaffian_inverse_moments.md)

**Weighted inverse.** Give a rectangle edge length one if its two endpoints are good, zero otherwise. Let $\rho(X,Y)$ be the resulting shortest-path length. On each rectangle multiply all its fine and intermediate spinors by $e^{a\rho(X,Y)}$ with $Y$ fixed, defining the diagonal operator $W$. The first averages, their adjoints and both Gram penalties are inside their rectangles, since these partition complete final cells and their first ancestors. Only the eight oriented fine Wilson hopping terms cross rectangle boundaries. Each is a spin projector times a gauge shift with the thermal seam and has norm at most one. An edge touching a bad rectangle has zero $\rho$ increment, while the other increments have absolute value at most one. Consequently
$$
 W\mathcal L(m)W^{-1}-\mathcal L(m)=\Pi_{\rm good}
 [W\mathcal L(m)W^{-1}-\mathcal L(m)]\Pi_{\rm good},\qquad
 \|W\mathcal L(m)W^{-1}-\mathcal L(m)\|\le8(e^a-1).
$$
For $m\ge0$ take $8(e^a-1)\le g/2$. The weighted operator then has real part at least $\tfrac12\operatorname{Re}\mathcal L(m)$, so
$$
 \|\Pi_X\mathcal L(m)^{-1}\Pi_Y\|\le 2\lambda^{-1}e^{-a\rho(X,Y)} .
 \tag{2}
$$
The lower right block of $\mathcal L^{-1}$ is $L_2^{-1}$, as $L_1$ is invertible by its deterministic first-lift bound.

**Ordinary distance.** If $\rho(X,Y)<d(X,Y)/2$, erase loops from an attaining path. Its $n\ge d(X,Y)$ edges have more than $n/2$ zero-length edges and hence at least $n/4$ distinct bad vertices; a path vertex covers at most two edges. Counting at most $8^n$ paths from $Y$ and at most $2^{n+1}$ vertex subsets gives, for $d=d(X,Y)\ge1$,
$$
 \Pr\{\rho(X,Y)<d/2\mid U\}
 \le\frac{2(16q^{1/4})^d}{1-16q^{1/4}}\le4\,2^{-d}.
$$
Split (2) at this event. Cauchy–Schwarz and the $2s$ inverse moment give a sum bounded by $C_s(e^{-asd/2}+2^{-d/2})$, also after increasing $C_s$ at $d=0$. This proves (1). The rectangle sizes and the two blocking factors are fixed, so ordinary fine-site distance differs from a constant multiple upper bound in rectangle distance only by a fixed endpoint allowance.

**Negative mass on the good fine sector.** Let $P_f$ project onto the fine layer. If $m<0$ and $\operatorname{Re}D_W(m)\ge h'I$, then $\operatorname{Re}\mathcal L(m)\ge h'P_f$ by the two positive squares. Thus
$$
 \operatorname{Re}\mathcal L(0)=\operatorname{Re}\mathcal L(m)+|m|P_f
 \le (1+|m|/h')\operatorname{Re}\mathcal L(m).
$$
Use $g/(1+|m|/h')$ and $\lambda/(1+|m|/h')$ in (2). For the tilted law at this negative mass the one-link polynomial bounds used above apply with the actual mass in the tilt: their bounds are independent of the coefficients. The massless form to which the probabilities are applied is the same geometric test at these outgoing links. At $|m|=12/(25\beta)$ and $h'\ge c/\beta$ the comparison factor is at most $1+12/(25c)$. The bad fine fields at that negative mass and the nonlinear generated C15 interactions are outside this Green-block estimate.

[matrix]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L39-L85

**Fixed-depth extension.** In a nested ratio-three history of fixed depth, assign every retained site to its final ancestor rectangle. The joint interlayer squares then commute with the same distance weight, leaving only the eight fine Wilson hops. The [finite-depth source bound](finite_depth_joint_source_caps.md) controls any specified set of flagged raw edges after the original nested tag integrations, and its determinant anchor bounds the smallest Hermitian joint eigenvalue before inversion. Choosing the deterministic candidates with pairwise disjoint ancestor footprints gives the simultaneous bad-rectangle estimate and inverse moments used in (2), now with constants depending on depth. Thus (1) extends to every such fixed depth under that source's closed-margin and two-sided logarithmic stiffness hypotheses. For intermediate Schur inverses use the corresponding prefix and its own clamped law. The negative-mass comparison on $\operatorname{Re}D_W(m)\ge h'I$ holds with the same factor $1+|m|/h'$ at every depth.
