# Independent review of the box sampler and the positive endpoint reference

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review, 29 November 2026 in Los Angeles. Original Wilson–Majorana B08.3, issue 149, input `6e6b8a885167a7d4005d531344b4b8f713c34380`. The coordinating author proposed the rank comparison and recursive regularized sampler. I check both and apply the existing ordered mass comparison to sample the entire cap from the physical positive endpoint.

**Box comparison.** Take the original thermal Wilson matrix $D$ at a real cap mass $m$, $V=N^4$ and $\beta=4\log N$. Assign the four positively oriented gauge links to their tail site, even when their heads lie outside the current box. Include hops only when both endpoints lie in the box and gauge plaquettes only when all their link basepoints lie there. Retain the original periodic or antiperiodic signs on any included wrap. This convention makes single-site proposals Haar and gives independent child fields on cutting. Denote by $R_\epsilon=\det(D^\dagger D+\epsilon^2 I)^{1/4}$ the positive envelope at $\epsilon>0$ for each box. The direct-sum child envelope is its children's product.

For a parent of longest side $s$, the cut perturbation vanishes outside the site rows incident to newly present hops. Only a bounded number of coordinate hyperplanes meet the cuts or inherited periodic seams. There are $O(s^3)$ affected sites, including both endpoints of each removed bond. Thus the rank $r$ is at most twelve times this number. Both the parent and child direct-sum operators have norm at most $|4+m|+8$, since every restricted shift is contractive. Rank interlacing gives a discrepancy of at most $r$ in the number of singular values above any threshold, by restricting each trial space to the kernel of the perturbation or its reverse. Integrate these counts against the derivative of $\tfrac14\log(u^2+\epsilon^2)$ for singular value $u$. The common zero-threshold term cancels. With $\kappa_\epsilon=\sqrt{(|4+m|+8)^2+\epsilon^2}/\epsilon$ one obtains

$$
 \left|\log\frac{R_{\epsilon,\mathrm{parent}}}{\prod_{\mathrm{children}}R_\epsilon}\right|
 \le \tfrac r2\log\kappa_\epsilon .
$$

There are also $O(s^3)$ newly included plaquettes of individual price at most two. Propose independent exact child fields. Accept with probability equal to the new Wilson factors times the displayed parent/children envelope ratio divided by $\kappa_\epsilon^{r/2}$, using a deterministic geometric upper bound on $r$. This probability is at most one and at least $\exp[-O(s^3)(\beta+\log\kappa_\epsilon)]$. On rejection redraw every child independently. On success the unnormalized parent density is exactly its Wilson weight times $R_\epsilon$. The sum down a branch of $\lceil N/2^j\rceil^3$ over dyadic levels $j$ is $O(N^3)$. Each node has at most sixteen children. Iterating the expected-cost recurrence gives $N^{O(1)}\exp[O(N^3)(\beta+\log\kappa_\epsilon)]$ operations per independent field, with polynomial dense linear algebra per attempt. These are counts for exact arithmetic, Haar and real random draws and exact acceptance tests; they give no floating-point or bit-cost certification. The [earlier pure-gauge recursion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/independent_ward_sign.md) gives the gauge part and geometric recursion. Its signed relative-error theorem has separate mass hypotheses.

**Cofactor operator.** The unitary skew normal form of $CD$ consists of two-dimensional skew blocks with nonnegative amplitudes $s_j$ and determinant modulus $s_j^2$. The charge matrix $C$ is unitary, so these are the paired singular values of $D$. For invertible $D$ the entire antisymmetric cofactor operator is, up to transpose and fixed orientation, $\operatorname{Pf}(CD)(CD)^{-1}$. Its operator norm is the product of all $s_j$ except one smallest. This identity for the norm extends to singular $D$ by continuity of the polynomial cofactors and of the ordered singular values. Hence the oriented Pfaffian divided by $R_\epsilon$ has absolute value at most one, and the full two-gluino cofactor divided by $R_\epsilon$ has operator norm at most $1/\epsilon$. For the latter, bound each undeleted $s_j$ by $\sqrt{s_j^2+\epsilon^2}$ and the omitted reciprocal factor by $1/\epsilon$. No inverse is used at a zero. Absolute Monte Carlo errors under this positive law are in units of its own partition to the appropriate power.

**One physical reference for the full signed cap.** Let $a=1/2592$ be the prescribed positive endpoint. The original zero-mass scalar part $\operatorname{Re}D_0$ is nonnegative, also on every cut box by compression. For $-a\le m\le a$ one has

$$
 D_a^\dagger D_a-D_m^\dagger D_m=(a-m)(2\operatorname{Re}D_0+(a+m)I)\ge0 .
$$

The min-max principle orders every singular amplitude at $m$ below the corresponding one at $a$. At $a$ all singular values are at least $a$ by accretivity. Its oriented Pfaffian is positive in every box, by continuous deformation from vanishing hops with scalar part bounded below by $a$. Thus the preceding recursive sampler applies to the unregularized Pfaffian at $a$: integrate the singular counting comparison on $[a,|4+a|+8]$ against $du/(2u)$. The same work bound holds with $\log[(|4+a|+8)/a]$ in place of $\log\kappa_\epsilon$. The ordered-amplitude comparison now gives, simultaneously at every mass in the original cap,

$$
 \frac{|\operatorname{Pf}(CD_m)|}{\operatorname{Pf}_a}\le1,
 \qquad
 \frac{\|\text{two-gluino cofactor at }m\|}{\operatorname{Pf}_a}\le\frac1a .
$$

Here the denominator denotes the original positively oriented endpoint Pfaffian. The [mass ordering and complementary source norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9862aa2a5fe6493ebf35960501100dab6570dc5f/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_source_curvature_rate.md) were proved in the October packet. This application uses its ordering with the predetermined endpoint reference at all physical masses.

For a signed first moment independently average the probe origin over the spatial torus in each history. Spatial translation invariance of the reference and of the reweighting denominator preserves each complete signed mean and their independent products. The spatially summed sink and averaged source maps have operator norms at most $12N^{3/2}$ and $12N^{-3/2}$ respectively, by the [six clover planes and source bounds](endpoint_parts.md). Centered differences have total absolute coefficient one. The two original spin readouts have norm one and their trace costs at most four. Thus every averaged one-history raw row divided by the positive endpoint Pfaffian is bounded by $576/a$ in absolute value. Each symmetrized signed determinant or numerator of two independent histories, with its two reference Pfaffians divided out, has absolute value at most $B=2(576/a)^2$ uniformly in $N$ and real $m$ on the cap. Its expectation is the original physical unnormalized polynomial divided by $Z_N(a)^2$. The physical partition at the target mass can also be measured in units of $Z_N(a)$ by the bounded vacuum ratio. A ratio of estimated means needs its own lower denominator bound. For the point-probe sign parts taken separately the projection need not commute with $\max(\pm K,0)$. Keeping the point source gives the one-history absolute bound $576N^{3/2}/a$.

**Simultaneous additive error.** For a desired absolute error $\eta>0$ on either signed polynomial in units of $Z_N(a)^2$, $n$ independent history pairs give failure probability at most $2\exp[-n\eta^2/(2B^2)]$ at one fixed mass by Hoeffding's inequality. A common set of histories estimates both real mass polynomials over the full cap. Indeed each sampled signed cofactor is polynomial in $m$, and the reweighting denominators depend only on $a$. The sample mean minus its true mean is a real polynomial of degree at most $d=12V$ in either channel. Markov's polynomial derivative inequality on $[-a,a]$ bounds its supremum derivative by $d^2/a$ times its supremum norm. On a uniform grid with $J=2d^2$ intervals the nearest grid point is within $a/J$; hence the supremum norm is at most twice the largest grid absolute value. A union bound at error $\eta/2$ over both channels gives simultaneous failure probability at most

$$
 4(J+1)\exp[-n\eta^2/(8B^2)].
$$

**Deterministic mass attenuation.** The coordinating author proposed using the trace of the positive squared-singular-value difference to estimate the loss against the fixed positive reference when $m<a$. Here $M=8+a$ bounds $\|D_m\|$ on the whole cap. In each lattice direction the covariant shift commutes with the orthogonal complementary spin projections. The sums of a projected forward shift and the complementary projected reverse shift are unitary on the full torus, with both original seam signs. The four directional hopping terms therefore cost at most four in operator norm. Their compressions to cut boxes are contractions.

On the full torus the hopping terms have zero trace since they connect distinct sites. The ordered squared singular-value differences for the $6V$ paired amplitudes $s_j$ then obey

$$
 \begin{aligned}
 \sum_{\substack{j\\\mathrm{singular\ pairs}}}
 [s_j(a)^2-s_j(m)^2]
 &=\tfrac12\operatorname{Tr}(D_a^\dagger D_a-D_m^\dagger D_m)
 =6V(a-m)(8+a+m),\\
 0\le s_j(a)^2-s_j(m)^2
 &\le\|D_a^\dagger D_a-D_m^\dagger D_m\|\le2M(a-m).
 \end{aligned}
$$

The individual estimate follows from the finite-dimensional eigenvalue min-max inequality and $\|D_a\|+\|D_m\|\le2M$. Each ratio $s_j(m)/s_j(a)$ is at most $\exp[-(s_j(a)^2-s_j(m)^2)/(2M^2)]$ by $1-x\le e^{-x}$. This holds also for $s_j(m)=0$. The cofactor norm omits the smallest amplitude, at a cost of at most $2M(a-m)$ in the summed difference and at most $1/a$ in the remaining reference reciprocal. Therefore

$$
 \frac{\|\text{two-gluino cofactor at }m\|}{\operatorname{Pf}_a}
 \le a^{-1}\exp\!\left[
 -\frac{(a-m)[6V(8+a+m)-2M]}{2M^2}\right].
$$

For the vacuum Pfaffian the same argument retains the entire trace and omits the factor $a^{-1}$. For the translated two-history numerator or determinant, square the attenuation in this display and multiply by $B$. At $N=36$ and $m=-a$, $6V=10077696$ and exact substitution in the resulting bound gives

$$
 B=4458050224128<2^{43},\qquad
 \frac{2a[8(6V)-2M]}{M^2}
 =\frac{417942125564}{430023169}>971>1118\log2 .
$$

The last comparison uses $\log 2<7/10$, obtained from $e^{7/10}>1+7/10+(7/10)^2/2+(7/10)^3/6>2$. Each such real normalized kernel lies strictly below $2^{-1075}$ in absolute value, half the smallest positive binary64 subnormal. In round-to-nearest binary64 its exact value rounds to signed zero even if the linear algebra was exact. At a fixed mass one may factor out the positive deterministic attenuation before estimating the expectation, using logarithmic scaling or sufficient exponent range throughout the calculation. This rescales the additive error by the same known factor and preserves the sign. The exponential scale is known here only as an upper bound.

The physical endpoint signs and the admissibility of a crossing remain open. Additional Map 1.5.0 credit is zero.
