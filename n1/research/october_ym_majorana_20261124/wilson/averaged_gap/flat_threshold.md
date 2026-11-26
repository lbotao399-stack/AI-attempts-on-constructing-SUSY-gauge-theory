# The October reference gap on the entire flat Bloch zone

For $-1/2592\le m\le0$ consider the conditional mean of the Hermitian part of $L_2$ at a flat fine field under the original outgoing October transition at stiffness $z$. On the PR 167 thermal field, its lowest eigenvalue is below $1/72$ for $0\le z\le3$. For every flat fine holonomy its lowest eigenvalue is above $1/72$ for $z\ge4$. These bounds are uniform in the volume. The argument treats each continuous final Bloch momentum, including the neutral antiperiodic sector. [Physical matrices](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md#L39-L85) · [Exact cell Gram](conditional_coarse_gap_review.md) · [Rational certificate](certify_bloch_gap.py)

Write $q=I_3(z)/I_1(z)$, with $q(0)=0$, for the one-link adjoint mean. It increases with $z$. For $s=|\cos\theta|$ the folded density is proportional to $\sqrt{1-s^2}\cosh(zs)$, and $q=(4\mathbb E s^2-1)/3$. Its derivative is $4/3$ times the covariance of the two increasing functions $s^2$ and $s\tanh(zs)$. The positive Bessel series, bounded after 25 terms by a geometric tail in the checker, gives $q(3)<1/4$ and $q(4)>17/50$.

Use $M(q)$ for the $81$-site mean Gram of the [path calculation](conditional_coarse_gap_review.md). Its entries have nonnegative polynomial coefficients. For $z\le3$, the charged constant trial on the PR field has Rayleigh value at most
$$
\frac{3m}{1+m}+\frac1{81}
\sum_{\substack{v,w\in\{-1,0,1\}^4\\\mathrm{cell\ sites}}}
M(1/4)_{vw}
=\frac{3m}{1+m}+\frac{926531}{71663616}<\frac1{72}.
$$

**Fine and intermediate aliases.** In a flat color frame choose the central intermediate alias $p$ in $[-\pi/3,\pi/3]^4$. The other 80 aliases are its shifts by $2\pi/3$ in one or more directions, taken modulo $2\pi$. For any intermediate alias $p'$ with one component of absolute value at least $u$ in $[-\pi,\pi]$, all its fine aliases have a component of absolute value at least $u/3$. Thus their Hermitian fine Wilson form dominates $aI$ with $a=m+1-\cos(u/3)$. For $a>0$, complete the first lifted square on that Fourier fiber. The block $Q_1$ is a coisometry in the flat frame. Minimizing $a\|x\|^2+\|Q_1x-\sqrt3 y\|^2$ in the auxiliary fine spinor $x$ gives $3a\|y\|^2/(1+a)$. Substituting the actual first Schur test gives this same lower bound for $\operatorname{Re}D_1(p')$.

If some $|p_\mu|\ge1/3$, every alias satisfies this condition with $u=1/3$ and has first Schur part above $1/72$. If all $|p_\mu|<1/3$, every other alias has a component larger than $2\pi/3-1/3>5/3$ in absolute value and has first Schur part above $1/3$. Both rational comparisons follow from $1-\cos v\ge v^2/2-v^4/24$ at $v=1/9,5/9$. On the central alias the source's mass recentering gives $\operatorname{Re}D_1(p)\ge-3I/2591$. In what follows the high block after subtraction of the target has lower bound $h=1/3-1/72$. [Mass recentering](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fe36a1e907970591eebf7bf74ef593c8575279b0/n1/research/cliff40_20261126/15/joint_domain/complete_mass_recentering.md)

**The eight rational intervals.** The central alias is the unit cell wave $u_p(v)=e^{iv\cdot p}/9$. Let $r_v(q)$ be the sum of row $v$ of $M(q)$ and write $A(q)$ for the site average of these row sums. Define $C(q)$ by averaging the same entries with the factor $|v-w|^2/4$ inside each row, and $N(q)$ as the site average of the squares $r_v(q)^2$. The reflection and permutation symmetries cancel mixed coordinate products and equate the four diagonal ones. Therefore $\cos x\ge1-x^2/2$ gives
$$
\langle u_p,M(q)u_p\rangle\ge A(q)-|p|^2 C(q)/2,
\qquad \|M(q)u_p\|^2\le N(q).
$$
The second inequality follows by the triangle inequality in each row. Each of $A,C,N$ has nonnegative polynomial coefficients. Here $|p|^2<4/9$. For $j=34,\ldots,41$ and $j/100\le q\le(j+1)/100$, the scalar Schur margin above $1/72$ is bounded below by
$$
-\frac3{2591}-\frac1{72}
+A(j/100)-\frac29 C((j+1)/100)-\frac{N((j+1)/100)}h .
$$
The off-diagonal coupling is the projection of $M(q)u_p$ onto the other aliases, and their full Gram contribution is positive. The checker takes one endpoint and path per shell, generates every right endpoint and every shortest right path, and includes the shell multiplicities. Signed coordinate permutations justify the representative for these scalar row sums. The minimum of the eight displayed bounds is exactly $210601235582205485377667293/230615092887552000000000000000>0$.

**The remaining stiffnesses.** For $21/50\le q\le1$ use $\mathbb E(Q_2^\dagger Q_2)\ge(\mathbb E Q_2)^\dagger\mathbb E Q_2$. The latter is the Gram of the row with entries $q^{k(v)}/9$ at sites of depth $k(v)$. Its squared norm is $T(q)=[(1+2q^2)/3]^4$. Its squared overlap with $u_p$ is the product of the four factors $(1+2q\cos p_\mu)^2/9$. Since $\cos p_\mu\ge17/18$, this overlap is at least $w(q)=[(1+2(17/18)q)/3]^8$. Eliminating the high block of this rank-one Gram plus $hI$ gives a central gain at least
$$
\frac{w(q)h}{h+T(q)-w(q)}
=\left[\frac1{w(q)}+\frac{T(q)/w(q)-1}{h}\right]^{-1}.
$$
The function $w$ increases. The ratio $T/w$ decreases up to $q=17/18$ and increases thereafter, as differentiation gives its derivative the sign of $q-17/18$. Its value at one is below its value at $21/50$ by rational comparison. Thus the displayed gain is bounded below by its value at $21/50$. After adding the original $-3/2591$ and subtracting $1/72$, the remaining margin is $328085615451319380962/4502582554292963591668275>0$. This covers the full interval from $q(4)$ to one. All spin directions have the same Hermitian first symbol; the argument applies independently to every color twist.

### The cluster stiffness interval

For every flat fine holonomy and every $-1/2592\le m\le0$, the conditional Hermitian mean exceeds $I/72$ for $z\ge339/100$ and exceeds $I/64$ for $z\ge91/25$. At $m=-1/2592$ the charged sector of the original thermal fine field gives an eigenvalue below $1/72$ for $0\le z\le1669/500$. At every compatible finite volume there is at least one crossing between these two bounds by continuity of the finite matrix. The calculation uses the Euclidean length of the central alias, subtracts its component from the high-block coupling, and retains the Bessel-series remainder. [Exact certificate](sharp_flat_crossover.py) · [Rational margins](sharp-flat-crossover.json) · [Independent proof and two-component trial](sharp_crossover_review.md)

On $216^4\to72^4\to24^4$ the mean-first calculation used 1,820 charged and 5,460 neutral Bloch representatives. The second and third columns below are binary64 results. The last column counts individual sampled Rayleigh quotients below $1/72$ in the first complete seed quartets from two production jobs, four draws per stiffness.

| $z$ | Smallest eigenvalue of the conditional Hermitian mean, rounded | Mean eigenpair residual, upper bound | Individual draws below $1/72$ |
|---:|---:|---:|---:|
| 3.64 | 0.016610212 | $2\cdot10^{-15}$ | 4/4 |
| 3.66 | 0.016809859 | $3\cdot10^{-15}$ | 0/4 |
| 3.68 | 0.017011386 | $5\cdot10^{-15}$ | 0/4 |
| 3.70 | 0.017214794 | $3\cdot10^{-15}$ | 0/4 |

A sampled Rayleigh quotient supplies a trial upper bound. For this same fixed fine field, at any fixed finite stiffness in the table the least sampled Hermitian eigenvalue tends in probability and in mean to $-3/2591$ as the volume grows. Thus the lower limit of the difference between the mean-first minimum and the expected individual minimum is at least $1/64+3/2591$. [Mean-first matrix and outputs](b08-mean216.json) · [CRC-checked samples](b08-sampled216-first16.rows) · [Sample replay](check_crossover216.py) · [Thermodynamic edge proof](rare_box_review.md)

A larger cluster checkpoint contains the first 128 seeds of each of the 16 original $144^4$ shards and complete seed quartets from three $216^4$ jobs. For the same flat incoming field and $m=-1/2592$, the table counts recorded individual Rayleigh quotients below $1/72$. Every retained pair has residual at most $10^{-8}$ and its distance from the threshold exceeds its reported residual.

| Fine side | $z=3.64$ | $z=3.66$ | $z=3.68$ | $z=3.70$ |
|---:|---:|---:|---:|---:|
| 144 | 256/256 | 117/256 | 0/256 | 0/256 |
| 216 | 10/10 | 2/10 | 0/10 | 0/10 |

At $z=3.66$ both sizes now exhibit draws on each side. The rigorous bound for the lowest eigenvalue of the conditional **mean** in this parameter range is $1/64$ from below. The recorded Ritz values concern single draws; a Ritz value above the threshold cannot exclude an undetected lower mode. [Matched raw rows](b08-gap-144-216-matched.rows.gz) · [Seed, residual and decimal comparisons](check_matched_gap.py)
