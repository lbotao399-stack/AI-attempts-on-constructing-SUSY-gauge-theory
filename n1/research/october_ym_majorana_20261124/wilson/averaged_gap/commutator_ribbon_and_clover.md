# The commutator ribbon and the complete electric–magnetic clovers

Issues 85 and 149, October recovery and Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex calculation on `7b4b52cf6309354e63489009bdc02486cfc42303`. Take the original positive-mass law at $m=1/2592$, $3\mid N$, and $\beta=4\log N/K$ for fixed $K>0$. Bounds below enclose the limiting coefficients.

| Original observable | Lower bound | Upper bound |
|---|---:|---:|
| $\lim \beta^2\mathbb E\lvert PQP^{-1}Q^{-1}-1\rvert^2$ for complementary plaquettes at one site | $6$ | $6$ |
| $\lim \beta^2\mathbb E\lvert C(C')^{-1}-1\rvert^2$ for that commutator $C$ and its parallel-transported unit translate $C'$ | $12227695/10^6$ | $12227702/10^6$ |
| $\lim \beta^2\mathbb E[\lvert F_{01}\rvert^2\lvert F_{23}\rvert^2-(F_{01}\cdot F_{23})^2]$ for the original four-leaf electric and magnetic clovers $F$ at one site | $703125/10^6$ | $703141/10^6$ |

All limits are along $N\to\infty$. The first uses the unit-quaternion chord with $|P-1|^2=2(1-\operatorname{tr}_{\mathbf 2}P/2)$. The last is a local fourth moment in the complete physical vacuum. The long-time Ward products also contain the gluino propagator between their two marked sheets. [Four-face comparison](positive_mass_ribbon_fourth_moment.md) · [Independent calculation](commutator_ribbon_coefficient_review.md)

**From the October walk to the physical ribbon.** The [directed-face identity](../../october/OctoberRibbonFaces.lean) reads each backward face as a conjugate of the inverse positive plaquette at its stored link base. The [free reduction](../../october/OctoberReducedRibbon.lean) preserves both boundary transports and the original visit of every surviving step. For a deterministic reduced walk of length $\ell$ lifted to the integer lattice, pair opposite traversals of each transverse edge. Let $n$ count transverse occurrences, $b$ count pairs, and $r=n-2b$ count remaining occurrences. Write $a_p$ for the supremum of the $L^p$ norms of the single plaquette chords. Then the $L^2$ chord of its width-one ribbon is bounded by
$$
 r a_2+\left[\binom n2+b\{1+\ell(\ell-1)\}\right]a_4^2.
$$
The ordered-product remainder costs $\binom n2a_4^2$. The two lower paths to a paired face end at the same lifted site. Their relative transport is a closed subpath of length at most $\ell$. Sorting its axes needs at most $\binom\ell2$ plaquette swaps. Changing the conjugation of a single face therefore costs at most $2\binom\ell2 a_4^2$ by Hölder. In the common frame the inverse pair has summed increment $P+P^{-1}-2=-|P-1|^2$. The physical one-face exponential moment gives $a_4^2\le C_m/\beta$. For the commutator of two elementary plaquettes all transverse occurrences pair. [Ordered-product and lifted-base proof](balanced_ribbon_fourth_moment_review.md)

**The leading term.** Choose $P$ in plane $01$ and $Q$ in plane $23$. At the lower base put $X=\sqrt\beta\operatorname{Im}P$ and $Y=\sqrt\beta\operatorname{Im}Q$. The identity $(C-1)QP=2\beta^{-1}X\times Y$ is exact. For the translated pair, conjugate both face matrices by the same connecting link before forming $X',Y'$. The physical sixth chord moments give
$$
 \|\beta(C-1)-2X\times Y\|_2
 \le 2\beta\,\|\,|P-1||Q-1|(|P-1|+|Q-1|)\,\|_2
 \le C_m\beta^{-1/2}.
$$
For momentum $k$ uniform on the four-dimensional Brillouin torus put $b_i=1-\cos k_i$. The one-color Maxwell curl variances in Fourier space have symbols $R=(b_0+b_1)/(b_0+b_1+b_2+b_3)$ and $1-R$. The mixed symbol vanishes since the curl rows have disjoint link components. The value at the single zero mode does not enter the integral. At one site each variance is $1/2$. At displacement $e_j$ the two covariances are $c_j=\mathbb E_k[R\cos k_j]$ and $-c_j$. Gaussian pairings of three colors give
$$
 \mathbb E_{\rm Maxwell}|X\times Y|^2=3/2,\qquad
 \mathbb E_{\rm Maxwell}[(X\times Y)\cdot(X'\times Y')]=-6c_j^2.
$$
Each term is a difference of products of real inner products, so the repeated and transported plaquettes are among the four-face tests. The first two coefficients are $4(3/2)=6$ and $4(3+12c_j^2)=12+48c_j^2$. In particular the physical $L^2$ chord for this balanced ribbon has a strictly positive limit after multiplication by $\beta$.

**Original clover normalization.** The four cyclic leaves enter each original curvature with quaternion-vector coefficient $1/2$. In plane $01$ the squared modulus of the Fourier multiplier is $W=(1+\cos k_0)(1+\cos k_1)$. Hence $v=\mathbb E_k[WR]$ is its scaled one-color variance. A coordinate reflection changes the sign of exactly one of any two distinct centered planes for a suitable reflected axis, so the six Maxwell planes have zero mutual covariance at a single site. After expanding all four leaves at each of the four insertions, Wick's formula gives the third coefficient, $(3v)^2-3v^2=6v^2$. All three limits have error bounded by $C_{m,\gamma}\beta^{-\gamma}$ for $0<\gamma<1/11$ by the four-rooted-face estimate. [Original curvature array](../ward_ensemble/wilson_gauge.py)

**Rational enclosures.** For the integration set $t_i=2+2\cos k_i$, $A=t_0+t_1$, $B=t_2+t_3$ and $u=(A+B)/16$. Then $R=(8-A)/(16-A-B)$, $W=t_0t_1/4$. By symmetry, inside integrals against functions of $A,B$, $1-\cos k_0$ can be replaced by $(8-A)/4$. Write $v=2-\mathbb E_k[(4-W)R]$ and $c_0=1/2-\mathbb E_k[(1-\cos k_0)R]$. For either nonnegative factor $f$, the finite geometric identity gives
$$
 0\le\mathbb E_k[fR]-\frac1{16}\sum_{\substack{0\le n<L\\\mathrm{geometric\ powers}}}\mathbb E_k[f(8-A)u^n]
 =\mathbb E_k[fRu^L]\le\mathbb E_k[fu^L].
$$
The constant Fourier coefficient of $(2+2\cos k)^n$ is $\binom{2n}{n}$. Binomial convolution therefore gives each expectation as a rational number. At $L=192$ the [checker](check_commutator_coefficients.py) verifies the displayed brackets and their containment in the $L=64$ intervals. Axis permutations and complementation give the same ribbon coefficient for every unit displacement.
