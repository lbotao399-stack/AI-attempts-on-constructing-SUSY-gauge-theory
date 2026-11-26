# The flat lattice entropy in the physical Wilson mass exclusion

For the four-dimensional Wilson forest calculation define the flat adjacency entropy per tangent coordinate by
$$
 c_{\rm flat}=\frac{1}{(2\pi)^4}\int_{[-\pi,\pi]^4}
 \log\left(8-2\sum_{\substack{1\le\mu\le4\\\mathrm{axes}}}\cos k_\mu\right)d^4k .
$$
The four $k_\mu$ are dimensionless lattice momenta. Let $x>2$ solve $\log x-c_{\rm flat}/3=1-1/x$. At physical running and fixed physical period, the [signed source and negative-Pfaffian estimates](funded_forest_mass_window.md) and [separated source bounds](funded_separated_sources.md) hold at every funded October prefix for each fixed $0\le b_0<2/x$, $m\ge-b_0/\beta$. For an original nonpositive bare mass trajectory supporting the [vacuum-domain supercharge and nonzero translation hypotheses](../signed_window/necessary_mass_for_supercharges.md), with $g_N^2=4/\beta$,
$$
 \liminf_{N\to\infty}\frac{-m_N}{g_N^2}\ \ge\ \frac1{2x}\ >\ \frac3{25}.
 \tag{1}
$$

**Conditional curvature cost.** In the [forced conditional box integral](funded_forest_mass_window.md), fix all independent October samples and the exterior of one open rectangle of volume $v$ and side lengths in $[B,2B]$. Force its scalar mass bonus and remove the terminal cells whose coefficients can vary or whose support meets the rectangle. The remaining fermion factor is positive. The other bonuses depend on disjoint internal bonds. The one-site inverse estimate bounds the derivative of the log Pfaffian on every internal unit-speed single-link rotation by a fixed constant, because its variation has only two hopping endpoints. Connecting two fiber configurations by at most $4v$ link geodesics bounds the ratio of their Pfaffians by $e^{Cv}$. The remaining terminal contact is constant.

For a fundamental plaquette product $U_p$, write its Wilson price as $1-\tfrac12\operatorname{Re}\operatorname{tr}U_p$. The Wilson density is proportional to the exponential of minus $\beta$ times the total price. Fix $\eta>0$. The numerator for the event that the sum of completely internal plaquette prices exceeds $\eta v$ has Wilson weight at most $e^{-\beta\eta v}$ after cancellation of completely exterior plaquettes. For the denominator, restrict every internal link to one fixed Haar cap about the identity. By continuity choose its radius so that the sum of all internal plaquette prices is at most $\eta v/4$ on this set, using at most $6v$ faces. The remaining plaquettes that vary meet a box face and cost at most $C v/B$ in total, since each price is at most two. The cap probability is at least $e^{-C_\eta v}$. Hence for sufficiently large $B,\beta$ the expensive event has conditional probability at most
$$
 \exp[-\beta\eta v+\beta(\eta v/4+Cv/B)+(C+C_\eta)v]
 \le e^{-\beta\eta v/2}.
 \tag{2}
$$
This comparison precedes the restoration of the sampled terminal factors.

**Fixed closed walks.** On the complementary event suppose that the internal Neumann half-Laplacian has a mode of energy $\le u/\beta$. Use its high-amplitude site set $S$, unit directions $n_i$, oriented tangent frames $P_i$, color transports $R_{ij}$ and tangent adjacency $A_{ij}=P_i^T R_{ij}P_j$ from the [correlated Gaussian trial](correlated_forest_mass.md). For each fixed profile tolerance the sum of squared bond mismatches $|n_i-R_{ij}n_j|^2$ on $S$ is at most $Cv/\beta$ and $|S|\ge(1-\alpha)v$.

Compose $R_{ij}$ on the left with a minimal rotation carrying $R_{ij}n_j$ to $n_i$, using inverse transports on reversed bonds. The adjusted transport preserves the normal and tangent splitting. Its Frobenius distance from $R_{ij}$ is $\sqrt{2}|n_i-R_{ij}n_j|$, since a rotation by angle $\phi$ has squared displacement $8\sin^2(\phi/2)$ as a matrix and $4\sin^2(\phi/2)$ on the moved normal. The tangent restriction of the adjusted transport is orthogonal. Products of the original tangent contractions and products of these restrictions on a fixed walk differ in norm by at most the sum of edge errors, by telescoping. For a closed walk the product of adjusted three-dimensional transports fixes the base normal. Its trace on the tangent plane differs from two by at most a constant times its Frobenius distance from identity. Another telescoping along the walk compares the adjusted product with the true adjoint holonomy.

A fixed zero-displacement lattice word is reduced to the empty word by moving inverse letters together and cancelling them. Each switch of distinct perpendicular axes inserts one elementary plaquette, up to conjugation and orientation. Collinear cancellations use no plaquette. This gives a finite filling of the fixed word inside a neighborhood depending only on its length. The distance of its true holonomy from identity is bounded by the sum of the filled plaquette distances. If the fundamental eigenvalues are $e^{\pm i\phi}$, the squared adjoint plaquette distance is $8\sin^2\phi\le16(1-\cos\phi)$. Over translated walks, the average of each edge error on $S$ is at most $C/\sqrt\beta$ by Cauchy–Schwarz. The average of each interior plaquette distance is at most $4\sqrt\eta$ on the cheap event. For each fixed word of length $n$, starts meeting a missing site or whose chosen filling reaches the box boundary number at most $C_n(\alpha+B^{-1})v$. Every contribution is bounded in absolute trace by two. Thus if $R_n$ counts the length-$n$ nearest-neighbor words of zero displacement in $\mathbb Z^4$,
$$
 \left|\frac{\operatorname{tr} A^n}{2|S|}-R_n\right|
 \le C_n(\alpha+B^{-1}+\beta^{-1/2}+\sqrt\eta).
 \tag{3}
$$
The constant may depend on the fixed profile tolerance. All link and sampling configurations satisfying the two box conditions obey (3).

**Entropy and order of limits.** The open graph is bipartite, $\|A\|\le8$, and its even trace powers are nonnegative. For $a=8+\tau$ with $\tau>0$ and every positive integer $J$ the Gaussian entropy therefore satisfies
$$
 \frac{\log\det(aI-A)}{2|S|}
 \le \log a-\sum_{\substack{1\le j\le J\\\mathrm{even\ walk\ lengths}}}
       \frac{\operatorname{tr} A^{2j}}{2|S|\,(2j)a^{2j}} .
 \tag{4}
$$
The flat Fourier moments give $R_{2j}$ in (4). At $a=8$ the infinite flat sum equals $c_{\rm flat}$ by monotone convergence of the even logarithm series. The symbol $8-2\sum_\mu\cos k_\mu$ is at least $4|k|^2/\pi^2$ on the centered torus, so both logarithmic singularities in the even representation are integrable. The same bound and Jensen's inequality give $c_{\rm flat}\ge\log4+\int_{-\pi}^{\pi}\log(2-2\cos t)\,dt/(2\pi)=\log4$, by applying concavity to the four one-axis contributions; the one-dimensional integral vanishes by the elementary log-sine integral. Also $c_{\rm flat}<\log8$. These bounds ensure the endpoint equation has exactly one root above two.

If $2\lambda u+c_{\rm flat}-3\log(1+4\lambda/3)<0$ for some fixed $\lambda>0$, first take $J$ large and then $\tau>0$ small so the flat truncated upper bound retains a strict margin. Next choose the profile tolerance, curvature budget $\eta$, and high-site deficit $\alpha$ small enough; choose the geometric constant to realize that deficit and take the cutoff large. Equations (3)–(4) bound the trial entropy on the cheap low-mode event. In the angular integral Markov estimate its positive upper expectation can be taken over the full forced deleted law. Thus the [Haar forest marginal and conditional one-link bound](correlated_forest_mass.md) apply directly; conditioning those links on the price event would change that calculation. Adding (2) gives a conditional $e^{-c v}$ bound for the entire low-mode event. The terminal restoration costs $e^{o(v)}$ uniformly over funded prefixes by the [cell deletion estimates](funded_forest_mass_window.md). The original bare integral omits the terminal factors.

Maximizing $2(\log y-c_{\rm flat}/3)/(y-1)$ over $y=1+4\lambda/3>1$ gives $2/x$ at $y=x$. The remaining gap for $b_0<u<2/x$ and the [thermal parity implication](../signed_window/multiseam_spacetime_thermal_parity.md) give (1).

For a rational comparison choose $u=12/25$, $\lambda=19/8$. The return counts $R_2,R_4,R_6,R_8,R_{10}$ are $8,168,5120,190120,7939008$. Indeed for length $2j$ sum $(2j)!/\prod_{\mu=1}^4(t_\mu!)^2$ over nonnegative four-axis occupancies with sum $j$. The strict negative exponent follows from
$$
 \frac{57}{25}-\sum_{\substack{1\le j\le5\\\mathrm{even\ walk\ lengths}}}
 \frac{R_{2j}}{2j\,8^{2j}}\ <\ 3\log(25/12).
$$
The first five terms of $\log(25/12)=2\sum_{\substack{j\ge0\\\mathrm{Taylor\ series}}}(13/37)^{2j+1}/(2j+1)$ give a positive margin of $50660771598104700239/763138663097230897971200$ in this inequality. [Exact replay](check_flat_forest_entropy.py). This rate bounds signed Majorana source magnitudes. B08 still requires the interacting Ward numerator and denominator at its tuned mass.

[Independent AI review of the conditional curvature cost](flat_forest_price_review.md) · [Independent AI review of the tangent traces](flat_tangent_entropy_review.md) · [Unrestricted tangent-field extremum](dyadic_two_scale_review.md) · [Independent extremum review](dyadic_forest_entropy_review.md)
