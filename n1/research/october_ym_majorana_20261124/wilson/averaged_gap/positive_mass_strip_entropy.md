# The quadratic strip estimate for the signed Wilson currents

Issue 149, B08.3.4. Li Botao, human operator. OpenAI Codex calculation on `59fe687ba2e730bd4742da2fcfe4ff9501881384`. At positive Wilson mass $m=1/2592$, write $M=\log(1+m)$ and use $g^2=4/\beta=K/\log N$ for fixed $K>0$. For each $0<\gamma<1/10$ the divided physical Gram entries $e^{Mu}G_\sigma(u)/g^2$ and their free massive Wilson–Maxwell values differ by at most $C_{m,\gamma}\beta^{-\gamma}$ at disjoint lags $3\le u\le c_m\beta^{1/20}$. Consequently both original signed Ward fitting products are positive for all $u\to\infty$, $u\le\beta^p$, $0<p<1/40$. At $t=N/3$ the full-plane spectral band calculation holds with half-width $48/\lfloor\beta^p\rfloor$ for $0<p<1/60$.

**A quadratic test in the physical entropy.** Use the [open-box link coordinates and product Gaussian reference](positive_mass_curl_entropy.md) at side $b=\lceil\beta^a\rceil$. Write $D(\nu\Vert\Gamma)$ for the relative entropy of the true massive Wilson law in these coordinates with respect to that reference and $V=N^4$. Start at $a=1/6$, where $D(\nu\Vert\Gamma)/V\le C_m\beta^{-a}(\log\beta)^C$. Suppose such a bound holds for one $a<1/5$. Let $j\le L=\lfloor\beta^h\rfloor$ with $0<h<a$. For the width-one, length-$j$ rectangle in one fixed coordinate plane retain all lattice translates fully inside an open box. At least $V/2$ translates are retained for large $N$, uniformly in $j$, since only a proportion $C(j+1)/b$ meets an interface.

At each retained translate sum the $j$ consecutive, consistently oriented additive face coordinates of $\sqrt\beta\,dA$, divided by $\sqrt j$. Under $\Gamma$ these outputs, in all three colors, form a centered real Gaussian vector with covariance trace at most $3V$ and largest eigenvalue at most $j$. Indeed its input curl covariance is a blockwise orthogonal projection. Each row of the summation map has squared Euclidean norm one. Its absolute row sum is $\sqrt j$ and its absolute column sum is at most $\sqrt j$ since each given oriented face is used by at most $j$ translates. Denote the output by $X$. With $s=1/(4j)$, the Gaussian determinant formula gives $\log\mathbb E_\Gamma e^{s\|X\|^2}\le2s\operatorname{Tr}\operatorname{Cov}_\Gamma(X)$. The entropy inequality yields
$$
 V^{-1}\mathbb E_\nu\|X\|^2\le 6+4j D(\nu\Vert\Gamma)/V\le C_m .
$$
This test uses an unbounded Gaussian quadratic with its exact integrability range.

For every retained translate expand the actual rectangle into transported elementary plaquettes along a long side, as in the [ordered strip calculation](positive_mass_ribbon_fourth_moment.md). The $L^2(\nu)$ error in $\sqrt\beta$ times the holonomy increment relative to its unnormalized additive face sum is at most
$$
 \frac{C_m}{\sqrt\beta}\bigl[j^2+j b^2+j^2 b\bigr]\le C_m\sqrt j .
$$
The product remainder, including the real part of each increment, costs $C_mj^2/\sqrt\beta$ by the actual fourth plaquette moments. Replacing each divided face by its untransported additive curl costs $C_mb^2/\sqrt\beta$ from the original sorted-link $L^4$ bound $C_m b/\sqrt\beta$. Dropping each connecting transport of length at most $j$ costs $C_m j b/\sqrt\beta$ by Hölder with the actual plaquette on that face. The last inequality uses $j\le b$ and $b^{5/2}\le C\sqrt\beta$. Apply the preceding Gaussian comparison to the sum of the squared additive terms over the retained translates. The physical holonomy chord is gauge invariant and has the same second moment on every translate by exact translation invariance. This gives for the actual rectangle $U_{\rm rect}$,
$$
 \|U_{\rm rect}-I\|_{L^2(\nu)}\le C_m\sqrt{j/\beta}.
$$
No estimate on the omitted boundary translates enters this upper bound.

**Larger physical boxes.** At any fixed $q>4$ the triangle inequality and the original physical one-face estimate give $\|U_{\rm rect}-I\|_{L^q(\nu)}\le C_{m,q}j/\sqrt\beta$. Interpolating with the second moment yields the $L^4$ bound $C_{m,q} j^{1-\theta/2}/\sqrt\beta$, where $\theta=(q-4)/[2(q-2)]$. In the next box of side $B=\lceil\beta^{a'}\rceil$ split each of its at most three straight edge ribbons into strips of length at most $L$. Take $a'=(1/2+h\theta)/3$ with $a'>a$. The exact decomposition into conjugated rectangles and subadditivity of the chord give $\|A_e\|_{L^4(\nu)}\le C_{m,q} B/(\sqrt\beta L^{\theta/2})$. Here the probability is the same physical field in the new tree gauge: each constituent rectangle chord is gauge invariant.

In the [physical entropy computation](positive_mass_ribbon_fourth_moment.md), the per-site costs of the internal scaled action and the Pfaffian now have respective upper bounds
$$
 C_{m,q}\left[\frac{B^2}{L^\theta\sqrt\beta}+\frac{B^4}{L^{2\theta}\beta}\right],
 \qquad
 C_{m,q}\left[\frac{B}{L^{\theta/2}\sqrt\beta}+\frac1B\right].
$$
The Gaussian lower partition clamp at side $B$ costs $C_m\beta^{-a'}(\log\beta)^2$, since $a'<1/4$. The identity $2a'-h\theta-1/2=-a'$ proves $D(\nu\Vert\Gamma_{B})/V\le C_{m,q}\beta^{-a'}(\log\beta)^C$ for the reference at the new side. At each step $h$ may approach $a$ from below and $\theta$ may approach $1/2$ from below. The upper endpoints of the resulting box exponents iterate $a\mapsto(1+a)/6$ from $1/6$ up to $1/5$. Every strict target below $1/5$ is exceeded after finitely many choices.

For any attained side exponent $a'$, transfer the two- and four-face translated clipped tests with entropy parameter $s=\pm\beta^{-a'/2}$. The physical input errors at path length $H\le C_m(\beta^{1/20}+\log\beta)$ are $C_{m,q}[B^2/(L^\theta\sqrt\beta)+HB/(L^{\theta/2}\sqrt\beta)]$. These bounds, the boundary proportion $C(H+1)/B$ and the open-Gaussian coupling $C/\sqrt B$ give the same $C_{m,q}\beta^{-a'/2}(\log\beta)^C$ comparison as in the four-face proof. Indeed $a'>1/6$ and $1/2+h\theta/2-a'-1/20>a'/2$. The guarded massive inverse at this $H$ costs $C_m H^6\sqrt{\log(H+2)/\beta}$. Taking $a'/2>\gamma$ proves the Gram assertion. The massive free weights and the full centered projections therefore give the signed limits for $4p<1/10$, the first correction to $P/\widehat\delta$ for $5p<1/10$, and the full physical spectral band for $6p<1/10$. The [full-current short moment reconstruction](physical_cut_short_moments_review.md) likewise applies with $p<1/40$. The sign within the band at $N/3$ requires its physical spin weights. [Exact strip and exponent checks](check_ribbon_fourth_moment.py)
