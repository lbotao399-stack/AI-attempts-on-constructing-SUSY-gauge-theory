# Uniform source bounds for the centered clovers at every October step

Issues 85 and 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex, input `d06905f5f587f6615a4b366ca3eb1309f41828cd`. Take any finite history of the original October kernel with outgoing sides at least three. At step $j$, $B_{j,x,c}$ is the original clover at site $x$ in plane $c$, and $\mathcal F_{j,-}$ contains the preceding fields and the current frame and prediction tags. Subtract its conditional mean before the outgoing bond noises are sampled. In the original source units $g^2=4/\beta$ the resulting exponential has exponent
$$
 \sum_{\substack{j,x,c\\\mathrm{steps,\ sites,\ planes}}}
 J_{j,x,c}\cdot
 \frac{B_{j,x,c}-\mathbb E(B_{j,x,c}\mid\mathcal F_{j,-})}{g}.
$$
The mean is the clover of the predicted plaquette products multiplied by $(I_2(z_j)/I_1(z_j))^4$ at noise stiffness $z_j>0$, with zero multiplier at $z_j=0$. Here $I_\nu$ is the modified Bessel function. Write $v_j=\max(1,z_j)$, and measure the existing complex sources in the norm
$$
 \|J\|^2=\sum_{\substack{j,x,c\\\mathrm{steps,\ sites,\ planes}}}
              \frac{\beta}{v_j}|J_{j,x,c}|^2 .
$$
Conditionally on **any** initial fine field, the absolute expectation of the exponential (the expectation of its modulus) is at most $\exp(768\|\operatorname{Re}J\|^2)$. This constant is independent of the number of steps, the ratios and the prediction law. For a finite signed or complex incoming insertion, integrating its total variation against this conditional bound costs its original total variation times the same exponential. Every first derivative at zero vanishes for these incoming insertions. [October conditional mean](outgoing_clover_susceptibility.md) · [Lean centering identity](OctoberConditionalNoise.lean)

**One bond.** For a fundamental noise quaternion $h$, its chord from identity satisfies $|h-1|^2=2(1-\operatorname{Re}h)$. At any $z\ge0$ put $v=\max(1,z)$. The [noise price moment](joint_depth_clover_budgets.md) at tilt $v/2$ gives $\mathbb E\exp(v|h-1|^2/4)\le 2^{3/2}$. For an independent copy $h'$ the triangle inequality and independence give
$$
 \mathbb E e^{v|h-h'|^2/8}\le8,\qquad
 \mathbb E|h-h'|^{2k}\le8 k!(8/v)^k\quad(k\ge1).
$$
If a real function $f$ has chord Lipschitz constant $L$, Jensen's inequality and exchange of the two copies bound $\mathbb E e^{s(f-\mathbb Ef)}$ by $\mathbb E\cosh(s(f(h)-f(h')))$. Since $(2k)!\ge2^k(k!)^2$, summing the last moment bound gives $1+8(e^{4s^2L^2/v}-1)\le e^{32s^2L^2/v}$ for all real $s$.

**One step.** With the tags held fixed, expose the independent outgoing links one at a time in the real source exponent. The conditional expectation over the unexposed links has the same separate Lipschitz bound as the original exponent. Each new martingale difference is the corresponding one-link function minus its conditional mean. Translations, conjugation, inversion, and multiplication by fixed unit quaternions preserve chord distances. Projection onto the imaginary part is a contraction. Thus the Lipschitz constant for one outgoing link is bounded by the sum of $|J_{j,x,c}|/(2g)$ over its occurrences in the four clover leaves. An oriented positive bond belongs to six elementary plaquettes, each contributing to four based clovers. A single clover contains sixteen bond occurrences. Cauchy–Schwarz at each bond therefore gives
$$
 \sum_{\substack{e\\\mathrm{outgoing\ bonds}}}L_e^2
 \le \frac{24\cdot16}{4g^2}
       \sum_{\substack{x,c\\\mathrm{sites,\ planes}}}|J_{j,x,c}|^2 .
$$
Iterating the one-bond bound gives $\exp(768s^2\beta\sum_{x,c\;\mathrm{sites,planes}}|J_{j,x,c}|^2/v_j)$ for the centered real source on this step. Conditional iteration backwards over the steps proves the claim. For complex sources their real parts give the modulus. The argument integrates the observed link noises in the genuine kernel throughout.

**Signed susceptibility.** At the fine running mass $m=-12/(25\beta)$ and the admissible periods of the [signed comparison](inhomogeneous_angular_frame_tails.md), let $Z(J)$ be this exponential integrated in original signed-vacuum units. Its positive and negative incoming masses are $1+\varepsilon$ and $\varepsilon$. For every real source on all steps, for $\varepsilon\le1/92160$,
$$
 \frac1{60}\|J\|^2\le D^2\log Z(0)[J,J]
             \le1536(1+\varepsilon)\|J\|^2 .
$$
Indeed the centered increment at each step is orthogonal to all earlier increments under either normalized sign part. The upper variance bound under each part follows by taking the second derivative at zero of the proved real moment bound, using equality of values and first derivatives there. In the positive part the common site-color rotation and the two independent outer noises per leaf give conditional variance averaged over histories at least $(1-q^2)/(6g^2)$ times the unweighted squared source norm at that step, where $q=I_3(z_j)/I_1(z_j)$ with $q=0$ at zero. The [single-site proof](outgoing_clover_susceptibility.md) applies to the centered residual. Since $1-q^2\ge4/(4+z_j)$ and $4+z_j\le5v_j$, this is at least $1/30$ of its squared weighted norm. Subtracting the negative part costs at most $1536\varepsilon\|J\|^2$. The fine signed comparison gives the required bound on $\varepsilon$ for all sufficiently large admissible periods, simultaneously for every sequence of outgoing stiffnesses.

**Inverting the measured means.** In the complex source norm above set $R=1/(5\sqrt{768})$. Along a complex unit direction, $|Z|\le2e$ on the circle of radius $5R$. The constant coefficient is one and the linear coefficient vanishes. Cauchy's formula gives $|Z-1|\le 2e\sum_{k\ge2\;\mathrm{Taylor\ orders}}5^{-k}=e/10$ on the ball of radius $R$. For the logarithm equal to zero at the origin put $M=-\log(1-e/10)$. Three one-variable Cauchy estimates on disks of radii $R/4$ give $\|D^3\log Z\|\le64M/R^3$ on the real ball of radius $R/4$. If
$$
 s=\min\{R/4,\ R^3/(7680M)\},
$$
then on the real radius-$s$ ball the Hessian differs from $D^2\log Z(0)$ by at most $1/120$ in the weighted norm. Each real prescribed mean of dual norm at most $s/120$ has a unique source in this ball. To check this, subtract the desired mean from $D\log Z(J)$, apply the inverse Hessian at zero, and subtract the result from $J$. This map has Lipschitz constant at most $1/2$ and moves the origin by at most $s/2$. The inverse mean map is $120$-Lipschitz from the dual norm to the source norm. The means are those of the centered outgoing clovers. The critical mass uses a separated fine fermionic current.
