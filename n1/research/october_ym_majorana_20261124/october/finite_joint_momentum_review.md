# Independent review of the finite joint heat and spatial-momentum histogram

Independent mathematical review by OpenAI Codex, November 26, 2026.

**One chamber and one joint measure.** Fix $s>0$ and a nonzero finite combination of future word vectors in the specified October chamber. Normalize its spectral measure by its squared norm. The source implements positive time displacement by $E$ and spatial displacement by $U$ in this same chamber. Its $\mathrm{independent}$ identity states that these representations commute. The source's joint spectral kernel uses the positive Fourier sign $\exp(i\langle p,x\rangle)$. Accordingly the spectral multiplier of $U(sh e_d)$ is $\exp(ihq_d)$ with $q_d=sP_d$, where $P_d$ is the generator of spatial translations in direction $d$. The heat variable is $X=\exp(-sH)$. [Continuous commuting actions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Flow.lean#L94-L106) · [Whole-word implementations](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L57-L62) · [Source joint spectral law](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Heat/Lift.lean#L93-L114) · [Source Fourier sign](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Distribution/Tests.lean#L55-L60)

**Frequency bins.** Put $\theta_k=2\pi k/M$ for $k=0,\ldots,M-1$ and let $F_k(z)=M^{-1}\sum_{j=0}^{M-1}z^j e^{-ij\theta_k}$ on the unit circle. Orthogonality of the $M$ finite Fourier characters leaves only terms $j=l$ in the sum of squared moduli, so $\sum_{k=0}^{M-1}|F_k(e^{i\theta})|^2=1$ for every $\theta$. At grid points these conditional probabilities are the corresponding exact point masses. At circular distance $d_k\in(0,\pi]$ the geometric sum gives
$$
 |F_k(e^{i\theta})|^2
 =\frac{\sin^2(M(\theta-\theta_k)/2)}{M^2\sin^2(d_k/2)}
 \le\frac{\pi^2}{M^2d_k^2}.
$$
For $0<\delta<\pi$ the bins beyond $\delta$ on either semicircle have distances at least $\delta+j\,2\pi/M$ in increasing order starting with $j=0$. Bounding the first term and integrating the decreasing inverse square tail proves
$$
 \Pr_\theta\{d_k>\delta\}
 \le B(M,\delta):=\min\left(1,
     \frac{\pi}{M\delta}+\frac{2\pi^2}{M^2\delta^2}\right).
$$
Integrating this bound above $\delta=\pi/M$ yields $\mathbb E_\theta d_k\le \pi(3+\log M)/M$. For weak convergence the probability bound only requires $Mh\to\infty$ and $h\to0$.

**Finite Wilson probabilities.** Multiply each heat Gram vector by the commuting product $\prod_{d\;\mathrm{spatial\ axes}}F_{k_d}(U(sh e_d))$. At each point of the joint spectrum its squared multiplier is the product of the three angular bin probabilities and the corresponding heat weight. Each finite vector is a linear combination of spatially translated whole future words with positive or zero time shifts. Taking its finite Wilson Gram form at the actual seam gives a nonnegative bin component. All components, including all terms in an odd heat bin, can use the same cutoff and same finite preparatory law for the intended chamber. The greatest required translation in each spatial direction is $(M-1)sh$ in physical units. The period is chosen after $M,h$, so these displacements and the complete word supports can fit in that torus. The true finite reflection acts on the rounded positive words and their coefficients; the separated continuum entries follow from the compact preparation. This uses only positivity of an exact finite Gram form. There is no assumption of spectral or translation invariance for the finite prepared probabilities.

**Joint tail bound.** Couple the underlying spectral $(X,q)$ to a heat bin conditionally binomial with parameters $m,X$, and independently to three frequency bins with the angular probabilities just computed given $q$. Decode frequencies as the principal points of $[-\pi/h,\pi/h)$ in each coordinate. If $\|q\|_\infty\le R$ and $R+\epsilon<\pi/h$, a decoded error greater than $\epsilon$ in maximum norm requires some circular error greater than $h\epsilon$. Its probability is at most $3B(M,h\epsilon)$. Discarding odd heat bins with probability $X^L$ removes overall mass
$$
 D=\int \tfrac12 X^L(1-(2X-1)^m)\,d\sigma.
$$
The sum over all frequency bins leaves this exact heat deficit unchanged. If the absolute error in each finite combined bin before normalization is $\eta$ (including its entire odd-bin sum), the total variation from the full ideal binomial–Fourier law after normalizing the measured nonnegative bins is at most $D+(m+1)M^3\eta$. This requires a positive denominator; the ideal retained mass is at least $1/2$ and $(m+1)M^3\eta<1/2$ guarantees it. If $\widehat\sigma$ is the normalized finite histogram, the direct finite bound is
$$
 \widehat\sigma\{\|\widehat q\|_\infty>R+\epsilon\}
 \le\sigma\{\|q\|_\infty>R\}
     +3B(M,h\epsilon)+D+(m+1)M^3\eta .
$$
For a two-sided comparison on the entire decoded space, the coupling's probability of heat error or frequency error greater than $\epsilon$ is at most
$$
 \frac{1}{4m\epsilon^2}
 +3B(M,h\epsilon)+\sigma\{\|q\|_\infty\ge\pi/h-\epsilon\}
 +D+(m+1)M^3\eta .
$$
The first term follows from the conditional binomial variance. The penultimate term is loss from the heat truncation, and the probability involving $\pi/h$ covers the branch cut and all aliasing. For the fixed spectral law the latter probability vanishes as $h\downarrow0$. Taking $M h\to\infty$, $m,L\to\infty$, and $(m+1)M^3\eta\to0$ proves joint weak convergence for this chamber. Convergence in Wasserstein distance with the unbounded Euclidean momentum metric would require additional tail control. The angular mean bound alone is a statement on the circle.

## One finite sequence for the unnormalized Schwartz law

Fix a sequence $s_j\downarrow0$ with the positive-time trace vector of the specified chamber. Let $w(s)=s^8\log^2(1/s)$ and let $\mu_j$ be $w(s_j)$ times the pushforward of the unnormalized cone measure under multiplication by $s_j$. For the normalized joint spectral law $\nu_{s_j}$ of $(X,q)$ in that vector, the energy variable $E=-\log X$ gives the positive tilt $d\mu_j=w(s_j)C(s_j)e^E\,d\nu_{s_j}$ after passing to these four-momentum coordinates. For the max-norm closed box $B_j$ choose continuous $0\le\chi_j\le1$ equal to one on $B_j$ and zero outside $B_{j+1}$. For each continuous compactly supported test $f$, the fixed-stage multiplier
$$
 (x,q)\longmapsto e^{-\log x}\chi_j(-\log x,q)f(-\log x,q)\qquad(x>0)
$$
extends continuously by zero at $x=0$. Indeed it vanishes identically for $x<e^{-(j+1)}$. Thus the cutoff controls the exceptional heat bin and the possibly large untilting factor. The full four-dimensional box is used because finite angular bins need not obey the exact cone constraint.

Take a countable family of compact tests with a sup-norm dense subfamily on each fixed compact support, allowing approximants supported inside a common larger box. For each integer $R\ge1$, fix a continuous $g_R$ with $\mathbf1_{B_R}\le g_R\le\mathbf1_{B_{R+1}}$. At stage $j$ impose accuracy $1/j$ on the first $j$ countable tests and on $g_1,\ldots,g_{j+1}$ for the finite measure relative to $\chi_j\mu_j$. These are finitely many bounded continuous tilted tests at this particular $s_j$. The histograms and the trace normalizer $\widehat C_j$ are obtained on the same Wilson law by including its unshifted Gram entry. Make the error in $w(s_j)\widehat C_j$ small relative to the largest absolute tilted test at that stage, which is allowed to grow with $j$. Then the measure $\widehat\mu_j$ whose normalized finite bin masses are multiplied by $w(s_j)\widehat C_j e^E\chi_j(E,q)$ is nonnegative, is supported in $B_{j+1}$, and meets all these tolerances. All coefficients in this step are finite positive scalar weights, or zero in discarded bins.

For $R\ge1$, sufficiently small $s_j$, and the same constant $K$ for all $j,R$, positivity gives
$$
 \mu_j(B_R)\le e\,w(s_j)C(s_j/R)\le K R^8 .
$$
The first inequality uses $E\le R$ in that box. The second follows from the finite small-distance bound for $C(t)t^8\log^2(1/t)$ and $\log(R/s_j)\ge\log(1/s_j)>0$. A finite initial part of the sequence can be dropped. For $1\le R\le j+1$, the finite majorant comparison gives $\widehat\mu_j(B_R)\le K(R+1)^8+1/j$. For $R>j+1$, its total mass is already bounded by the majorant at $j+1$. These estimates give one polynomial mass bound for all radii and stages. For any fixed countable test, $\chi_j=1$ on its support for all large $j$, so its finite readings tend to the continuum scaling limit. Uniform approximation with common compact supports extends convergence to all compact continuous tests.

For a Schwartz function with $|f(y)|\le A(1+\|y\|_\infty)^{-N}$, $N>8$, and $R\ge1$, the absolute tail outside $B_R$ against any of these finite measures is bounded by a constant independent of $j$ times
$$
 A R^{8-N}\sum_{b=0}^\infty 2^{(8-N)b}.
$$
The same bound holds for the continuum scaling limit by its degree-eight mass growth. Approximation by continuous compact cutoffs and then $R\to\infty$ proves convergence for every Schwartz test along the single sequence. Only the cutoff, positive, untilted finite measures occur in this assertion. [Trace normalization, finite cone bound and continuum scaling](trace_cone_from_wilson_grams.md)
