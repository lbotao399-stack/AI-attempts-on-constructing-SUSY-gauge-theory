# Absolute Ward moments after averaging source origins

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), cliff40-15, Wilson–Majorana B08.3. Human operator Li Botao. Calculation by OpenAI Codex on `c2f7e8fbb042fa86a9847c7ebb9c4adfdcbb6798`. The outstanding estimate is the ordering of the two unrestricted signed contributions on the prescribed mass family.

Use the two physical endpoints $m=\pm1/2592$, $V=N^4$, $3\mid N$, $N\ge36$, $t=N/3$ and $\beta=4\log N$. Let $K$ be the original real symmetrized two-history integrand for either $P$ or $\widehat\delta$, including both raw Majorana cofactors. Average over translations independently in each history with any two fixed probability distributions on fine sites. Each translate acts on the entire original row, including the temporal seam, shifted sinks and complete spatial sum. Write $\overline K$ for this average. Write $w$ for the product of the two unnormalized Wilson weights, $dH$ for product probability Haar, and $Z_N$ for the original one-history thermal partition function. Translation invariance gives $\int\overline K w\,dH=\int K w\,dH$.

### Absolute moment on the unrestricted ensemble

Uniformly over both origin distributions, including the full spacetime averages,
$$
\left|\log\int |\overline K|w\,dH+9V\log\beta\right|\le C V,
\qquad
 e^{-CV}\le Z_N^{-2}\int|\overline K|w\,dH\le e^{CV}.
$$

The two histories may both be set to the rotating-flux field. Each of its six reduced rows is constant at every translated origin. Its numerator is $L D_B$, with $L=((1+m)-(1+m)^{-1})/2$; its determinant is $D_B+D_E$, with $D_B,D_E$ both negative. In the notation of the flux calculation their absolute values are bounded below, for either choice of kernel, by
$$
\min(1,|L|)\,2^{-50}N^{-10}e^{-2t|\log(1+m)|}.
$$
The static magnetic field has minimum singular value at least $2/N$. Its temporal-mode product, with the exceptional odd-period mode treated separately, bounds its Pfaffian from below by $2^{-6V}$. The rotating perturbation costs at most $12N\varepsilon<1/(2N)$ in operator norm for $\varepsilon=2^{-24}N^{-3}$. Each singular value retains at least three quarters of its static value, so the Pfaffian is at least $(3/8)^{6V}$. The plaquette energy on either witness is at most $2\pi^2+3V\varepsilon^2$ because $1-\sqrt{1-u^2}\le u^2$ for $|u|\le1$. These estimates give $w|\overline K|\ge e^{-C V}$ at this pair. [Rotating field and row calculation](physical_period/rotating_flux.md) · [Static Pfaffian product](reviews/endpoint_parts.md)

On each fundamental link the translated raw kernel has degree at most six along every quaternion circle. Linearity gives the same bound for the entire average. Fix the two spanning trees to their witness values. On each of the remaining $6V+2$ links apply the weighted point-evaluation inequality to the absolute value of the complete average. Its one-link cost is at most $C(6+8\beta)^{3/2}$. Iterated evaluation costs at most this factor to the power $6V+2$. The lower logarithmic estimate follows. For the upper estimate apply convexity before integration, use the raw cofactor bound $|K|\le2^{27}N^6 13^{12V-2}$ (two source coordinates deleted per history), and integrate the $3(N-1)N^3$ open-chain plaquettes in each history. This bounds the integral by $2^{27}N^6 13^{12V-2}(C\beta^{-3/2})^{6(N-1)N^3}$. The thermal partition comparison $(1+m)^{6V}Z_{\rm g}\le Z_N\le13^{6V}Z_{\rm g}$ with the pure partition $Z_{\rm g}$ gives the normalized bounds using its open-chain upper bound and tree-ball lower bound. [Weighted evaluation and original partitions](absolute_weight.md)

### Positive and negative contributions after spatial averaging

Write $\overline K_\pm=\max(\pm\overline K,0)$. In either history choose a set of fine links so that, in each translated source–sink monomial of that history, at least one chosen link occurs an odd number of times in its two fundamental leaves. The raw adjoint Berezin coefficient is unchanged by all link center signs, including at singular matrices. Uniform independent center signs on the chosen links therefore integrate every monomial to zero for each fixed value of the other history. A sufficient choice consists of every link incident to the selected source sites in just one history. Within a given term the sink leaves are separated from its own source. Overlaps between terms of the average do not affect the calculation.

Let $F$ count the distinct elementary plaquettes incident to the chosen links. The log of the Wilson weight on this finite sign orbit has oscillation at most $2\beta F$. The two unweighted sign sums agree since the mean vanishes. Multiply their common value by the smallest or largest weight on the orbit and integrate over all exteriors. One obtains
$$
\int\overline K_\pm w\,dH\ \ge \frac{1}{1+e^{2\beta F}}\int|\overline K|w\,dH.
$$
For the complete spatial average on each of $q$ chosen time slices in one history it suffices to vary the spatial bonds on those slices. Every magnetic source leaf has four eligible edges and every electric source leaf has one. Distinct adjacent time slices can share affected plaquettes, so $F\le9qN^3$. The other history may use the complete spacetime average. In particular, for any fixed $C_0$ and $q\le C_0 N/\beta$,
$$
\left|\log\int\overline K_\pm w\,dH+9V\log\beta\right|\le C(C_0)V .
$$
The same limiting coefficient $-9$ holds whenever $\beta F/(V\log\beta)\to0$. For two complete spacetime averages the absolute-moment estimate above applies; this sparse-support sign bound does not give the coefficient of each sign separately.

### Conditioning the original source on October output

Prescribe a word of $K_i$ fixed edge-disjoint terminal plaquette class bits in each independently evolved history $i=1,2$. The bit is the sign test $\cos(2L\theta)\ge0$ on the terminal plaquette angle $\theta$. If $z$ is the last October noise stiffness, take
$$
L\ \ge\ \left\lceil 8+2z+40\log_2N\right\rceil+V\lceil\log_2\beta\rceil.
$$
The original positive final link kernels, conditional on their shared tag, have character multiplier $I_k(z)/I_1(z)$ in dimension $k$. The bit has no nonconstant character below $2L-1$. The fourth power of the multiplier enters for the four distinct links. The factorial tail, the product over the $K_i\le V$ plaquettes and the preceding normalized October kernels give the following inequality on **every** fine field $U$, for the actual word likelihood $p_i(U)$:
$$
 |2^{K_i}p_i(U)-1|\le\epsilon_N,
 \qquad \epsilon_N=2^{-53}N^{-316}2^{-8V\lceil\log_2\beta\rceil}.
$$
Here $\epsilon_N$ is the word likelihood error. [Character coefficients, factorial bound and word product](reviews/october_class_bits.md)

For the observed estimator, translate each fine field in its likelihood and its original Ward row **together** before averaging. Denote the resulting kernel, multiplied by $2^{K_1+K_2}$, by $\overline K_{\rm obs}$. Translation invariance of fine product Haar and the Wilson action preserves the exact marked signed integral. The same inequality holds for either sign part and the absolute value, since all three maps are 1-Lipschitz:
$$
\int|\overline K_{\rm obs}-\overline K|w\,dH
 \le (2\epsilon_N+\epsilon_N^2)\int |K|w\,dH .
$$
Indeed each translated product of relative likelihoods differs from one by at most $2\epsilon_N+\epsilon_N^2$. Apply the triangle inequality to the translation average and then change both integration variables. Relative to the averaged absolute moment, the right side is bounded by $(2\epsilon_N+\epsilon_N^2)e^{CV}$; the same holds relative to either sign part under the preceding sparse-support condition. Each such relative error tends to zero, uniformly in the word, number of preceding steps and origin probabilities in the given class.

For each one-history word, its physical vacuum mass divided by $2^{-K_i}Z_N$ differs from one by at most $\epsilon_N[13/(1+m)]^{6V}$. This uses the absolute vacuum upper bound and the thermal lower bound, both uniform over $|m|\le1/2592$. For $N\ge36$ we have $\lceil\log_2\beta\rceil\ge4$ and $13/(1+m)<16$, giving $\epsilon_N[13/(1+m)]^{6V}<2^{-53}N^{-316}2^{-8V}<1$. Every such word has positive signed vacuum mass throughout the cap at every admitted period. [Independent frequency and vacuum bounds](reviews/averaged_sign_parts.md) Normalization by the two observed vacuum masses consequently preserves the stated relative comparisons. The difference between the two unobserved sign parts remains the missing endpoint estimate.
