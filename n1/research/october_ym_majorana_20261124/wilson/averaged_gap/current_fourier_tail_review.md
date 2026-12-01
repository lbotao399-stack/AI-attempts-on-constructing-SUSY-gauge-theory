# The electric Fourier cutoff at the integer reflection time

Issue 149, B08.3. For either original Wilson temporal spin and every plane direction, the [single-slab electric estimate](current_electric_dimensions.md) also gives the following **positive probability** at the integer cut $t=N/3$. On the positive endpoint $m=1/2592$ and the same negative subpole refinements, use the kinetic polar isometry defined below. For fixed $a>0$, the probability that some spatial link in its midpoint column has Peter–Weyl dimension $d\ge a\beta$ satisfies
$$
 \limsup_{N\to\infty}\frac1\beta\log\Pr_t(\max d\ge a\beta)
 \le \min\{0,3K/4-a\operatorname{arsinh}a-1+\sqrt{1+a^2}\},
 \qquad \beta=4\log N/K .                                               \tag{1}
$$
The maximum is over the $3N^3$ spatial links. The bound is uniform in the current direction and spin. On the original two adjacent spacetime slabs the same rate for a discarded mixed matrix element follows directly by Cauchy–Schwarz in the two neighboring columns.

**Where the Fourier projector acts.** Write the original physical transfer as $T=A K_\beta A$, where $A$ is the square root of the original spatial Wilson and Fock multiplication weight and $K_\beta$ is the electric product convolution. Its polar factorization $K_\beta^{1/2}A=U T^{1/2}$ fixes the isometry $U$ on the support of $T$. For a plane source $v$ with two-slab insertion $T_v$ define the kinetic column
$$
 \Xi_s=U T^{(N-s-2)/2}T_v^*T^{(s-2)/2},\qquad
 \|\Xi_s\|^2=p(s)=v^*G_\sigma(s)v .
$$
The norm and pairings use the Hilbert–Schmidt sum over the original projected spin outputs divided by $N^3 Z_N$. When $N-s-2$ is odd, the first two factors equal $K_\beta^{1/2}A T^{(N-s-3)/2}$. This is the square root of the actual centered kinetic slab. At $t$, $N-t-2=2(t-1)$ is even. The probability in (1) is $\|P\Xi_t\|^2/p(t)$, where $P$ projects on the stated electric event on the output side. Spatial momentum zero is retained at both current ends. [Original strip placement](current_static_strip.md)

**Distinct bonds.** Increasing the stiffness on each bond $e$ of a prescribed set $S$ by $s_e>0$ multiplies the centered kinetic expectation by the joint Fourier weight
$$
 \prod_{e\in S}\left[e^{-s_e}\frac{\beta}{\beta+s_e}
                         \frac{I_{d_e}(\beta+s_e)}{I_{d_e}(\beta)}\right].
$$
Its mean is at most $1+o(1)$, since each local spacetime mark has a positive expansion in normalized characters of total weight one and the strip upper estimate is uniform over products. Repeated stiffness increments on the same bond are added inside one Bessel ratio. For prescribed thresholds $P_e\ge1$, choose $s_e=P_e^2$. Integration of the Bessel ratio derivative as in the [one-link proof](current_electric_dimensions.md) bounds the probability of **every** $d_e\ge P_e$ by $1+o(1)$ times the product over $e$ of the single-link right sides there, omitting their $1+o(1)$ factors. This joint bound assumes no independence. The probability of **any** such event is bounded by the sum of the single-link estimates. At uniform $P_e=a\beta$ the latter gives (1) at each centered odd displacement. Doubling just one stiffness gives the exact multiplier $e^{-\beta}I_d(2\beta)/(2I_d(\beta))$.

**Odd displacements of order $\beta$.** Take $M=\log(2593/2592)$ at positive mass and $M=0$ on the subpole. In a transfer eigenbasis, before the common isometry $U$, each entry of $\Xi_{t+k}$ is the corresponding entry of $\Xi_t$ multiplied by $e^{-kE/2}$, where $E$ is the logarithm of the ratio of the output and input transfer eigenvalues. The normalized squared entries at $t$ define the positive probability $\mu_t$. For $D=\lfloor N/7\rfloor$ the physical floors and sheet upper bounds give
$$
 e^{\pm MD}p(t\pm D)/p(t)\le e^{o(N)}.
$$
Indeed the massive floor is $c_mg^2\ell^{-6}e^{-Mt}160^{-(t-\ell)/\ell}$, with $\ell=\lfloor\beta^p\rfloor$, $0<p<1/60$, and $p(t\pm D)\le C_mg^2e^{-M(t\pm D)}$. The subpole floor is $e^{-o(N)}$ and both upper bounds are $C\beta$. For fixed $B,\delta>0$ and $|k|\le B\beta$ the two exponential moments therefore give
$$
 \int_{|E-M|>\delta}e^{-k(E-M)}\,d\mu_t
 \le 2 e^{-(D-B\beta)\delta+o(N)} .                                     \tag{2}
$$
On the complementary band the weight is between $e^{\pm B\beta\delta}$. Sending $\delta$ to zero after $N\to\infty$ gives
$$
 \sup_{|k|\le B\beta}|\log(e^{Mk}p(t+k)/p(t))|=o(\beta).
$$
The same two-band comparison at successive offsets gives $p(t+k+1)/p(t+k)=e^{-M+o(1)}$ uniformly. Indeed after normalization at $t+k$, the mass at either unit neighbor outside the band is still exponentially small by (2). In the static-strip interpolation with $u=t+k$ and $j=1$, the endpoint $u+1-D$ stays inside the sheet bound. Thus $D^{-1}\log[F(D)/p(u+1)]\le M+o(1)$, uniformly over all the marks and bounded $|k|/\beta$. Multiplication by the unit-lag ratio proves the same $1+o(1)$ centered multiplier bound at all odd offsets in this range. This proves the required uniformity in the number of offsets.

**Interpolating the integer cut.** Write $z=(E-M)/2$, and for each positive integer $L$ put
$$
 Q_L(z)=\cosh z\sum_{\substack{0\le n\le L\\\rm binomial\ series}}
                 4^{-n}\binom{2n}{n}(-\sinh^2 z)^n .
$$
The Laurent expansion in $e^z$ contains only odd powers $e^{-kz}$ with $|k|\le2L+1$. The sum of the absolute coefficients is at most $L+1$, because both $\cosh z$ and $\sinh z$ have absolute coefficient sum one. Fix $\delta>0$ so that $\rho=\sinh^2(\delta/2)<1$. On $|E-M|\le\delta$, the full binomial series gives $\cosh z/\sqrt{1+\sinh^2 z}=1$, with error $|1-Q_L(z)|\le \cosh(\delta/2)\rho^{L+1}/(1-\rho)$.

Form the linear combination of $e^{Mk/2}\Xi_{t+k}$ with those Laurent coefficients. Its squared distance from $\Xi_t$, divided by $p(t)$, is exactly $\int|1-Q_L|^2d\mu_t$. For $L=\lceil C\beta\rceil$ the error in norm on the complement of the band is $e^{-c_\delta N+o(N)}$ by (2) and the absolute coefficient sum bound. For any fixed $h>0$, choosing $C>h/|\log\rho|$ therefore leaves total relative norm error $O(e^{-h\beta})$.

The projector $P$ is a contraction on these columns. If their centered odd-offset probabilities are uniformly at most $\exp[-r\beta+o(\beta)]$ for a fixed $r>0$, then the triangle inequality gives
$$
 \frac{\|P\Xi_t\|}{\sqrt{p(t)}}
 \le (L+1)e^{-r\beta/2+o(\beta)}+O(e^{-h\beta}).
$$
Choose $h>r/2$ and square. This transfers every fixed positive exponential rate of a joint electric projection to $t$, including (1). The proof uses bounded projectors. The integer-cut mixed insertion, formed with $\Xi_{t+1}$ and $\Xi_{t-1}$, uses its own exact Cauchy–Schwarz estimate and physical time placement. [Exact interpolation checks](check_current_cut_interpolation.py)

**Input exponents.** The [static rectangle estimate](positive_mass_static_ribbon.md) at $b=\lceil\beta^{1/5}\rceil$ gives entropy per site $C_m\beta^{-1/5}\log\beta$. Dividing by $|s|=\beta^{-1/10}$ gives $C_m\beta^{-1/10}\log\beta$, as does the Gaussian term $C|s|T^2$ with $T=\sqrt{C_m\log\beta}$. The boundary term $T^2(H+1)/b$ is $O_m(\beta^{-3/20}\log\beta)$ and the guarded inverse term $H^6\sqrt{\log(H+2)/\beta}$ is $O_m(\beta^{-1/5}\sqrt{\log\beta})$ at $H\le C_m(\beta^{1/20}+\log\beta)$. The open Gaussian term $T/\sqrt b$ has order $\beta^{-1/10}\sqrt{\log\beta}$. Multiplication by $u^4$ permits the fixed-small-constant window $u\le c_m\beta^{1/40}(\log\beta)^{-1/4}$ for signs. Multiplication by $\ell^6$ tends to zero for $p<1/60$, as used in the physical floor. The retained electric and magnetic sectors at $t$ still enter the signed Ward products.
