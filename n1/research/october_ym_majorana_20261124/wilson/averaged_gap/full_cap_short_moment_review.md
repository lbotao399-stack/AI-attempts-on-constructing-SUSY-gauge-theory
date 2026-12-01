# Full-cap short-moment recovery and mass derivatives

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, independent calculation on `59fe687ba2e730bd4742da2fcfe4ff9501881384`. I checked the [full-cap extension](physical_cut_short_moments.md), input blob `c3f971b3f437109da1146c0e5b5d52c991f34d3e`, using the [undamped current estimate][band] and the [physical mass comparison][vacuum]. Use $|m|\le1/2592$, $3\mid N$, $\beta=4\log N/K$ with fixed $K>0$, and the two original mass-independent bare clover rows at zero spatial momentum.

**Thermal normalization.** For a complex unit plane vector the directed spectral weight at lag $s$ is its two-order weight times $R^s/(1+R^N)$, where $R$ is the output/input transfer-eigenvalue ratio in that orientation. The two-order mass has already been divided by the spatial volume $N^3$ and uses the physical thermal probabilities $\lambda_i^N/Z_N$. It is at most $C g^2$, with $g^2=4/\beta$, uniformly in the cap. Projection onto either temporal spin selects nonnegative terms. Since $R^s\le1+R^N$ for $0\le s\le N$, this bounds $\|G_\sigma(s)\|\le Cg^2$ at every separated lag including $s=3,N-3$. The four-output reflection symmetry does not need to hold within a single spin. Testing all complex unit directions bounds the full Hermitian matrix difference in operator norm, including both orders of the electric–magnetic term.

Take $k=s-3$ at $s=N/3,N/3\pm1$, $b=N-6$, $d=\lceil N/\beta^{1/3}\rceil$, with the actual finite truncation used only when $d<k<b$. The lag-three measure is positive on $x\ge0$ and its degree-$b$ comparison moment is $G_\sigma(N-3)$. For the unscaled Chebyshev estimate (1) in the input, the binomial tail and tail-coefficient ratio have respective upper log rates $-3$ and $-2$ at speed $d^2/N$. The finite prefactors have logarithm $O(\log N)$. Telescoping each signed product of centered or undifferentiated matrix readouts gives the $-2$ upper rate for both fitting errors in $Z_N^2$ units. The original time differences and source directions are fixed linear maps of the three matrices at each spin. Products use independently integrated histories.

**A smaller truncation error from the same measurements.** In degrees $d<k<b$ choose the rational scale $a=1+d^2/b^2$ and truncate the expansion of
$$
 x^k=a^k\sum_{j=0}^k a_{k,j}T_j(2x/a-1),
 \qquad a_{k,j}=(2-\mathbf1_{j=0})4^{-k}\binom{2k}{k-j}.
$$
Let $A=\sum_{j>d}a_{k,j}$ and $B=a_{k,d+1}/a_{b,d+1}$. The domain $0\le x\le a$ costs $a^k A$ in absolute value. For $x\ge a$ all omitted terms are nonnegative, and the decreasing coefficient ratio bounds their sum by $a^{k-b}B x^b$. Integration gives the same matrix inequality with $A,B$ replaced by $a^k A,a^{k-b}B$. The monomial coefficient absolute sum is at most $a^k6^d$ since $a\ge1$. No additional physical measurement or mass-dependent coefficient enters.

Writing $S_N=N/\beta^{2/3}$, one has $d^2/N=S_N(1+o(1))$, $N/b\to1$, $k/N\to1/3$, and $b^2\log(a)/d^2\to1$. The two upper rates in units $S_N$ are respectively $-3+1/3$ and $-2-2/3$. Thus both signed normalized fitting errors have the stronger upper rate $-8/3$ for this choice of approximant. I checked the two scaled pointwise inequalities 4,864 times by exact fraction arithmetic on both sides of $a$. The original rational replay passed 3,230 polynomial tests and enclosed 40 two-history fits on its supplied transfer fixtures.

**Bare-mass derivatives.** Let $Q$ denote either raw fitting error. Each independent one-history row is the integral of an undivided two-gluino cofactor with bare clovers. All its lag combinations at zero tilt are mass-independent. Thus $Q$ is polynomial in $m$ of degree at most $D=12N^4$ even on fields where the Dirac matrix is singular. The source-free $Z_N$ has degree at most $6N^4$ and $0\le(1+m)\partial_m\log Z_N\le6N^4$ on the real cap. For any $m_0$ choose an interval $I$ of length $N^{-4}$ containing it and lying entirely in that cap, including one-sided intervals at both endpoints. Throughout $I$, $Z_N(m)/Z_N(m_0)\le\exp[6/(1-1/2592)]$. Hence the uniform real bound for $Q/Z_N^2$ controls $\sup_I|Q|/Z_N(m_0)^2$ with constant loss.

On this interval the real polynomial Markov inequality yields $\|\partial_m^j Q\|_I\le(2D^2N^4)^j\|Q\|_I$ by iteration. Taylor's finite polynomial on the disk of radius $c N^{-12}$ about $m_0$ therefore costs at most $e^{288c}$. For $Z_N$ use the same estimate with degree $6N^4$ and subtract its constant Taylor coefficient: $|Z_N(z)-Z_N(m_0)|/Z_N(m_0)\le e^{6/(1-1/2592)}(e^{72c}-1)$. A fixed sufficiently small $c$ makes this less than $1/2$. Cauchy's inequality for the normalized error costs $j!(N^{12}/c)^j$, of logarithm $o(S_N)$ whenever $j\log N=o(S_N)$. This proves the original derivative rate $-2$ and the rate $-8/3$ with the rescaled approximant, uniformly at the cap endpoints as well as its interior. The derivative fixes $\beta,N$ before the cutoff limit.

The vacuum by itself has a larger zero-free disk. Put $x=1+m$, and write the canonical physical transfer as $T(x)=\sum_{i=0}^{q}x^i T_i$, where $q=6N^3$ and the coefficients are positive operators on the physical space. For real $x>0$,
$$
 0\preceq T^{(j)}(x)/j!\preceq \binom{q}{j}x^{-j}T(x).
$$
Trace Hölder in the $N$ factors of $Z_N=\operatorname{Tr} T^N$ and monotonicity of the positive Schatten $N$-norm therefore give $|Z_N^{(j)}(x)|/j!\le \binom{qN}{j}x^{-j} Z_N(x)$. This allows noncommuting coefficients. Summing the nonconstant Taylor terms gives $|Z_N(x+z)/Z_N(x)-1|\le(1+|z|/x)^{6N^4}-1$, hence a zero-free disk $cN^{-4}$ on the whole cap. The smaller radius in the preceding paragraph controls the *fitting error* from its measured real-axis size.

If normalized reconstructed numerator and determinant values are $p_d,\delta_d$ with respective absolute errors at most $\epsilon_P,\epsilon_\delta$, then $|\delta_d|>\epsilon_\delta$ certifies regularity and
$$
 \left|\frac{P}{\widehat\delta}-\frac{p_d}{\delta_d}\right|
 \le\frac{\epsilon_P+|p_d/\delta_d|\epsilon_\delta}
           {|\delta_d|-\epsilon_\delta}.
$$
A physical sign requires short moments giving a margin larger than the corresponding error. The uniform estimates alone allow both signs and zero.

[band]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/full_current_fixed_band.md
[vacuum]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/inputs/physical_mass_convexity.md
