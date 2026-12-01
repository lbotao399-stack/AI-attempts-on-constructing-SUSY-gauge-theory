# Shorter time separations for the signed physical Ward numerator

Issue [107][issue], Wilson–Majorana B08, input [aa2ed447][input]. Li Botao, human operator. OpenAI Codex, calculation. Fix $3\mid N$, $N\ge36$, $t=N/3$, $\beta=4\log N$ and the same bare mass throughout, including $m=-1/2592$. The following bounds use the integrated physical columns with both thermal images.

The November massive-QCD lemma [`sheer`][qcd] bounds the error of testing a continuous density by its integrated norm times the test budget. The November chiral proof [`twiceX`][chiral] controls a mixed reading by testing positivity of the quadratic form for every complex scalar. Its hypotheses include normalized linear evaluation and even support in the stated band. Its [odd reflection phase][phase] is $i$, with the crossing of two odd factors included. Here the **native** reflected form for the complete odd clover marks is supplied by the [two-step Majorana transfer][gram]. The physical signed partition $Z_N=\operatorname{Tr}T^N$ and the physical Hilbert adjoint implement the temporal antiperiodic seam. These facts permit a corresponding error estimate directly on that form.

## Two-sided polynomial estimate

Write $G(v)$ for the matrix of the native ordinary thermal forms at separation $v$ on any finite list of the original marked columns. In a transfer eigenbasis each term is a positive matrix of matrix-element products times
$$
 \frac{\lambda_r^{N-v-2}\lambda_s^{v-2}}{N^3 Z_N}.
$$
Both ordered transfer states are summed, including equal energies and all original spin components. The powers are positive at the lags used here, so zero transfer eigenvalues contribute zero. Set $q=4$, $n=N-2q$, and $k=v-q$ with $v=t,t-1,t+1$. Relative to the weight at $q$, the weight at $v$ is $z^k$, where $z=\lambda_s/\lambda_r$. The weight at $N-q$ is $z^n$ times the same weight.

For $0\le d\le k$, expand $z^k$ in the shifted Chebyshev polynomials $T_j(2z-1)$, where $T_j(\cos u)=\cos(ju)$, and retain terms through $d$. Write the resulting polynomial as $p_d(z)=\sum_{j=0}^{d}a_j z^j$ (monomial coefficients). If $J$ is a binomial variable with $2k$ trials of probability $1/2$, minus $k$, then the Chebyshev coefficient of order $j$ is $\Pr(|J|=j)$. This follows by expanding $\cos^{2k}(u/2)$. Put
$$
 B=2\,4^{-k}\sum_{\substack{d<j\le k\\\text{binomial tail}}}\binom{2k}{k+j},
 \qquad \epsilon=B^{1-k/n},\qquad H=G(q)+G(N-q).
$$
The following inequalities are in the order of Hermitian quadratic forms:
$$
 -\epsilon H\ \preceq\ G(v)-\sum_{\substack{0\le j\le d\\\text{time shifts}}}a_j G(q+j)\ \preceq\ \epsilon H. \tag{1}
$$
On $0\le z\le1$ the scalar residual has absolute value at most $B$. For $z\ge1$ write $z=\cosh^2 b$ with $b\ge0$. The residual is $\mathbb E[e^{2bJ}{\bf1}_{|J|>d}]$ by binomial symmetry. With $p=n/k>1$, Hölder bounds this by
$$
 B^{1-1/p}\cosh(pb)^{2k/p}\le B^{1-1/p}\cosh(b)^{2n}.
$$
Indeed $2\log\cosh b-b\tanh b\ge0$ because its derivative has sign equal to that of $\sinh b\cosh b-b\ge0$. Thus $\log\cosh(pb)\le p^2\log\cosh b$. Summing the scalar error against the positive matrix weights gives (1). No source is conditioned on the sign of a gauge Pfaffian.

The same argument works on an integer stride $s\ge1$. Take $q'=4+((v-4)\bmod s)$, $k'=(v-q')/s$ and $n'=(N-2q')/s$. Use $z^s$ and the lags $q'+sj$; the exponent $n'$ in Hölder may be real. When $k'=0$ the target is already $G(q')$. The endpoint matrix becomes $G(q')+G(N-q')$. Suppose an inverse-power tolerance $N^{-A}$ and a fraction $0<\eta<1$ of the target lag are fixed. Take $s=\lfloor(v-4)/(K\log N)\rfloor$ for sufficiently large $N$, with fixed $K$, and $d=\lfloor\eta k'/2\rfloor$. Then $k'/\log N\to K$, $k'/n'\to1/3$ and the largest sampled lag divided by $v$ tends to $\eta/2$. The binomial exponential bound $B\le2e^{-(d+1)^2/k'}$ follows from $\cosh u\le e^{u^2/2}$ and exponential Markov. In particular any $K>6A/\eta^2$ yields $\epsilon\le N^{-A}$ eventually. The coefficient sum is at most $(3+2\sqrt2)^d$, since the alternating monomial coefficients of $T_j(2z-1)$ have absolute sum $T_j(3)$ (its roots are all in $(0,1)$). By cyclicity and adjunction $G(N-q')$ at the reflected lag uses the same short separation $q'$ on the adjoint marks. Consequently the input accuracy cost is at most a fixed power of $N$ at any fixed fractional horizon. At unit stride, $d=\lceil\sqrt{2(A+1)k\log N}\rceil$ already gives $\epsilon\le N^{-A}$ for all sufficiently large $N$, with a different coefficient cost. Both errors are relative to $H$. The [three-lag transfer bound][three] instead removes large transfer gaps from the target reading.

## The original centered rows and a determinant interval

For a single polynomial with coefficients $a_j$ approximating the centered reading, the target scalar is $(z^{k+1}-z^{k-1})/2$ with $k=t-q$. Half the difference of the two approximants above is admissible, with half the sum of their errors. For different stride residues the error matrix is half the sum of the two respective $\epsilon H$ matrices. The formulas below use the common unit-stride $H$. One can also certify the smaller error of the joint polynomial directly. For either the centered or ordinary target, call it $f(z)$. It suffices to prove on $0\le z\le1$, including the polynomial continuation at zero,
$$
 |f(z)-p_d(z)|\le\epsilon(1+z^n),\qquad
 |z^n(f(1/z)-p_d(1/z))|\le\epsilon(1+z^n). \tag{2}
$$
Then (1) holds for that target. A gamma-zero insertion is realized by a spin projection or by putting $\gamma_0$ on one endpoint row. Its cross error is bounded by $\epsilon\sqrt{H(X,X)H(Y,Y)}$ for source rows $X,Y$, since $\gamma_0$ is unitary on the output spin. This follows directly by Cauchy–Schwarz against the positive endpoint weights; only ordinary positive diagonal readings enter the bound.

Use $X=T_\chi$ and $E=T_{\chi^E}$, the original total and electric marks. Their ordinary and gamma-zero readings with common probe $X$ give the centered columns $d=(\partial_0^c c_2,\partial_0^c c_1)$ and $\tau$ respectively for source $X$ and source $E$, in the [pinned projection order][longitudinal]. Here $d$ denotes the physical column when inside a determinant. Write a tilde on a column evaluated using the approximant. Let $\alpha=\operatorname{Re}H(X,E)/H(X,X)$ and $Y=E-\alpha X$. The positive denominator follows from the nonzero full current. Then
$$
 b=\epsilon H(X,X),\qquad
 e=\epsilon\sqrt{H(X,X)H(E,E)-(\operatorname{Re}H(X,E))^2}
$$
bound the Euclidean errors in $d$ and $\tau-\alpha d$, respectively. Indeed $X$ and $\gamma_0X$ are orthogonal in the real endpoint scalar product: their two readings are $c_1(q)$ and $c_1(N-q)=-c_1(q)$ by the original coherent reflection. Their norms agree. Applying Bessel to the residual multiplier on $X$ or $Y$ gives the joint two-component estimates shown here. This subtracts the identical longitudinal component in both histories, including the gamma reading. The original undivided numerator $P_N=Z_N^2\det(\tau,d)$ satisfies
$$
 \left|P_N/Z_N^2-\det(\widetilde\tau,\widetilde d)\right|
 \le b\|\widetilde\tau-\alpha\widetilde d\|_2
       +e\|\widetilde d\|_2+be. \tag{3}
$$
Expand the determinant of the two perturbed columns and use the area bound on each term. The two columns are independently integrated. A negative upper endpoint in (3) certifies the required sign at that cutoff. Data enclosures must also propagate through the linear sums, with at most $\sum |a_j|$ times a common entrywise input error. The same ordinary and centered enclosures apply to the factors of $\det(c,\tau)$ at a candidate mass.

### Centered difference at the physical derivative scale

At unit stride the derivative itself admits a sharper estimate. Put $s=k+1$, so $n\ge2s$, and let $w_s(j)=\Pr(|J|=j)$ for the centered $2s$-trial binomial above. The Chebyshev coefficient of $f$ is $(w_s(j)-w_{s-2}(j))/2$, extending the weights by zero beyond their support. Its absolute value is bounded by
$$
 \frac{10}{s}(1+j^2/s)w_s(j).
$$
Indeed $w_{s-1}(j)/w_s(j)=2(s^2-j^2)/(s(2s-1))$. For $j\le s-1$ apply this ratio twice, using $w_{s-1}\le2w_s$ and $|1-w_{s-1}/w_s|\le(1+2j^2/s)/s$. At $j=s$ only $w_s$ survives. Here $s\ge9$.

Truncate at $d$ and subtract the value of the truncation at 1 to preserve the zero derivative at equal energies. Write $B=\Pr(|J|>d)$ for this $s$. Since $\Pr(J^2/s>x)\le2e^{-x}$, integrating the tail gives $\mathbb E(1+J^2/s)^4\le1+8\int_0^\infty(1+x)^3e^{-x}dx=129$. Put $p=n/s\ge2$ and $r=p/(p-1)\le2$. Cauchy–Schwarz gives $\|(1+J^2/s){\bf1}_{|J|>d}\|_r\le129^{1/4}B^{1/(2r)}\le4B^{1/4}$. On the reverse arc Hölder pairs this with $\|e^{2bJ}\|_p\le z^n$ by the preceding hyperbolic bound. On the forward arc $|T_j(2z-1)|\le1$. Correcting the equal-energy value adds at most the forward tail once. Thus (2) holds with
$$
 \epsilon_D=\frac{80}{s} B^{1/4}.
$$
In particular $d=\lceil\sqrt{s\log\log s}\rceil$ gives $\epsilon_D=o(N^{-1})$ for exact inputs. For the target itself the multiplier $A=f(z)/(1+z^n)$ on the real Hilbert space of transfer amplitudes with scalar product $\operatorname{Re}H$ satisfies
$$
 \|A\|\le C_k=\frac{1}{k+1}\left(\frac{k-1}{k+1}\right)^{(k-1)/2}.
$$
On $[0,1]$ maximize $z^{k-1}(1-z^2)/2$ at $z^2=(k-1)/(k+1)$. On the reverse arc use $n-k\ge k$. The residual multiplier $R=(f-p_d)/(1+z^n)$ has norm at most $\epsilon_D$. Both commute with the output spin matrix $\gamma_0$.

The two derivative rows use the same probe $X$. Their full determinant is the scalar product of $AX\wedge A\gamma_0 X$ with $Y\wedge X$, in the source projection order. Here the scalar product of two exterior products is the determinant of their two-by-two matrix of scalar products. This identity concerns the original products of integrals. Since $\gamma_0$ is unitary and $\operatorname{Re}H(Y,X)=0$, their areas are at most $C_k^2 H(X,X)$ and $\sqrt{H(Y,Y)H(X,X)}$. Replacing $A$ by $A-R$ changes the first exterior product by two mixed terms and one quadratic error, of total norm at most $(2C_k\epsilon_D+\epsilon_D^2)H(X,X)$. Consequently
$$
 \frac{|P_N/Z_N^2-\det(\widetilde\tau,\widetilde d)|}
 {H(X,X)^{3/2}}\le
 \sqrt{H(Y,Y)}\,(2C_k\epsilon_D+\epsilon_D^2).
$$
For the stated sublinear horizon this bound is $o(N^{-2})\sqrt{H(Y,Y)}$ with exact inputs.

### A bound on the full integrated numerator throughout the mass cap

The actual magnetic spatial row pays one factor above explicitly. Let $T_{\chi^B}=X-E$ be the complete magnetic mark. It is $T\widehat{\sum_x\chi^B(x)}T$ in the original two-step notation. Thus the weight of its unpadded single-slice matrix element at $v$ is $\lambda_r^{N-v}\lambda_s^v$. For each ordered pair,
$$
 \lambda_r^{N-v}\lambda_s^v
 \le (1-v/N)\lambda_r^N+(v/N)\lambda_s^N .
$$
The two resulting thermal row sums are the two equal coherent squares. The [full magnetic row and pressure estimate][mag] bounds each normalized sum throughout $|m|\le1/2592$. At $q$ and $N-q$ this gives
$$
 H(Y,Y)\le H(X-E,X-E)\le
 \frac{2}{1+m}\min\left(24,\frac{1632}{5\beta_N}\right).
$$
The first inequality is the minimum over real $\alpha$ at $E-\alpha X$. Combining it with the bound on the centered kernel yields the following result for the **original, undivided, independently integrated** numerator at every admitted $N$:
$$
 \frac{|P_N(m)|}{Z_N^2 H(X,X)^{3/2}}
 \le \frac{1}{(t-3)^2}\left(\frac{t-5}{t-3}\right)^{t-5}\sqrt{\frac{2}{1+m}
           \min\left(24,\frac{1632}{5\beta_N}\right)}. \tag{4}
$$
For the reconstruction error with the same left-hand normalization, replace the factor $C_k^2$ preceding the square root by $2C_k\epsilon_D+\epsilon_D^2$. The remaining $H(X,X)$ is a positive, measurable full-current normalization at short separation. A negative upper endpoint in (3) must be certified using signed mixed data at the same mass.

## Exact first-cutoff polynomial certificates

For fixed unit stride and $q=4$, impose $p_d(1)=f(1)$, preserving the equal-energy reading exactly. The table bounds the smallest possible $\epsilon$ in (2) within this scalar class. All errors and the displayed absolute sums of coefficients of the **constructed** polynomials are in millionths. The signs and roots of the physical integrals do not enter these computations.

| $N$ | lags supplied | target | lower | upper | coefficient absolute sum |
|---:|:---|:---|---:|---:|---:|
|36|4 through 8|ordinary|20226|20230|26332400|
|36|4 through 8|centered|7981|7985|7304240|
|36|4 through 10|ordinary|709|713|43185504|
|36|4 through 10|centered|833|837|38089508|
|45|4 through 8|ordinary|47353|47357|48545902|
|45|4 through 8|centered|9626|9630|7072880|
|45|4 through 10|ordinary|4731|4735|205208768|
|45|4 through 10|centered|2289|2294|77195584|

The [exact verifier](check_ward_short_clocks.py) contains all rational coefficients. For the four inequalities in (2), it recursively bisects the interval in the Bernstein basis. Nonnegative coefficients imply nonnegative values by the binomial formula. For the lower bound it chooses $d+1$ rational points and arc choices, subtracts the known equal-energy constant and finds a signed linear combination annihilating all $d$ free columns by rational elimination. The absolute target reading divided by the absolute sum of dual coefficients lower-bounds every admissible error. The sampled linear program located the candidate data; the two certificates use exact arithmetic on the continuous interval.

The [short-time stability calculation](ward_clock_stability.md) explains why high accuracy on sublinear time windows can be necessary. At the negative endpoint the physical signed mixed readings in (3) still need rigorous values or bounds.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/aa2ed447fefd9fc46a3ed967b46cad7f86baf748
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L35-L70
[phase]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean#L23-L34
[gram]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md
[longitudinal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[three]: ../ward_mass/lattice-mass/near_pole_three_lag_ward_window.md
[mag]: ../../november_majorana_transfer_20261201/simultaneous_spatial_tilt.md

**Review and replay.** A separate OpenAI Codex reviewer derived the two-arc Hölder estimate, checked the centered derivative bound and the original magnetic-row constants, and supplied the exterior-product improvement in (4). The reviewer checked all eight lower bounds by independent barycentric dual weights and all 32 upper polynomials by exact Sturm counts. A second OpenAI Codex reviewer constructed the positive spin controls and independently evaluated their full Grams. The two adjacent Python checkers were run on this revision. The imported spatial-tilt checker passed with eight exact Git blobs and two rejected negative controls. These internal AI reviews cover the stated estimates.
