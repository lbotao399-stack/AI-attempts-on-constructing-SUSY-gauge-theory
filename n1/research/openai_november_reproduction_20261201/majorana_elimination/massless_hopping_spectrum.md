# Two original massless gluino-current readings at the physical time separation

Set the bare mass to zero and $g_N^2=4/\beta=1/\log N$ in the unmodified signed $SU(2)$ theory. Use $C_N(d)$ for the [transported spatial hopping current](transported_hopping_current.md) at time separation $d$. A second reading $C_N^B(d)$ uses at each endpoint its own original magnetic clover $F_{23}(x)$ as the Lie algebra generator of left multiplication on the direction-one fermion link. This is a local color-singlet bilinear at each endpoint; it has no external Wilson line. Both have mean zero and use the complete physical gauge measure. At fixed integer $R$ take refinement first. Then
$$
 \lim_{R\to\infty}R^6\lim_{N\to\infty} C_N(R)=\frac4{\pi^4},\qquad
 \lim_{R\to\infty}R^{10}\lim_{N\to\infty}g_N^{-2} C_N^B(R)
       =\frac3{\pi^6}.                                                   \tag{1}
$$
There are also single-limit bounds at exactly $d=N/3$:
$$
 \lim_{3\mid N,\ N\to\infty}\frac{\log C_N(N/3)}{N}
 =\lim_{3\mid N,\ N\to\infty}\frac{\log C_N^B(N/3)}{N}=0.               \tag{2}
$$
The positive low-energy transition measures from these two sources have refinement-first cumulative powers six and ten, respectively, with coefficients computed below.

## Gauge invariance, connectedness and the microscopic coefficient

Replacing $i n\cdot\sigma$ by $F_{23}$ in the [derivative of the native hopping](transported_hopping_current.md) defines $X_B=K^{1/2}v\,\partial_{e,F_{23}}F K^{1/2}$ in the same transfer. Here $F$ without plane indices is the local Fock density. $X_B$ is Hermitian and preserves the physical Gauss sector. The single-link derivative leaves $F_{23}$ fixed, including every leaf. A spatial reflection through the tail normal to axis two changes the sign of this clover, preserves the oriented marked link, and preserves the integration law. Its spin representative $i\gamma_5\gamma_2$ obeys $S^TCS=C$ and fixes $\gamma_1$ under conjugation. This proves the zero one-point function. Gauge symmetry gives zero for the untransported one-point of the fixed-axis force. For a nonzero clover, $X_B$ couples the filled state to two holes. The pointwise squared norm of this component of $(\partial_{e,F_{23}}F)\Omega$ equals the squared color norm of the native clover coefficients. It is nonzero on an open set. Injectivity of $K$, the physical filled-state test and the Hilbert–Schmidt formula give $C_N^B(d)>0$ at every $1\le d<N$. The same formula gives log convexity in $d$ for this singlet. These finite positivity results hold on the whole bare cap.

At $m=0$ the original [signed microscopic theorem][joint] applies to any fixed number of rooted gluino and scaled clover coordinates at fixed lattice spacetime displacements. It includes the exceptional complementary minors. In its rooted frame the finite temporal line and the two marked adjoint links tend to identity. Finite products of these links can be retained by the bounded-row estimate in that theorem. The limiting gluino fields have the free Wilson covariance, independent of the Maxwell clovers.

At separation $R$ the long free propagators at each of the finitely shifted site pairs are $\pm\gamma_0/(2\pi^2 R^3)+O(R^{-4})$. The same leading matrix at the two ends of the marked link permits antisymmetrization of the original link bilinear before computing its leading cross contraction:
$$
 \tfrac12\{ C P_1^-\otimes L_n-(C P_1^-\otimes L_n)^T\}
    =-\tfrac12 C\gamma_1\otimes L_n .
$$
At the two separated insertions the connected Majorana loop is $-1/2$ times the spin-color trace of $\gamma_1 L_n G(R)\gamma_1 L_{n'}G(-R)$. A self-contraction at either end has zero color trace. With axes in imaginary-quaternion units,
$$
 \operatorname{tr}_{\rm spin}(\gamma_1\gamma_0\gamma_1(-\gamma_0))=4,
 \qquad \operatorname{tr}_{\rm adj}(L_nL_{n'})=-8 n\cdot n'.
$$
Thus its leading coefficient is $4 n\cdot n'/\pi^4$ at power $R^{-6}$. For the local singlet, $F_{23}=F_{23}^A(-i\sigma_A/2)$ in the native color basis. Inserting it at both ends supplies $1/4$ times the color dot product of the clover coefficients. The limiting covariance of $F_{23}/g_N$ along the time axis is $1/(\pi^2R^4)+O(R^{-5})$ per color, with zero off-diagonal colors. The three colors give $(4/\pi^4)(1/4)(3/\pi^2)=3/\pi^6$, proving (1). The two four-leaf averages and the one-bond point splits retain the same leading coefficients. [Rooted joint theorem and its four-leaf Fourier estimates][joint]

For each source let $H_N(d)$ be $C_N(d)$ or $g_N^{-2} C_N^B(d)$, and write $H(R)=\lim_N H_N(R)$. Log convexity gives for $d\ge R+1$
$$
 H_N(d)\ge H_N(R)\big[H_N(R+1)/H_N(R)\big]^{d-R}.
$$
Use (1) first at each sufficiently large fixed $R$, then let $R\to\infty$. The ratio $H(R+1)/H(R)$ tends to one. Hence the lower limit in (2) is at least zero. At $m=0$ the Pfaffian is nonnegative: positive mass makes the Wilson operator strictly accretive, gives a nonsingular interpolation to flat links and fixes the positive orientation. Continuity gives nonnegativity at zero. After the [two Haar integrations by parts](transported_hopping_current.md), each action derivative is bounded on the original links, including the bounded clover used as its generator. For $2\le d\le N-2$, both unscaled correlations consequently have absolute value at most $C\beta^2$. This proves the matching upper limit. No rate of convergence in $N$ of the microscopic theorem is needed.

The same proof applies to any $m_N\to0$ in the [signed microscopic theorem's mass interval][joint], including its negative portion $-d_0(\beta)/2\le m_N\le0$ with $d_0(\beta)$ specified in the [sign estimate][sign]. For the upper bound in that portion, the absolute-to-signed vacuum ratio is at most $(1-2V2^{-2L^4})^{-1}$ eventually, with $V=N^4$, $L=\lfloor1/(64\sqrt{d_0})\rfloor$. The two Haar derivatives thus give the same polynomial bound. This extension does not cover a fixed negative bare mass.

In particular the proof of (2) works uniformly for $d/N$ in any compact subinterval of $(0,1)$. Normalize the nonnegative summands of the exact transfer trace at clock $d$ to a probability, and let $h=\log(\lambda_i/\lambda_j)$ be the signed transition energy. For every $\eta>0$ its tail satisfies
$$
 \Pr_d(|h|>\eta)\le
 \frac{H_N(2)+H_N(N-2)}{H_N(d)}
          e^{-\eta\min(d-2,N-2-d)}.
$$
Compare each positive-energy term to the same term at clock two and each negative-energy term to clock $N-2$. Both short-clock readings are polynomially bounded by the action derivatives. Thus all fixed neighboring clock ratios $H_N(d+j)/H_N(d)$ tend to one on those compact subintervals. Indeed the ratio is the expectation of $e^{-jh}$; apply the same bound with the two distances reduced by $|j|$ on $|h|>\eta$, then let $\eta\downarrow0$.

## Spectral weight at the lower transition edge

In (3) of the [full-measure calculation](transported_hopping_current.md) let $\lambda_i,\lambda_j$ be the positive transfer eigenvalues on the long and short arcs. The transition energy in lattice units is $h=\log(\lambda_i/\lambda_j)$. For the local clover current both indices are physical. Keep $\lambda_j<\lambda_i$ and use half weight on each ordered equal-eigenvalue pair, including degeneracies. Give a point at energy $h$ the weight $g_N^{-2}\lambda_i^{N-2}e^{-h}|\langle j|X_B|i\rangle|^2/Z$, counted with those multiplicities. Denote the resulting positive measure by $\nu_N^B$. The lag-two weighting makes its total at most $g_N^{-2}C_N^B(2)$. Hermiticity on the physical space gives, for $2\le d\le N-2$,
$$
 g_N^{-2} C_N^B(d)=\int_{[0,\infty)}
       [e^{-(d-2)h}+e^{-(N-d-2)h}]\,d\nu_N^B(h).                       \tag{3}
$$
For the transported axis take $i$ physical and $j$ in the adjoint sector at the tail. Use the same lag-two weight with $X_n$ in place of $X_B$ and without $g_N^{-2}$. Keep just $h>0$ for its positive-energy measure $\nu_N$. In this case the full spectral sum includes the separate $h\le0$ transitions and has only one image per ordered pair.

For the singlet at fixed $d$ and any fixed $M>d$, the second image in (3) is bounded by the first image at $M$ once $N\ge M+d$. For the transported force, the omitted $h\le0$ contribution at $d$ is bounded by its full correlation at $M$. In both cases take the upper limit at fixed $M$, then $M\to\infty$ and use (1). The neglected contributions tend to zero. The resulting measures are bounded after compactifying through $s=e^{-h}\in[0,1]$. All nonnegative integer moments converge by (1)'s fixed-lag limits, so polynomial density gives unique weak limits in this compactification. Write $\nu,\nu^B$ for their finite-energy parts. Their masses at $h=0$ vanish since $H(R)\to0$.

The Laplace transform at integer argument $R-2$ of the limiting measure is $H(R)$ for $R>2$. Monotonicity extends its power and coefficient to real arguments tending to infinity. If that power is $k$ and coefficient is $b$, the Laplace transforms of the rescaled measures $M^k\nu(d(u/M))$ tend to $b z^{-k}$ at every real $z>0$. Exponential tilting gives tightness on compact sets and Laplace uniqueness identifies the vague limit as $b u^{k-1}du/(k-1)!$. Neither endpoint of $[0,1]$ has mass in that limit. Therefore
$$
 \lim_{h\downarrow0}\frac{\nu([0,h])}{h^6}=\frac{4}{\pi^4\,6!},
 \qquad
 \lim_{h\downarrow0}\frac{\nu^B([0,h])}{h^{10}}=\frac{3}{\pi^6\,10!}.  \tag{4}
$$
Equation (2) excludes an exponential cost in $N$ at the physical clock. Equation (4) takes refinement before the energy window shrinks. A nonzero continuum amplitude at fixed physical separation, a uniform bound on energies of order $1/N$, and the B08 signed Ward numerator require further estimates.

Li Botao, human operator. OpenAI Codex derivation on input [3be0af44][input]. Distinct OpenAI Codex AI reviews by scope_review and transfer_review verified the physical cone, reflection, Wick and Maxwell coefficients, contact distances, moment representation and limit order. [Exact spin, transport and moment checks](check_transported_hopping.py)

[joint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/joint_microscopic_gluino_curvature.md
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3be0af44f64b223eeb26e7748e542ba121ee5d40
[sign]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/sign.md
