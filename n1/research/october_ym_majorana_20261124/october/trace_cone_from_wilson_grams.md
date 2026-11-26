# The October trace spectrum from spatially shifted Wilson words

Use the [single centered trace](uv_trace_heat_law.md) in the designated or original unselected $SU(2)$ table. Let $v_s$ be the trace at positive time $s/2$ and $C(s)=\|v_s\|^2$ its two-point function. Write $H$ for the energy and $\mathbf P$ for the three commuting spatial momenta in its chamber. October uses $U(\mathbf u)=\exp(i\mathbf u\cdot\mathbf P)$ for spatial translations, with the Euclidean spatial inner product in the exponent. The heat operators commute with every $U(\mathbf u)$, hence so do their spectral projections. At $s>0$ let $\nu_s$ be the joint spectral probability at $v_s/\sqrt{C(s)}$, in the **unscaled** energy and momentum coordinates $(E,\mathbf p)$. [October joint spectral measure and translation convention](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Heat/Lift.lean)

## Rotation and the forward cone

The measure $d\mu=C(s)e^{sE}\,d\nu_s$ is independent of $s$. In fact $v_t=e^{-(t-s)H/2}v_s$ for $t>s$; multiplying its vector spectral measure by $e^{tE}$ cancels the change. This defines a positive, locally finite measure with $\int e^{-aE}\,d\mu=C(a)$ for every $a>0$. Translating the trace in the ket by a spatial vector $\mathbf u$ and reflecting the bra gives two points with displacement $(a,\mathbf u)$. The quotient trace is a rotation scalar and the one-point subtraction is invariant. A Euclidean rotation and translation take these two insertions to the centered time-axis pair of separation $\sqrt{a^2+|\mathbf u|^2}$. Thus

$$
\int e^{-aE+i\mathbf u\cdot\mathbf p}\,d\mu
=\langle v_a,U(\mathbf u)v_a\rangle
=C\!\left(\sqrt{a^2+|\mathbf u|^2}\right).
\tag{1}
$$

This uses the reflected representative in the bra. The unselected table has its own Euclidean invariance, and the selected character inherits rotational covariance. [Quotient scalar](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/Centered.lean#L63-L79) · [Covariance on the same resolution](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean#L137-L146)

Fix a unit spatial vector $\mathbf n$. For complex $z$ with $|z|<a$, the right side of (1) at $\mathbf u=z\mathbf n$ is holomorphic, using the square root with positive real part. Indeed $C(w)=\int e^{-wE}\,d\mu$ is holomorphic for $\Re w>0$. Set $\xi=\mathbf n\cdot\mathbf p$. To identify the analytic continuation with exponential moments, integrate $[2\sin(t\xi/2)/t]^{2k}$ against $e^{-aE}d\mu$ for real $t$. Expanding the power gives the centered $2k$th finite difference of (1), multiplied by $(-1)^k/t^{2k}$. Its limit is finite by analyticity at zero. Fatou gives finiteness of the $2k$th moment. Domination by $|\xi|^{2k}$ then identifies it with $(-1)^k$ times the $2k$th derivative. The characteristic function is even, so the damped marginal of $\xi$ is symmetric. Summing the nonnegative series for $\cosh(b\xi)$ and using the Taylor radius $a$ now gives

$$
\int e^{-aE+b\mathbf n\cdot\mathbf p}\,d\mu
=C\!\left(\sqrt{a^2-b^2}\right),\qquad |b|<a .
\tag{2}
$$

Replace $(a,b)$ by $(\lambda a,\lambda b)$. As $\lambda\to\infty$ the right side stays bounded because $C$ decreases. If $b\mathbf n\cdot\mathbf p-aE>0$ on a set of positive measure, the left side diverges by Fatou. Taking rational $b/a$ tending to one and a countable dense set of directions gives $E\ge|\mathbf p|$ almost everywhere. Equation (2) depends only on the Minkowski length of the future timelike dual vector. It therefore also holds with the same value for the pushforward of $\mu$ by any proper orthochronous Lorentz transformation. The Laplace transform determines the measure here: after tilting at a timelike point, it is a finite measure with exponential moments on a neighborhood of zero. Equality of those transforms gives equality of the characteristic functions by analytic continuation along each real direction, then equality of the tilted measures by Fourier uniqueness. Removing the positive tilt proves Lorentz invariance. This proves exact forward-cone support and invariance for the unselected trace as well.

In the designated phase the published trace measure has forward-cone support, is invariant under the source's Lorentz group and has time-axis transform $C(a)$. The same timelike Laplace uniqueness identifies it with $\mu$ at finite $s$. The Lean support lemma applies to the finite tilt $d\nu_1=e^{-E}d\mu/C(1)$: its exponential integrals are bounded by those of $d\mu/C(1)$ since $E\ge0$. The tilt is strictly positive and preserves the support. [Frozen trace spectrum](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/WilsonTrace.lean#L80-L104) · [Checked support and shifted-word lemmas](OctoberTraceConeMeasurements.lean) · [Binary comparison](trace_cone_measurements_replay.json)

## Scaling and the October coefficient

In the normalized state measure $\nu_s$ put $q^0=sE$ and $\mathbf q=s\mathbf p$. For $r\ge0$ and real $\mathbf u$, (1) and the trace length ratio give the mixed Laplace–Fourier limit

$$
\int e^{-r q^0+i\mathbf u\cdot\mathbf q}\,d\nu_s
=\frac{C\!\left(s\sqrt{(1+r)^2+|\mathbf u|^2}\right)}{C(s)}
\longrightarrow \big((1+r)^2+|\mathbf u|^2\big)^{-4}.
\tag{3}
$$

The energy marginal is tight by its gamma limit, and the forward cone now bounds the other three coordinates. To invert (3), let $a=1+r$, $R=|\mathbf q|$ and integrate first over $q^0$:

$$
\int_R^\infty e^{-a q^0}\big((q^0)^2-R^2\big)^2\,dq^0
=e^{-aR}\left(\frac{8R^2}{a^3}+\frac{24R}{a^4}+\frac{24}{a^5}\right).
$$

Spherical integration gives $\int_{\mathbb R^3} e^{-aR+i\mathbf u\cdot\mathbf q}\,d^3\mathbf q=8\pi a/(a^2+|\mathbf u|^2)^2$. For $|\mathbf u|>0$ this follows by integrating $4\pi R e^{-aR}\sin(R|\mathbf u|)/|\mathbf u|$ over $R>0$; continuity gives the value at zero. Therefore the mixed transform of the unnormalized candidate density is

$$
\left(\frac8{a^3}\partial_a^2-\frac{24}{a^4}\partial_a+\frac{24}{a^5}\right)
\frac{8\pi a}{(a^2+|\mathbf u|^2)^2}
=\frac{1536\pi}{(a^2+|\mathbf u|^2)^4}.
$$

Differentiation under this integral uses exponential decay at each $a>0$. The mixed transform determines every subsequential probability limit: first apply Fourier uniqueness to the spatial marginal tilted by each $e^{-rq^0}$, then Laplace uniqueness for energy on each spatial Borel set. Hence the limiting normalized density in $dq^0\,d^3\mathbf q$ is

$$
\frac{e^{-q^0}}{1536\pi}
\big((q^0)^2-|\mathbf q|^2\big)^2\,\mathbf 1_{q^0\ge|\mathbf q|}.
\tag{4}
$$

For a continuous compactly supported test $f$, multiplication by $e^{q^0}$ removes the damping in (4). Multiplication by $s^8\log^2(1/s)C(s)\to9/\pi^4$ gives the original unnormalized formula

$$
\lim_{s\downarrow0}s^8\log^2(1/s)
\int f(sE,s\mathbf p)\,d\mu
=\frac{3}{512\pi^5}\int_{q^0\ge|\mathbf q|}
 f(q^0,\mathbf q)\big((q^0)^2-|\mathbf q|^2\big)^2\,dq^0\,d^3\mathbf q .
\tag{5}
$$

The same limit holds on every Schwartz test. For $R\ge1$ and sufficiently small $s$, the rescaled measure on $q^0\le R$ is at most $e\,s^8\log^2(1/s) C(s/R)$. The short-distance coefficient bounds this by a constant times $R^8$, because $\log(R/s)\ge\log(1/s)>0$. On dyadic energy shells a Schwartz bound of degree greater than eight gives a summable tail, uniform in $s$. The limiting density has the same polynomial growth. Equation (5) recovers the selected October spectral coefficient using only the trace short-distance input, chamber translations and rotations; it also computes it for the original unselected chamber. [Submitted Schwartz scaling theorem](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/TraceExtension/LogScaling.lean#L151-L162) · [Independent analytic review](uv_trace_momentum_review.md)

## Joint finite measurements

Use the finite heat Gram bins at step $s$. For spatial frequency spacing $h>0$, integer $M\ge2$, and bin angles $\theta_k=2\pi k/M$, apply to each heat-bin word combination, in each spatial direction, the translation polynomial

$$
F_k(\theta)=\frac1M\sum_{\substack{0\le j<M\\\mathrm{spatial\ shifts}}}
  e^{ij(\theta-\theta_k)},\qquad \theta=hq_i .
$$

Its $j$th term translates the original word by $jsh$ in that direction. The squared norm of the resulting word combination is again a positive finite Wilson Gram form. The continuum multipliers commute. Discrete Fourier orthogonality gives $\sum_{k\;\mathrm{bins}}|F_k(\theta)|^2=1$, including at Fourier grid points. Conditional on the true momentum, the three spatial bins can thus be sampled independently with these weights. Read the signed principal angle of each bin divided by $h$.

At circular distance $d>0$, the geometric series bounds $|F_k|^2\le\pi^2/(M^2d^2)$. Along each semicircle, beyond a distance $\delta\in(0,\pi)$, consecutive bin distances increase by $2\pi/M$. Bounding the resulting series on the two semicircles by the first terms plus the integrals gives

$$
\Pr(d>\delta)\le \frac{\pi}{M\delta}+\frac{2\pi^2}{M^2\delta^2}.
$$

When each true coordinate has $|q_i|<\pi/h-\epsilon$, wrap-around errors larger than $\epsilon$ occur only if one of the three circular distances exceeds $h\epsilon$. Use the union bound and the displayed estimate. The omitted frequencies lie outside a growing cube and have uniformly vanishing probability by tightness. Take $h\downarrow0$, $Mh\to\infty$, and let the heat bin count and truncation grow as in the [one-variable construction](wilson_heat_histogram.md). A per-bin absolute accuracy $\eta$ gives total finite error at most $(m+1)M^3\eta$ before normalization. It can be made arbitrarily small, since all translated cylinders are in one finite list at each stage. Their spatial extents are allowed for before choosing the period, and the genuine finite reflected copies all use one common time seam. This yields (4) in joint weak law from positive finite Wilson measurements. The energy coordinate is obtained by capping $-\log x$ as in the trace calculation, or by the continuous mapping theorem after controlling the heat endpoint $x=0$. Compact tests in (5) then use a bounded continuous tilt on their supports. [Independent finite-bin scope review](finite_joint_momentum_review.md)

**One sequence for the unnormalized Schwartz limit.** Fix $s_j\downarrow0$. In the full four-momentum max-norm ball $B_j$ choose $0\le\chi_j\le1$ continuous, equal to one on $B_j$ and zero outside $B_{j+1}$. At stage $j$ multiply the finite bin masses by
$$
s_j^8\log^2(1/s_j)\,\widehat C(s_j)\,e^{q^0}\chi_j(q),
$$
where $\widehat C(s_j)$ is the simultaneously measured finite trace Gram norm squared. Read $q^0=-\log x$ for $x>0$, and set the entire weight at $x=0$ to zero. As a function of heat and spatial frequency this weight is bounded and continuous for each fixed $j$: it vanishes for $x<e^{-(j+1)}$. Control the normalizer and the bins together after choosing $j$.

Take a countable family of compactly supported continuous tests that is uniformly dense on each compact with approximants supported in a common larger ball. For each integer $R\ge1$ fix one continuous majorant between $\mathbf1_{B_R}$ and $\mathbf1_{B_{R+1}}$. Require absolute error at most $1/j$ on the first $j$ tests and the majorants for $1\le R\le j+1$, against the exact scaled measure in (5) multiplied by $\chi_j$. This is a finite request at each stage. The finite measures are positive. The majorants and the energy-cap estimate bound their mass on $B_R$ by a common constant times $(1+R)^8$ over all $R\ge1$: above the last tested radius the finite support is already in $B_{j+1}$. Uniform approximation on compact supports now gives convergence on every such test. For a Schwartz test of decay order $N>8$, the common growth bound gives a tail bounded by a constant times $R^{8-N}$ by dyadic summation. This proves (5) on that single sequence of positive finite Wilson measurements for every Schwartz test. [Scope review of the diagonal and the measured normalization](finite_joint_momentum_review.md)
