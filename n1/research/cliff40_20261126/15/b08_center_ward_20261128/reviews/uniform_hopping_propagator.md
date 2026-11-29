# Finite-hop inverse estimates and the spatial Ward source

Independent scientific review by OpenAI Codex, 29 November 2026, issue 149. The coordinating author supplied the operator inequality for the averaged hopping matrix and the Schatten Hölder proof. Below are a singular-value refinement, the time-slice normalization and a magnetic field detecting its volume loss.

### All singular values

Keep the [original Wilson matrix and thermal heat bound](uniform_hopping_pressure.md), $V=N^4$, $n=12V$, $H=\operatorname{Re}D_0$, $W=I-D_0/8=(I+B/4)/2$, $m>0$ and $r=8/(8+m)$. The degree-$K$ finite-hop inverse and its error are

$$
G_K=(8+m)^{-1}\sum_{k=0}^K r^kW^k,\qquad
E_K=D_m^{-1}-G_K=r^{K+1}W^{K+1}D_m^{-1}.
$$

Here the sum counts hopping-polynomial degrees. The four directional hops give $\|B/4\|\le1$. Expansion of $W^\dagger W$ gives $W^\dagger W\le I-H/8$. If $\kappa_j$ are the eigenvalues of $H$ in increasing order and $s_j$ lists singular values in decreasing order, min–max gives $s_j(W)\le e^{-\kappa_j/16}$. Also $s_j(D_m^{-1})\le(m+\kappa_j)^{-1}$: on the span of the kinetic eigenvectors numbered $j$ or higher, $\|D_m v\|\|v\|\ge\operatorname{Re}\langle v,D_mv\rangle\ge(m+\kappa_j)\|v\|^2$. Use the increasing-singular-value min–max and invert.

The Schatten norm $\|A\|_p$ means $(\sum_j s_j(A)^p)^{1/p}$, a quasi-norm for $0<p<1$. For $p\ge1$, Schatten Hölder on $k$ copies of $W$ gives $\|W^k\|_p\le\|W\|_{pk}^k$. The stronger product bound below also holds for $0<p<1$. The operator norm of the $l$th exterior power is the product of the first $l$ singular values. Apply submultiplicativity to the factors of $E_K$ to bound this product by the product of the first $l$ numbers

$$
r^{K+1}\frac{e^{-(K+1)\kappa_j/16}}{m+\kappa_j}.
$$

Taking logarithms gives weak majorization in decreasing order. Applying the increasing convex function $x\mapsto e^{px}$ gives the corresponding partial-sum inequalities for the $p$th powers. Singular zero factors follow by a limit, or by discarding zero singular values on the left. There is no assertion that each individual singular value of the product obeys the displayed bound at its own index.

Write $s=p(K+1)/16$. The complete sum and the Gamma integral for $(m+H)^{-p}$ imply

$$
\frac{\|E_K\|_p^p}{n}
\le \frac{r^{p(K+1)}}{\Gamma(p)}
\int_0^\infty e^{-mt}t^{p-1}
\left[\frac{8}{(t+s)^2}+\frac{2}{3V}\mathbf1_{t+s>N^2}\right]dt .\tag{1}
$$

The last part of the integral, after division by $\Gamma(p)$, is $2Q(p,m(N^2-s)_+)/(3Vm^p)$, where $Q(p,x)=\Gamma(p)^{-1}\int_x^\infty e^{-v}v^{p-1}dv$. The first part after that division is bounded by

$$
\begin{cases}
8\Gamma(2-p)s^{p-2},&0<p<2,\\
8e^{ms}E_1(ms),&p=2,\\
8\Gamma(p-2)m^{2-p}/\Gamma(p),&p>2 .
\end{cases}
$$

These follow respectively by the beta integral after dropping $e^{-mt}$, replacing $t/(t+s)^2$ by $1/(t+s)$, and replacing $(t+s)^{-2}$ by $t^{-2}$. The bound $8s^{-2}m^{-p}$ is available in every case. In particular

$$
\frac{\|E_K\|_1}{12V}\le r^{K+1}\left[
\frac{128}{K+1}+\frac{2e^{-m(N^2-(K+1)/16)_+}}{3Vm}\right].\tag{2}
$$

The eight zero spin-colour modes of the flat half-turn holonomy attain the coefficient $2/(3V)$ as $m\downarrow0$ at fixed $N,K$. For any gauge-dependent matrix $A$ with $\|A\|\le1$, (2) bounds $|\operatorname{Tr}(AE_K)|/(12V)$ pointwise. A normalized positive expectation with the **exact original sea**, including one conditioned on any positive-likelihood recovered October output, preserves the bound. It also applies to the spatial average of absolute selected local contractions by choosing individual phases in a bounded test matrix. It supplies no uniform bound of this size for an individual matrix element.

### A quantitative valence truncation for the unrestricted fixed-offset limit

On physical logarithmic running at the prescribed nonnegative masses $m_N\to0$, let $\kappa_1$ be the lowest eigenvalue of $H$. Under the normalized original positive sea, $\mathbb E\kappa_1^{-p}\le C_p(1+\beta)^p$ for each fixed $p>0$ and sufficiently large $N$. The [microscopic and box estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/bare_wilson_inverse_moments.md) depend on the conditional link weight only through its compact polynomial degree and apply to the positive vacuum at any of these test masses, as in the [physical entropy calculation](physical_entropy.md). Thus $\kappa_1>0$ almost surely even at $m=0$ and the same inverse remainder identity holds there. In the heat proof of (1), bound half of $e^{-tH}$ by $e^{-t\kappa_1/2}$ and use the thermal estimate at $s+t/2$. For $1\le p<2$ this gives

$$
\mathbb E\,\frac{\|E_K\|_p^p}{12V}
\le 8\,2^p\Gamma(2-p)s^{p-2}
+\frac{2^{p+1}}{3V}\,\mathbb E\kappa_1^{-p}.
\tag{2a}
$$

The factor $2^p$ in the first term follows by $t\mapsto t/2$ in the beta integral. On a fixed displacement $d$, compose $E_K$ with its unitary site shift and take the block diagonal in sites. This pinching is a mean over unitary diagonal phase conjugations and contracts the Schatten $p$ norm. Translation invariance, allowing the unit thermal phases, therefore gives $\mathbb E\|E_K(x+d,x)\|_p^p\le\mathbb E\|E_K\|_p^p/V$ for a specified pair of sites. This use of averaging is under the physical measure, not a fieldwise point-source inequality.

Let $Y$ be $\beta$ times the product of the norms of the two original clovers on fixed stencils. The [joint rooted curvature proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/rooted_plaquette_reflection.md) gives a uniform exponential moment of each scaled plaquette energy. The inequality $\beta|v_P|^2\le2\beta(1-q_P)$, the finite clover sum, and $2ab\le a^2+b^2$ imply $\sup_N\mathbb E e^{cY}<\infty$ for some $c>0$. In particular $\|Y\mathbf1_{Y>L}\|_3\le C e^{-c'L}$. Below this cutoff use (2a) at $p=1$. Above it use Hölder and (2a) at $p=3/2$, whose fixed-block right side stays bounded uniformly on this running family. Choosing $L=2\log(K+1)/c'$ yields

$$
\mathbb E\left[Y\,\|E_K(x+d,x)\|\right]
\le C[1+\log(K+1)]\left[\frac{1}{K+1}+\frac{1+\beta}{V}\right].\tag{2b}
$$

Thus (2b) controls the scaled readout error at the actual prescribed masses, including zero, for a fixed local clover pair. For fixed $K$ each term of $G_K$ has finitely many hops; in a common finite tree frame its links converge in probability to identity. The same rooted scaled curvatures converge jointly to the three Maxwell colours with all finite moments. Uniform integrability and bounded finite-hop matrices permit multiplying the two limits. Taking $N\to\infty$ and then $K\to\infty$ in (2b) gives the previously established [fixed-offset Maxwell and free Wilson–Majorana tensor](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/joint_microscopic_gluino_curvature.md). In the free infinite-lattice inverse the same heat estimate with no finite-volume term gives convergence of its fixed block, equivalently by its integrable Fourier inverse. Formula (2b) provides a rate in hopping degree; the fixed-degree Maxwell comparison is a limit in $N$.

### Physical Ward normalization

Write $X_\ell(G)$ for one actual projected row with source time $\ell$ and propagator $G$. For displacements crossing the thermal seam include its unit phase when changing the temporal origin. The [original spatially averaged source](../physical_period/review.md) maps the four external spin components into one source slice with norm at most $12N^{-3/2}$. The sink maps its slice back to four spin components with norm at most $12N^{3/2}$. Each of the six planes multiplies a spin unitary and a colour vector of norm at most two; the three-plane mixing sink has half this bound. The centered shifts have total absolute weight one. Both readout spin projections have norm one. Cyclicity writes $X_\ell(G)=\operatorname{Tr}(A_\ell G)$ with $\operatorname{rank}A_\ell\le4$, $\|A_\ell\|\le144$. Its range is in the source slice. For each individual sink shift, the $N$ source slices and the $N$ corresponding sink slices form orthogonal blocks. Hence $N^{-1}\sum_\ell A_\ell$ has norm at most $144/N$ by the block norm and the triangle inequality over shifts, and rank at most $4N$.

For $\bar X=N^{-1}\sum_\ell X_\ell$ the singular-value trace inequality now gives

$$
|\bar X(E_K)|\le\frac{144}{N}\sum_{j=1}^{4N}s_j(E_K)
\le576\min\!\left(\frac{r^{K+1}}m,\ (3N^3)^{1/p}\frac{\|E_K\|_p}{(12V)^{1/p}}\right),\quad p\ge1 .\tag{3}
$$

For one specified time the same formula has $3V$ in place of $3N^3$, by the rank-four test. The mixing sink halves these bounds. Only translation-invariant physical averaging identifies the specified-time expectation with the complete temporal average. Also $G_K$ has zero block between slices at cyclic distance greater than $K$, including for the centered translates.

There is a separate rootwise estimate for the complete inverse. Write $A=\operatorname{Re}D_m$. Then $A^{1/2}D_m^{-1}A^{1/2}$ has norm at most one, by inverting $I$ plus a skew-Hermitian matrix. The positive spatial part gives $A\ge mI+I-(T_0+T_0^\dagger)/2$ for the covariant thermal shift $T_0$. After fixing the time chain at each spatial site, the boundary twist is unitary. The diagonal time kernel of this last scalar inverse for any twist is bounded by its periodic value, by the positive nearest-neighbour walk expansion. For the projection $\Pi_\ell$ onto any time slice, sandwiching $D_m^{-1}$ and applying Cauchy thus gives

$$
\|\Pi_{\ell'}D_m^{-1}\Pi_\ell\|\le
\frac1N\sum_{\substack{0\le j<N\\\mathrm{periodic\ time\ modes}}}
\frac1{1+m-\cos(2\pi j/N)}
=\frac{\coth[(N/2)\operatorname{arcosh}(1+m)]}{\sqrt{m(m+2)}} .
$$

The equality is the periodization of the line kernel $e^{-|d|\operatorname{arcosh}(1+m)}/\sqrt{m(m+2)}$. Time separation supplies another bound valid even for $E_K$. In the Neumann series group the $k$ factors of $4I+B$ by the number $q$ of temporal directional hops (norm one). The other factor $4I+B_{\rm spatial}$ has norm at most seven and preserves time slices. To traverse cyclic distance $d$ requires $q\ge d$. Summing all lengths bounds the tail block by

$$
\sum_{q\ge d}\sum_{k\ge q}
{k\choose q}\frac{7^{k-q}}{(8+m)^{k+1}}
=\frac{(1+m)^{-d}}m .
$$

Both sums count hop positions. This retains the full spatial sink. In an individual centered row use the actual distances $t-1,t+1$ and their absolute coefficients $1/2$.

### A magnetic row attaining the spatial volume loss

On any admitted even period take the [quantized static spatial $12$ flux](cartan_fields.md), raising the two diagonal link phases to the integer power $N^2/4$. Its plaquette angle is $\pi/2$ and its magnetic clover is $b=2$. Put $i\sigma_1$ on every temporal link of a single time sheet, and the identity on the other temporal links. Adjoint temporal transport across this sheet reverses the third colour; together with the antiperiodic seam the neutral gluino has periodic holonomy. The other two colours are excluded from any covariantly constant section by the nontrivial $12$ adjoint plaquette. The kinetic quadratic form is the sum of covariant squared differences, so the kernel of $D_0$ consists exactly of the four constant spin states times that parallel colour section. They also lie in the kernel of $D_0^\dagger$, since every covariant hop fixes them with thermal sign included. Consequently this is a reducing subspace and $mD_m^{-1}$ converges to its orthogonal projector.

After bringing the spatially averaged source to time zero, the neutral section has sign change across the translated Weyl sheet and across the fixed spin seam. Its product of signs at source and sink is negative on exactly $t$ of the $N$ translations, for separation $0<t<N$. The spatial magnetic clover is independent of space and time. Electric clovers occur only on the two slices adjoining the sheet, so their product at the separated source and sink vanishes for $2\le t\le N-2$. Mixed electric–magnetic spin traces against the zero-mode spin identity vanish. The magnetic spin matrix squares to $-b^2I$ and the original contraction has a minus sign. The spatial sink sum and normalized source leave the factor $N^3/V=1/N$ from the projector. For the **original ordinary mass-row trace**, averaging the complete spacetime orbit at $t=N/3$ yields

$$
\lim_{m\downarrow0}m\,\bar c_1(E_K)
=\frac{4b^2}{N}\frac{N-2t}{N}=\frac{4b^2}{3N},\qquad
\lim_{m\downarrow0}\frac{m\|E_K\|_1}{12V}=\frac4{12V}.
$$

Here $K$ is arbitrary and fixed, so $mG_K\to0$. The ratio of the two limits is $4b^2N^3$. This obstructs a cutoff-independent transfer of the trace-per-coordinate estimate to this Ward row, even after restoring all translations. A single orbit can carry this reduced-row pole. Its weight in the exact unrestricted sea includes its vanishing vacuum Pfaffian. The calculation determines neither the contribution of its neighborhoods to that sea nor a signed Ward mass zero.
