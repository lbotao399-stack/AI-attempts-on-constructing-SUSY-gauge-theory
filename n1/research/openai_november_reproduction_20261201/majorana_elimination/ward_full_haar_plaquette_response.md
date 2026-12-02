# First response of the full signed Ward integral to an axis insertion

Wilson–Majorana B08/C14, [Issue 107][issue], input [73bbbb4b][input]. Li Botao, human operator. OpenAI Codex, derivation. Use the gauge-invariant [two-cap insertion][cap] with cap area $a=r^2/4$. At $a=1$ the starting law is exactly the original Wilson–Majorana law. Write $f(U)$ for the entire undivided vacuum or marked row times the original Wilson factor and $dU$ for product Haar. The mark retains the [QCD density times source][qcd] and the [SU(5) partition prescription][chiral].

For $a\uparrow1$ put $b=1-a$ and $t=(b/a)^2$ (an expansion parameter, independent of the physical clock). For each plaquette $p$ set $q_p=\operatorname{tr}_{\bf2}(U_p)/2$. At each admitted cutoff,
$$
 \lim_{a\uparrow1}\frac{\int f(U)[H_r(U)/a^{4V}-1]dU}{t^4}
 =\int f(U)\sum_{p\;\mathrm{plaquettes}}
       \left[\frac{1}{2(1-q_p^2)}-1\right]dU .                         \tag{1}
$$
Central plaquettes form a Haar-null set. This insertion is absolutely integrable for bounded $f$. Dividing an undivided row by its marked vacuum subtracts the vacuum response times the original normalized row before division by $Z_m$. For a two-history Ward determinant use the sum of the two one-history insertions in its complete integrand and subtract twice the logarithmic vacuum response when dividing by the squared vacuum. This retains all cross terms of the determinant.

## Complementary caps and the first cycle

On the sphere denote the constant averaging operator by $P$ and the normalized one-step cap average (uniform on a cap of area $a$) by $A_a$. Its square $K_a=A_a^2$ has kernel $h/a$ in the notation of [the transfer proof][cap]. If $J$ denotes the antipodal map, the complementary cap gives $a A_a=P-bJA_b$. The antipodal map commutes with the cap averages, fixes constants and squares to identity. Consequently
$$
 K_a=P+t(K_b-P).
$$
Apply this equality to each oriented bond in $H_r/a^{4V}$ before integrating the site axes. The coefficient for a chosen set of edges is the integral of the product of their centered kernels $K_b-1$. A vertex incident to just one chosen edge kills that term by the uniform sphere integral. For $N\ge36$ the smallest nonempty surviving edge sets have four edges and are precisely the elementary squares: paths of at most four edges lift to the ordinary lattice, which has neither triangles nor multiple edges. A four-cycle term is its fully selected probability integral minus the ordinary Haar integral, since every proper subset integrates as a forest.

To evaluate the fully selected probability integral, first draw independent site frames rotating the third axis to their chosen sphere directions, with uniform stabilizer phases. The four links in these frames have independent densities $K_b$ about the common axis. Transforming back makes the cycle gauge invariant. On a single loop such a law is determined by the conjugacy law of its holonomy: fixing three links to identity along a tree leaves the product, and undoing the gauge change with independent Haar vertex frames gives back the law. Links outside the cycle are independent Haar conditional on those frames. This argument applies when $f$ depends on all the links.

Each of the four frame links is within $C\sqrt b$ of the circle subgroup, and its law is invariant under multiplication by an independent uniform circle phase on either side. The same holds for the product, with a larger chord constant. For fixed product matrix before the final independent phase, let $R$ be the modulus of its upper left entry. The resulting half-trace has law $R\cos\theta$ with $\theta$ uniform on the circle and $1-R\le Cb$ for small $b$. The arcsine density at radius $R$ exceeds that at radius one inside $(-R,R)$, and vanishes outside. Their total variation distance is therefore $2\arccos(R)/\pi$. The conjugated product law converges in total variation to the conjugacy average of a Haar circle element. Relative to the full Haar angle density $2\sin^2 v/\pi$ on $[0,\pi]$, its angle density $1/\pi$ gives exactly the multiplier in (1) before subtracting one. Thus even a bounded measurable $f$ has the stated cycle limit.

With $k$ selected edges the absolute integral of their centered product against bounded $f$ is at most $2^k\|f\|_\infty$: freeze the axes, integrate each link against probability Haar and use $\int K_b\,dU_e=1$. At fixed $N$ this handles all higher edge sets uniformly as $b\downarrow0$, proving (1).

## Absolute control under the original marked law

For $f=F e^{-\beta E}$ use its own complete polynomial $F$ of linkwise quaternion degree at most $d$. A single physical Ward determinant also has fixed degree in each link of either history. Write $\|f\|_1=\int|f|\,dU$. For a fixed exterior the Wilson tilt is $s x$ in the real staple coordinate $x$, with $0\le s\le6\beta$. By [the finite-degree conditional estimate][conditional], the probability density with absolute mark $|F|$ relative to link Haar is at most
$$
 C_d(1+s)^{3/2}e^{-s(1-x)/2}.
$$
Indeed the marked polynomial normalized by its tilted mean modulus costs at most $C_d(1+s(1-x))^d$; half the exponential absorbs this polynomial. An identically zero fiber contributes zero in undivided form.

For fixed axes the density $K_b$ is a probability mixture of uniform cosets of the circle stabilizer, by its invariance under that stabilizer. On any such great circle the staple coordinate is $R\cos(\theta-\phi)$ for $0\le R\le1$. Its mean of $e^{-s(1-x)/2}$ is at most $C/\sqrt{1+s}$, by the even exponential series in $R$ and the bound $1-\cos\theta\ge2\theta^2/\pi^2$. The marked one-link expectation of $K_b$ is therefore at most $C_d(1+\beta)$ for all $0<b<1$.

For a selected edge set with $k$ edges, $v$ incident vertices and $c$ connected components, retain a spanning tree per component. Peel each of the $k-v+c$ non-tree factors $|K_b-1|$ using the last bound while conditioning under the original marked measure on the other links. The other selected factors are independent of the link being integrated when the axes are fixed. In the remaining forest, integrate the sphere leaves at fixed links: each costs at most two. The full coefficient in the expansion of $\int f H_r/a^{4V}$ has absolute value at most
$$
 2^k[C_d(1+\beta)]^{k-v+c}\|f\|_1 .                                   \tag{2}
$$
In particular only one stiffness factor is paid for each elementary square.

A connected set of $k$ edges admits a traversal of length $2k$ starting at some site, by doubling each edge. There are at most $V\,8^{2k}$ such rooted walks. For each surviving connected component $v\ge4$ and $k\ge4$. Sum (2) over connected sets using $k-v+1\le k-3$. Summing over unordered collections of disjoint components is bounded by exponentiating this positive sum. With a sufficiently large constant $C_d$, if $C_d(1+\beta)t<1$ this gives
$$
 \left|\int f(H_r/a^{4V}-1)\,dU\right|
 \le\|f\|_1\left\{\exp\!\left[
       \frac{C_d^4 V(1+\beta)t^4}{1-C_d(1+\beta)t}
                             \right]-1\right\}.                         \tag{3}
$$
The estimate compares to the original absolute integral of the entire marked polynomial. In particular its relative error in those units tends to zero if $N(1+\beta)^{1/4}t\to0$ on the prescribed family $\beta=4\log N$.

For the singular insertion in (1) there is a direct moment estimate at every one of the original plaquettes. Freezing its other three links takes a translated or inverted Haar fourth link to Haar plaquette holonomy. The Haar probability of $\sqrt{1-q_p^2}<u$ is at most $C u^3$ for $0<u\le1$, by the radial density. Combining this with the preceding supremum of the marked density and integrating the resulting tail gives
$$
 \int |f|(1-q_p^2)^{-p'}\,dU\le
 C_{d,p'}(1+\beta)^{p'}\|f\|_1,\qquad 0\le p'<3/2.                   \tag{4}
$$
For instance split at $u=(1+s)^{-1/2}$ in the one-link layer-cake integral. The endpoint $p'=3/2$ already diverges for the constant polynomial at finite stiffness. Equation (1) gives an actual signed Ward insertion at the physical running coupling. Its mixed current covariance and the sign of the unperturbed determinant still require an estimate.

## A strict lower bound in the original signed temporal marginal

For **each temporal plaquette** $p$ and every $m>-1$, with the full original signed normalization,
$$
 \frac{1}{Z_m}\int p_m e^{-\beta E}
       \left[\frac{1}{2(1-q_p^2)}-1\right]dU
 \ \ge\ \frac{\beta I_0(\beta)}{2 I_1(\beta)}-1
 =\frac{\beta I_2(\beta)}{2 I_1(\beta)}>0 .                            \tag{5}
$$
Here $I_j(\beta)=\pi^{-1}\int_0^\pi e^{\beta\cos v}\cos(jv)\,dv$ is the modified Bessel function of integer order. In particular the right side exceeds $2\log N-1$ on the physical family. Confine the cap factors to the two bond directions $0,i$ for any one spatial direction $i$, over the whole lattice. In (1) use the scalar $a^{2V}$ for the $2V$ selected links. Its first response in the original signed vacuum is the sum of the insertions on exactly $V$ temporal faces, hence is at least $V\beta I_2(\beta)/(2I_1(\beta))$ in vacuum units.

To prove (5), keeping one temporal face replaces its one spatial-link kinetic convolution with Wilson kernel $e^{-\beta(1-\cos v)}$ by the same convolution times $1/(2\sin^2 v)$. Both are central integrable kernels. In spin $\ell$ put $n=2\ell+1$. The character is $\sin(nv)/\sin v$ and the common dimension divisor cancels in the eigenvalue ratio. For the original convolution the character integral without $e^{-\beta}$ equals $I_{n-1}-I_{n+1}=2n I_n/\beta$, by integration by parts. For the inserted convolution the radial $2\sin^2 v$ cancels, and expanding the character in its $n$ circle frequencies gives the exact ratio
$$
 R_n=\frac{\beta}{2n I_n(\beta)}
       \sum_{\substack{0\le j<n\\\mathrm{character\ frequencies}}}
                 I_{|n-1-2j|}(\beta).
$$
The sequence $I_n$ decreases strictly: $I_0>I_1$ by the defining angle integral, and $I_j^2>I_{j-1}I_{j+1}$ for $j\ge1$. For the latter inequality expand $I_j(2x)=\sum_{k\ge0}x^{2k+j}/[k!(k+j)!]$ by multiplying the two exponential series on the unit circle. In the coefficient of $x^{2k+2j}$ the ratio of the outer product to the square is $(k+j)/(k+j+1)$: the binomial convolution gives $\binom{2k+2j}{k+j+1}$ or $\binom{2k+2j}{k+j}$ with the same divisor $k!(k+2j)!$. Thus every summand in $R_n$ is at least $I_{n-1}$, and $I_{n-1}/I_n\ge I_0/I_1$. The smallest ratio is $R_1=\beta I_0/(2I_1)$, attained by the trivial link spin. This is sharp as a one-link operator comparison.

Tensor with the other positive kinetic convolutions, sandwich with the same positive spatial Wilson–Fock density, and restrict to the original joint gauge-invariant space. The modified transfer on this one time step dominates $R_1$ times the physical transfer. Taking its trace against the positive remaining $N-1$ steps preserves the inequality. The $L^1$ class kernel defines bounded convolution; the original path integral with that insertion is absolutely convergent by (4) at fixed cutoff. One can approximate the radial kernel in $L^1$ by bounded central kernels before using the single-step trace identity. This proves (5) with the antiperiodic seam and original oriented Pfaffian. The same operator order holds against any positive trace-class reading acting at this cut. General mixed supercurrent readings can have either sign, as can a difference of two such positive trace readings.

## Cutoff limit of the original signed response

For the full six-orientation insertion in (1), in original vacuum units, the following bound is uniform over all sequences of bare masses $|m|\le1/2592$:
$$
 \liminf_{\substack{N\to\infty\\3\mid N}}
 \frac{1}{6V\beta Z_m}\int p_m e^{-\beta E}
   \sum_{p\;\mathrm{plaquettes}}\left[\frac{1}{2(1-q_p^2)}-1\right]dU
 \ \ge\ 1.                                                           \tag{6}
$$
The limit equals one throughout $-b_0/\beta\le m\le1/2592$ inside the bare cap, for each fixed $0<b_0<77/100$. The lower bound holds separately for each fixed plaquette orientation and site after removing the face count.

For a spatial face the equal-time gauge marginal is positive: a nonnegative spatial multiplier is a positive operator in the original thermal trace. With $v_p$ the imaginary quaternion vector, $(1-q_p^2)=|v_p|^2$ exactly. The [physical Maxwell law, equation (3)][maxwell] gives $\sqrt\beta v_p$ converging to a three-colour Gaussian with covariance $I/2$. Thus $X=\beta |v_p|^2$ tends in law to the density $2\sqrt x e^{-x}/\sqrt\pi$ on $x>0$. Use the bounded continuous truncations of $1/(2X)$ and then increase their bound. Their limiting expectation is $\Gamma(1/2)/(2\Gamma(3/2))=1$. Even at fixed cutoff this spatial response is at least $-1/2$ before division by $\beta$, by the equal-time positivity. Together with (5) this makes the full six-orientation vacuum coefficient strictly positive at every admitted cutoff, also at $m=-1/2$.

For a temporal face, resolve the positive kinetic state into the link-spin projectors at that cut: the marked convolution is the original one times $R_n$ on the $n$-dimensional representation. Equivalently use the kinetic-centred transfer with the square root of the original convolution on either side of the spatial density. The insertion reads the mean of $R_n$ in its positive electric-label law. This follows first for finite spin truncations and then by increasing the positive spectral sum to the one-face trace. In the same [Maxwell theorem][maxwell], $X=n^2/\beta$ converges to the same density $2\sqrt x e^{-x}/\sqrt\pi$ throughout the cap. On every compact interval of $X$,
$$
 \frac{R_n}{\beta}
   -\frac12\int_0^1 e^{X(1-u^2)/2}\,du\longrightarrow0
$$
uniformly. In the angle integral for $I_j/I_0$, rescale the angle by $\sqrt\beta$. The rescaled exponential density converges in $L^1$ to the Gaussian density by the quadratic cosine bound, hence its cosine transforms converge uniformly in frequency. On $j/\sqrt\beta$ bounded the limiting factor is $e^{-j^2/(2\beta)}$, bounded away from zero. The character sum uses the $n$ midpoint nodes on $[-1,1]$. Its error in the displayed integral is at most $C_L X/n$ for $X\le L$, which tends to zero even when $n$ stays bounded. The ratio $R_n$ is positive. Truncate to compact $X$, take the limit and then remove the truncation. The resulting lower bound is
$$
 \frac12\int_0^1\left(\frac{1+u^2}{2}\right)^{-3/2}du
 =\sqrt2\left[\frac{u}{\sqrt{1+u^2}}\right]_{0}^{1}=1.
$$

For nonnegative mass the full Pfaffian is nonnegative. Consequently the bound (4) at $p'=5/4$ gives uniform integrability of $1/[2\beta(1-q_p^2)]$ in its original normalized probability. On a temporal face the single-coordinate transform in [equation (3)][maxwell] converges to $(1-u/2)^{-3/2}$ on an open positive interval. A slightly larger allowed positive argument bounds the exponential tail and passes the transform to every weak subsequential limit. Hence $Y=\beta(1-q_p)$ converges to the gamma law of shape $3/2$ and rate two. Since $1/[2\beta(1-q_p^2)]=1/[2Y(2-Y/\beta)]$, its limiting mean is $\mathbb E[1/(4Y)]=1$. Uniform integrability gives equality for the spatial faces as well. This calculation concerns the singular gauge insertion in the original vacuum; the two independent marked current rows still require their own signed comparison.

For the negative part of the stated angular interval use the original normalized absolute-Pfaffian measure. Its [full spacetime curvature law][abs] gives the same weak Gaussian limit in every orientation, and (4) gives the uniform $5/4$ moment of $1/[2\beta(1-q_p^2)]$. For such negative masses one always has $m_N\to0$. Its absolute-law mean therefore tends to one. Put $L=Z_{\rm abs}/Z_m$. The [all-period signed comparison][clip] gives $1\le L\le1+C_{b_0}e^{-c_{b_0}\beta^2}$. The probability of a negative Pfaffian in the absolute law is $(1-1/L)/2$. For any one-face reading $A=1/[2\beta(1-q_p^2)]$,
$$
 |\langle A\rangle_m-\mathbb E_{\rm abs}A|
 \le (L-1)\mathbb E_{\rm abs}A
       +2L\|A\|_{5/4,{\rm abs}}[(1-1/L)/2]^{1/5}.
$$
This proves equality in (6) also on the negative angular interval. The fixed negative endpoint eventually lies outside it.

[Exact replay](check_ward_full_haar_plaquette_response.py) tests the minimal cycles, the face probability density against Haar moments, and fourth-order cancellation on compact character observables. Distinct internal OpenAI Codex reviewer `scope_review` checked the complementary-cap identity, the cycle limit in total variation, the conditional exponent and the component count.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/73bbbb4b
[cap]: ward_signed_axis_insertion.md
[conditional]: ../rg/WARD_LOCAL_COFACTOR_ACTION_FLUCTUATIONS.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L165-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77

[maxwell]: endpoint_maxwell_ward.md

[abs]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
[clip]: all_period_clipped_normalization.md
