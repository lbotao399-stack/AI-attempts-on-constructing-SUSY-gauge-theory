# Independent review of conditional and integrated October Ward signs

OpenAI Codex, independent review for Li Botao. The [conditional sign calculation](terminal_ward_sign.md) uses a real bounded mark fixed before the final outgoing links are sampled. Its positive finite prior may include the whole previous gauge history. The last kernel then evaluates only the last input configuration. If only that input is retained, the fine mark can first be replaced by its conditional expectation there. No positivity of the signed Ward insertion itself is required.

**Conditional odds.** Conditional on one shared choice of the tags, the outgoing link noises are independent and their Haar normalizers cancel in the likelihood ratio at $V,W$. The one-link exponential is $\exp(z\langle V_e,Q_e\rangle)$ times the same positive scalar. Thus the absolute logarithm of the product ratio is at most $d=|z|\sum_e\|V_e-W_e\|$. The positive mixture uses identical weights at the two outputs, even when the predictions on different edges are correlated. The branch law gives tag weights summing to one, so the actual kernel density $K(U,V)$ is strictly positive on every output. Finite compact link spaces also give upper and lower constants at each finite stiffness. The Bayes integral defines the claimed conditional means at every specified output, including singleton configurations of zero Haar probability. [Original tagged noise](OctoberMarkedNoiseLaw.lean) · [Tag law](OctoberMarkedTagLaw.lean)

More precisely let $a\le K(U,V)/K(U,W)\le b$ on the support of the incoming prior $\pi$, with $0<a\le b$. The conditional odds are the ratio of the two integrals of $(1+H)K$ and $(1-H)K$. Their odds at $V$ divided by their odds at $W$ is a quotient of two averages of the same likelihood ratio, with positive weights. It belongs to $[a/b,b/a]$. The displacement of $\operatorname{arctanh}h$ is at most $\tfrac12\log(b/a)\le d$, and maximizing the corresponding difference of two hyperbolic tangents gives $2\tanh(d/2)$. When either weight vanishes, strict positivity implies $H$ equals one of $\pm1$ almost surely and the conditional mean everywhere is that constant. When $z=0$ every row is the uniform law. For $d>0$ the sharp example assigns opposed signs to two free tagged predictions aligned and antialigned with every changed chord, selecting prior odds to put the posterior means at $\mp\tanh(d/2)$. The attained constants apply to the unrestricted comparison family. A fixed physical Ward mark, incoming envelope and contractible October prediction need not attain them.

**Independent replicas and physical normalization.** At each mass the [bounded signed marks](../wilson/ward_ensemble/bounded_ward.md) give each determinant as the expectation of a difference of two products on two independent fields, times its known positive normalization when converted back to the undivided determinant. Its half lies in $[-1,1]$. The two independent outgoing kernels multiply, so add their chord costs and use their product positive marginal on integration. Conditioning at the same *specified* terminal value in both independent replicas is legitimate. An average of such conditional values over a single random terminal field would give a different integral. A sign at one mass also needs the physical nonvanishing fitting determinant and an opposite-mass sign to certify a Ward crossing.

**An integrated certificate.** For a tested outgoing observation $w$ let $a\le K_w(U)\le b$ on the prior support, using its likelihood after all unobserved outgoing links have been integrated. For a real mark $H$, write $h_w=\mathbb E(H\mid w)$ and $s_w=\mathbb E(|H|\mid w)$. If $s_w=0$, then $H=0$ almost surely. Otherwise compare the positive and negative parts using the prior $|H|\,d\pi$ and mark $\operatorname{sgn}H$. The conditional odds are $(s_w+h_w)/(s_w-h_w)$. Consequently
$$
 h_w>\frac{b-a}{b+a}\,s_w\quad\Longrightarrow\quad\int H\,d\pi>0.
$$
The criterion with $-h_w$ proves a negative integral. It uses the conditional average sign and therefore remains informative for marks whose absolute values are small. An upper bound on $s_w$ and a lower bound on $h_w$ suffice. For the full raw $r$-link observation one may take $b/a=e^{2r|z|}$. A finite set of certified conditional margins gives another certificate by integrating the largest of their propagated lower bounds against the actual positive marginal. Positive margin $\varepsilon$ on a set of marginal mass $q$ and the default lower $-1$ suffice if $q\varepsilon>1-q$. Merely changing or optimizing outgoing links without such measured bounds does not determine an integrated sign.

A volume-independent option uses one simple loop of distinct unoriented edges in each terminal replica. Shared tags may still be correlated within each replica. Conditional on their full prediction, centrality and inversion symmetry give a translated $l$-fold one-link convolution for the holonomy of an $l$-edge loop. The adjoint version observes the holonomy in $SO(3)$, folding the two $SU(2)$ lifts, and the same likelihood bounds hold for gauge-invariant conjugacy-class bins or for any other nonnegative test integrated against this loop law. All other outgoing links are integrated. For $p=1$ or $2$ independently conditioned replicas, the same threshold formula uses $(b^p-a^p)/(b^p+a^p)$ from the one-loop extrema. The integrated normalization remains the product of independent terminal marginals. [Loop law and character coefficients](local_noise_information.md) · [Radial monotonicity](binary_loop_variance.md)

For the measured stiffness $z=183/50$ and four distinct loop edges, put $c_d=(I_d(z)/I_1(z))^4$ for representation dimension $d$, with $I_d$ the modified Bessel function. The one-loop maximum is $b=1+\sum_{d\ge2}d^2c_d$. For the fundamental minimum at the antipode replace the summands by $(-1)^{d-1}d^2c_d$. For the adjoint maximum retain only odd $d\ge3$, and at the minimum, an orthogonal unit quaternion, the corresponding summands are $(-1)^{(d-1)/2}dc_d$. These are extrema of the translated reference densities and universal upper and lower bounds after the actual tag mixture. Using the existing [rational Bessel intervals](check_link_overlap.py) through dimension 14, the remaining absolute tail is at most the dimension-15 upper term divided by $1-(16/15)^2(z/32)^4$. The resulting strict intervals for the conditional average-sign threshold are
$$
\begin{array}{c|cc}
 &p=1&p=2\\ \hline
 SU(2)&(590114,590115)/10^6 &(875387,875388)/10^6\\
 SO(3)&(53944,53945)/10^6 &(107575,107576)/10^6 .
\end{array}
$$
The four rational enclosures were independently replayed locally. In particular, at two adjoint plaquette holonomies an observed conditional half-determinant whose positive mean exceeds $107576/10^6$ times its conditional mean absolute value would certify positivity at that mass. This test requires an actual certified conditional estimate for the physical mark. No such input is part of the projective comparison.

**Plaquette class quadrature, (4)–(5).** Integrating the dimension-$k$ representation matrix over the Haar conjugates of a fixed angle gives its character divided by $k$ times the identity, by Schur's lemma and the trace. The $k$ in the central density cancels before taking any prior average. Thus (4) applies even to a prior that breaks conjugation symmetry. Pushing forward to $|\cos\theta|$ averages the two signed-angle *likelihoods* with equal weights before posterior normalization. The sine orthogonality in (5) gives sign $-1$ for $k=2n+1$ and $+1$ for $k=2n+3$. Its $k=1$ case gives total node weight one. Folding adds the two node weights at reflected angles. For odd $n$ the middle angle $\pi/2$ occurs once and has weight $2/(n+1)$. For $n=2$ the single folded class is $1/2$, where $\chi_3=0$ and the first surviving nonconstant dimension is five.

For two independent fields use the tensor-product weights. If $w_i,w_j$ are folded node weights and $p_{ij}$ is the positive marginal density of their pair, the exact test is
$$
 \sum_{\substack{i,j\\\mathrm{folded\ node\ pairs}}} w_iw_j p_{ij}\,\mathbb E(H\mid i,j)
 >
 \frac{2u}{1+u^2}
 \sum_{\substack{i,j\\\mathrm{folded\ node\ pairs}}} w_iw_j p_{ij}\,\mathbb E(|H|\mid i,j).
$$
Indeed the product of the averaged one-field likelihoods lies between $(1-u)^2$ and $(1+u)^2$. Checking the same inequality at every pair suffices. The aggregate inequality permits individual pairs of either sign. A favorable selected pair alone, or the diagonal pairs with several nodes, cannot use this product-likelihood argument. At equality with the threshold derived from the likelihood bounds, (3) gives a nonstrict sign. Equality with a *strict upper bound* on that threshold is enough for a strict sign if the absolute integral is positive. Zero absolute integral forces $H=0$ prior-almost-surely.

An independent run of the [exact checker](check_ward_class_quadrature.py) for $z=183/50$ and four distinct loop links gave, in order $n=2,3,4$,
$$
 \frac{2780}{10^8}<\frac{2u}{1+u^2}<\frac{2781}{10^8},\qquad
 \frac{9414}{10^{13}}<\frac{2u}{1+u^2}<\frac{9415}{10^{13}},\qquad
 \frac{4123}{10^{18}}<\frac{2u}{1+u^2}<\frac{4124}{10^{18}} .
$$
The omitted positive Bessel tail is majorized over all higher dimensions, including unused residues. These intervals enclose the sufficient threshold obtained from (5).

**Fixed terminal depth, (6)–(7).** In the submitted history a transition into level $m$ uses its input-level inverse coupling at $m+1$. For every cutoff depth admitting this transition, the selected band at $m+1$ puts that coupling between one half and twice the reference value at $m+1$. The kernel penalty belongs to the fixed calendar. Thus $z$ stays in a fixed bounded interval as the *finest* depth increases. The variable $N$ in (6) is the number of finest lattice sites along one axis, not the depth. Its logarithm is the scale plus the logarithm of the fixed physical period. Hence the fine bare stiffness satisfies $\beta/\log N\to11/(3\pi^2)$. [Selected history, definitions of Conv, Transfer and Selected](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean) · [Fixed-period running by side](PhysicalScale.lean)

At $z>0$, the product of the Bessel ratio bounds from dimension one through $k-1$ is $(z/2)^{k-1}/k!$. Uniformly on bounded $z$, $k!\ge(k/\mathrm e)^k$ makes that ratio at most $k^{-k/2}$ at all sufficiently large $k$. At $z=0$ the normalized Haar noise has exactly vanishing nonconstant coefficients. For a four-bond plaquette the sum in (5) is therefore bounded for large $n$ by
$$
 \sum_{\substack{k\ge2n+1\\\mathrm{irreps}}} k^{1-2k}
 \le \frac{(2n+1)^{1-2(2n+1)}}{1-(2n+1)^{-2}}
 \le e^{-n\log n}.
$$
The one-field quadrature error is at most $u\mathbb E|Y|$. Independence bounds the two-field error by $(2u+u^2)\mathbb E|Y|$, for the undivided signed difference itself.

The absolute-insertion theorem assumes bounded $b_N$, fixed $p\ge1$, at most $\beta^q$ preselected times for a fixed $q\ge0$, and a time band $aN\le t\le bN$ with $0<a<b<1/2$. The choices of $b_N$ and the times are independent of $x$. Its lower bound keeps the signed denominator in (7) nonzero at almost every fixed displacement on every sufficiently fine funded mesh, simultaneously for the selected times and three polynomials. With $V=N^4$ and $n=\lceil V\beta^{-3/2}\rceil$,
$$
 \frac{n}{V\beta^{-3/2}}\longrightarrow1,\qquad
 \frac{\log n}{\beta}\longrightarrow\frac{12\pi^2}{11},\qquad
 \frac{n\log n}{V\beta^{-2/3}(1+\log\beta)^6}
 =
 \frac{n}{V\beta^{-3/2}}\frac{\log n}{\beta}
 \frac{\beta^{1/6}}{(1+\log\beta)^6}\longrightarrow\infty .
$$
For sufficiently large $N$ this absorbs both the exponent in (6) and the factor three from $2u+u^2\le3e^{-n\log n}$. It proves (7) with $n/V\to0$. Only signed determinant integrals factor into sums of products of one-field integrals. The absolute value of their difference is kept under the product-field expectation in (6). These estimates preserve any of the three signs under quadrature at such a displacement. Identifying the sign of the physical integral or locating a numerator crossing requires additional information. [Signed-integral theorem](../wilson/averaged_gap/funded_ward_rooted_pressure.md) · [Physical time band](../wilson/averaged_gap/funded_ward_times.md)
