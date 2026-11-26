# Exterior-saturated Wilson minors on the funded October gauge slots

Use the original thermal Wilson–Majorana Berezin orientation and the funded pure October run at input `89883eb680349cbf972797cf2f17c6028613005b`. All minors below are fixed-field coefficients, with the normalized top coefficient equal to one. Their bounds are uniform in the gauge configuration, including zeros of the full Pfaffian.

**What the actual calendar pays.** At level $m$ write $x$ for the calendar's $\widehat\beta_m$, $L$ for its outgoing block length, and $p$ for its budget. Put $K=p.\mathrm{order}$ and $P=p.\mathrm{power}$. Its threshold and cover radius are
$$
t=p.\mathrm{threshold}=x^{-1/2}\exp((\log\log x)^2),
\qquad B=p.B=\lceil(\log x)^2\rceil.
$$
In particular $K\ge6$ and $P\ge2$. The time step uses $y=x+G.\mathrm{slopeConstant}\log L$. The retained receipt `Funded.silk` is `FrameAccord`. Take its field grade zero and the true pair of adjacent stage labels, using `R.alloy.B.valid.pays m` and `step_paid` exactly as in the source's application of this receipt. The stage is the actual budget stage by `params_eq`, and $L$ is its actual block by `block_eq`. In the resulting inequality `modest`, the factor `Graces.host` is at least one, `coinFee` is positive, and the reciprocal goal is $y^{-Q.\mathrm{rate}}\ge1$ since $y>1$ and $Q.\mathrm{rate}<0$. Here $Q$ is the target of that step. The remaining factor is twice `Mercury.volt`. Expanding both factors of this last price gives the exact bound
$$
2[4(2B+1)]^{PK}\,2^{PK}(PK)!\exp(1/2)\le y .
\tag{1}
$$
The submitted `Funded.paced.grade` bounds $L\le\log x$. Consequently $1\le y/x\le 1+G.\mathrm{slopeConstant}\,\log\log(x)/x$ at all sufficiently large levels. Along this calendar $x\to\infty$. [Actual funding](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/R2I/Campaign/Accepted.lean#L60-L73) · [Frame price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Log/Silken.lean#L22-L35) · [Paid stage substitution](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Log/VelourL.lean#L33-L43) · [Ordered derivative price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mercury/Assure.lean#L23-L24) · [Factorial](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/ABSOLUTE_SUMS/Reserves.lean#L25-L29) · [Reanchoring price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Hem.lean#L89) · [Block bound](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG17/Feather.lean#L21-L22)

Taking logarithms gives
$$
  PK\le\frac{\log y}{\log[4(2B+1)]},\qquad
  \lim_{m\to\infty}\frac{PK}{\log x}=0 .
$$
For every fixed radius $d\ge0$ this implies
$$
\lim_{m\to\infty}\frac{\log [K t(1+d)^P]}{\log x}=-\tfrac12 .
\tag{2}
$$
For all $0\le d\le B$ simultaneously,
$$
 (1+d)^P\le y^{1/K}\le (2x)^{1/6},\qquad
 K\le\frac{\log(2x)}{\log 4}
$$
eventually. Thus, for each $0<\epsilon<1/3$, on every such radius and every integer word length $1\le h\le x^{1/3-\epsilon}$,
$$
 K h t(1+d)^P
 \le\frac{2^{1/6}\log(2x)}{\log 4}\exp((\log\log x)^2)\,x^{-\epsilon}
 \longrightarrow0 .
\tag{3}
$$

**Fixed-field cofactor derivatives.** Saturating the twelve variables at every site outside a set $S$ leaves precisely the Gaussian on its principal skew block. Expansion with any further fixed coordinate marks gives the oriented principal Pfaffian on the remaining even number of coordinates, multiplied by the normalization from the original site charge matrices. Odd complementary dimension gives zero. Saturation removes every hop exiting $S$, and the normalization has no field dependence. On a compact bare-mass interval, expand the finite Pfaffian as a sum over matchings and expand its matrix entries as sums of scalar constants times adjoint link entries. Use the sum of the absolute scalar weights as majorant, with their suprema on that mass interval if desired. Each term has at most $q=6|S|$ adjoint factors. The coefficient for a specified set of marks retains its Berezin ordering and source factorials. [Original orientation and full outside-site extraction](saturated_wilson_contours.md)

Let $d$ bound the October separation from the anchor of every stored link's starting site. Each admissible direction has color norm at most $t(1+d)^P$ there. In the defining $SU(2)$ representation the skew generator has eigenvalues $\pm i\|A\|$, since its Frobenius norm is $\sqrt2\|A\|$. In spin $s$ the largest infinitesimal weight in absolute value is $2s\|A\|$. For inverse links differentiation inserts the negative generator on the other side. In an ordered list of $j$ left derivatives each differentiation chooses one of the existing group factors to receive its generator. The inserted constant generators are never differentiated. Thus there are at most $q^j$ choices for a word with $q$ factors, including repeated marks at a bond. In the adjoint representation the bound relative to the Pfaffian majorant for every $j\le K$ is
$$
 [2q t(1+d)^P]^j .
$$
In particular the same majorant pays the original supremum over all lists once the bracket is at most one. Even the sum of the individual order suprema relative to this majorant is bounded by $1/(1-2qt(1+d)^P)$ when the bracket is below one. If $S$ lies in the anchor box of radius $d+1$, the periodic max-distance gives $q\le6(2d+3)^4$. For $d\le B$ this last derivative overhead converges uniformly to one by (3). The scalar majorant itself depends on $S$. Gauge-invariant contractions give scalar October representatives. Uncontracted color-coordinate minors obey the numerical derivative estimates with their external labels. [October ordered directions and supremum](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L113-L169) · [Normalized color generators](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Colors.lean#L91-L94) · [Periodic max-distance](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Site.lean#L77-L87)

**Centered scalar loop coefficients.** For any induced rectangular contour or full straight winding line occurring in the [exact source calculation](saturated_wilson_contours.md), let $h$ be its length. The centered fifth site-mass coefficient equals $2c\chi_1(U_C)$, where $c$ is the original signed contour factor. The fourth coefficient with its constant and spin-one parts removed yields $c^2\chi_2(U_C)$. Write $a_s$ for the corresponding coefficient $2c$ or $c^2$. Differentiating the trace of the ordered length-$h$ unitary word gives
$$
 |D_{A_j}\cdots D_{A_1}(a_s\chi_s(U_C))|
 \le |a_s|(2s+1)[2s h t(1+d)^P]^j .
$$
Consequently for all actual contours satisfying (3) the full original ordered-slot supremum is exactly $|a_s|(2s+1)$ at sufficiently large cutoff, uniformly in the contour. The upper bound follows for every configuration. Equality at order zero holds at the identity configuration, which is healthy on every support. The sum of the suprema at orders $1$ through $K$ tends uniformly to zero relative to $|a_s|(2s+1)$. These estimates concern the fixed-field exterior-saturated sectors on the selected run. Admission of the full interacting fermion activity also requires the physical source hierarchy, accumulation over supports, and the nonlinear RG step.

For multiplication against an existing slot function whose order-$0$ through order-$K$ derivatives are all bounded by $w$, Leibniz' rule retains the relative order within both derivative sublists. At order $k\le K$ the sum of the resulting bounds is $w(1+u)^k$ times the scalar majorant, with $u=2qt(1+d)^P$ for a cofactor or $u=2s h t(1+d)^P$ for a character. In both growing families (3) gives $Ku\to0$ uniformly. Hence $1\le(1+u)^K\le\exp(Ku)\to1$. This proves that the multiplier costs converge to their undifferentiated majorants in the actual product bound as well.

**Larger spatial supports from the factorial.** Set $v=\log x$, $u=\log v$ and $n=PK$. Since $\log n!\ge\int_1^n\log z\,dz=n\log n-n+1$, (1) implies
$$
 n\,[\log(8(2B+1))+\log n-1]\le\log y .
$$
If $n\le v/u^2$ then $nu/v\le1/u$. Otherwise $\log n\ge u-2\log u$, while $B\ge v^2$ gives $\log(8(2B+1))\ge2u$. As $\log y/v\to1$,
$$
 \limsup_{m\to\infty}\frac{PK\log\log x}{\log x}\le\frac13,\qquad
 \limsup_{m\to\infty}\frac{P\log\log x}{\log x}\le\frac1{18}.
$$
Thus on every radius $d\le(\log x)^a$ with fixed $0<a<9$, all actual simple contours within the radius and all above principal minors with sites in the radius enlarged by one obey
$$
 \limsup_{m\to\infty}\frac{\log[K(1+q+h)t(1+d)^P]}{\log x}
 \le-\frac12+\frac{a}{18}<0 .
$$
Indeed $q,h\le6(2d+3)^4$ and $\log K/\log x\to0$. At the same time, $\log(1+d)\le a\log\log x+\log2$. Hence the full ordered-derivative multiplication overhead tends uniformly to one on these larger spatial supports. Any separate charge for adding sites to an existing activity support must still be paid.

**The elementary plaquette after the Wilson subtraction.** Write $H$ for its fundamental holonomy and $p_H=1-\operatorname{tr}_{\mathbf2}(H)/2$ for the exact Wilson defect. For the face one has $a_1=1/2$ and $a_2=1/16$ in the preceding source coefficients. Writing $\operatorname{tr}_{\mathbf2}(H)/2=\cos\theta$ in the two character polynomials gives
$$
\begin{aligned}
 a_1\chi_1(H)&=a_1[3-8p_H+4p_H^2],\\
 a_2\chi_2(H)&=a_2[5-40p_H+84p_H^2-64p_H^3+16p_H^4].
\end{aligned}
\tag{4}
$$
Thus the constant terms are $3/2,5/16$ and the coefficients of the original Wilson defect are $-4,-5/2$ respectively. These are identities for the insertions; a sign chosen for perturbing an action multiplies the entire insertion. The two remaining polynomials in (4) vanish with all derivatives through degree three at the identity configuration.

Use the original anchor at the face corner, or any fixed-offset anchor for which every stored starting site is within fixed separation $d$. Include both endpoints of each link in the support. On the healthy domain the fundamental chord of $H$ is at most $t$, since the support contains a face vertex. The two singular values of $H-I$ are equal and its operator norm equals that chord. Thus $0\le p_H\le t^2/2$. Put $v=4t(1+d)^P$. Differentiating the four-link product once yields $TH$, where $T$ is a sum of four conjugated traceless skew generators and $\|T\|_{\rm op}\le v$. Hence
$$
 |D_A p_H|=\tfrac12|\operatorname{tr}(T(H-I))|\le vt .
$$
At order $j\ge2$ the ordered-product bound gives $|D_{A_j}\cdots D_{A_1}p_H|\le v^j$. For every $j$ and integer $s\ge1$ these estimates imply
$$
 |D_{A_j}\cdots D_{A_1}p_H^s|\le (sv)^j t^{(2s-j)_+},
 \qquad (2s-j)_+=\max(2s-j,0).
\tag{5}
$$
Indeed each of the $s^j$ choices sends an ordered sublist to each factor. If their lengths are $j_i$, the sum of the positive parts of $2-j_i$ is at least $(2s-j)_+$. The original threshold obeys $t\le1$, including at healthy-field equality. When $1\le s\le4$ and $4v\le1$, the supremum in (5) over $j\le K$ is at most $(sv)^{2s}$. Thus the numerical bounds for the two residuals are $4|a_1|(2v)^4$ and $|a_2|[84(2v)^4+64(3v)^6+16(4v)^8]$.

More generally, multiply by an existing same-support slot whose order-$0$ through order-$K$ bounds are all $w$. Setting $z=sKv$, Leibniz and (5) bound the derivatives of this product divided by $w$ by
$$
 \sum_{l=0}^{K}\frac{z^l}{l!}t^{(2s-l)_+}
 \le (e+e^z)z^{2s}.
$$
For $l\le2s$, use $t\le z$. For $l>2s$, use $l!\ge(l-2s)!$. Consequently, at every fixed collar radius $d$ the ordered residual jet bound, including multiplication by a previously bounded slot, is at most $C_\eta x^{-2+\eta}$ times its undifferentiated majorant for every $\eta>0$. This follows from (2) with $d$ fixed. A scalar amplitude of modulus $A$ multiplies each displayed price by $A$. [Healthy domains and ordered directions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Masks.lean#L33-L51) · [Chord and price identity](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L115-L126)

**The booked allowance and its collar.** For a face at each corner with its six orientations, each fixed-radius support around its own anchor fits in one connected radius-$B$ ball eventually. The `Quotes.early` sum has exponent $100+3$, giving a factor at most $6e^{103}$ at an anchor for this listing. For the source's particular expansion `expand` a unit-cover support instead has cover number at most $1+81$ when $B\ge2$. Even the price with exponent $103$ on these expanded supports costs at most $6e^{103\cdot82}$, independently of cutoff. The numerical derivative estimate above still uses the actual four stored links and their original anchor. In a pre-existing regular listing only slots that contain the full support of the multiplier retain their original support charge. [Early and expanded prices](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Quotes.lean#L19-L54) · [Funded support exponent](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/R2I/Campaign/Accepted.lean#L63-L73)

The funded run also gives a lower bound on the conversion credit in the *actual* regular forecast. Follow `R.kit.pledging.conducts.hearing.early` at its pair of adjacent stage labels $j,i$. The associated quote $E$ satisfies $1\le E$ by `Earlier.agrees` and `Quotation.nonneg`. Its `Earlier.pre` gives $8E\le\mathrm{Time.credit}(G,\mathrm{stage}_m)\,\mathrm{floorL}(j)$. The selected rolls satisfy $\mathrm{floorL}(j)\le L$ by `large.need`. Hence on the original run,
$$
 \frac8{\log x}\le\frac8L\le\mathrm{Time.credit}(G,\mathrm{stage}_m),
 \qquad
 \mathrm{forecastE}_m=\mathrm{Time.credit}(G,\mathrm{stage}_m)x^{-11/10}.
\tag{6}
$$
For either residual in (4), the ratio of its complete anchored price to this actual forecast is at most $C_\eta A (\log x) x^{-9/10+\eta}$ for any $\eta>0$, uniformly in the period. This ratio tends to zero for bounded amplitudes, and even for $A\le x^{9/10-\epsilon}$ with fixed $\epsilon>0$ on choosing $0<\eta<\epsilon$. In particular it is eventually below every fixed positive fraction of the booked forecast, including the positive amplitude of a chosen funded campaign. This estimate is for the regular price on healthy fields. On an unhealthy face $p_H$ can equal two. A forced-term bound for representing the full unmasked source there would require its own large-field estimate. [Original run pledge](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Roost/Foundry.lean#L26-L50) · [Sheltered and touring receipts](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Roof/Income.lean#L20-L30) · [Hearing](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Venue.lean#L41-L51) · [Earlier receipt](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/V9_JOINT_ENDPOINT_LOAD/Psalm/Madrigal.lean#L38-L42) · [Pre-price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/V9_JOINT_ENDPOINT_LOAD/Heir/Hiring.lean#L41-L46) · [Original credit inequality and the selected block](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Inherited.lean#L20-L39) · [Lower bound on the quote](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/PhysicalNext/V9_JOINT_ENDPOINT_LOAD/Heir/Choirs.lean#L23-L28) · [Forecast](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Opening.lean#L69)

**Integrated cost of the flagged complement.** At the finest cutoff the full outside saturation leaves the fixed-field coefficients (4) against the original pure Wilson weight. Normalize that positive reference by its own Haar partition, equivalently by the fully saturated top source. Write $\beta$ for its actual bare coupling, which obeys $x/2\le\beta\le2x$. For every elementary face,
$$
 \mathbb E_{\beta}\exp(\beta p_H/2)\le2^{3/2}.
$$
Indeed take one temporal plaquette in the pure gauge transfer, lower only its stiffness from $\beta$ to $\beta/2$ and apply the relative electric convolution estimate. The positive slice factor is the pure spatial Wilson weight, and its canonical fermion factor is the identity. The ratio of the two electric eigenvalues divided by its trivial-representation value has norm at most one on the physical gauge space. The trivial-representation ratio including the constant defect term is at most $(\beta/(\beta-\beta/2))^{3/2}$. Cubic symmetry of this pure torus gives every orientation. [Single-plaquette transfer estimate](../wilson/signed_window/temporal_plaquette_transfer.md) · [Original pure bare measure](selected_lattice_curvature.md)

Each vertex is incident on at most $24$ geometric plaquettes. The complement of the original healthy domain for a site support $X$ requires one incident plaquette with $p_H>t^2/2$. Write $M(x)=\exp((\log\log x)^2)$ for the original monitor. Markov's inequality and the union bound give
$$
 \Pr_{\beta}(X\ \mathrm{unhealthy})
 \le24 |X|\,2^{3/2}e^{-\beta t^2/4}
 \le24 |X|\,2^{3/2}e^{-M(x)^2/8}.
\tag{7}
$$
The two residuals in (4), with their original face amplitudes, lie in $[0,8]$ and $[0,5]$ respectively on every field. For the latter, the unscaled polynomial $p^2(84-64p+16p^2)$ has derivative $p[64(p-3/2)^2+24]\ge0$ for $0\le p\le2$, and equals $80$ at two. Consequently the absolute $L^1$ cost on the flagged complement is at most (7) multiplied by $8A$ or $5A$ for external amplitudes bounded by $A$. The same estimate allows a bounded microscopic spectator at the cost of its global supremum. If $|X|$ and $A$ grow at most polynomially in $x$, the ratio to every fixed positive power of the original $\mathrm{forcedAllowance}_m=\exp[-M(x)^{1/5}]$ tends to zero. Indeed $M(x)^2/\log x\to\infty$ and $M(x)^{1/5}/M(x)^2\to0$. This compares an integrated local price with the calendar's numerical forced allowance. Its forced-family norm additionally charges the pointwise supremum for every supported flag inventory. [Original threshold and forced allowance](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L78-L86) · [Forced-family price](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Trays.lean#L35-L41)

Let $Y$ be either residual multiplied by its flagged indicator and its external amplitude. Push $Y$ times this normalized pure measure and the pure reference through the same positive normalized gauge transitions. At each level $j$ their relative density is $\mathbb E_\beta[Y\mid U_j]$. Its $L^1$ norm against the pushed pure marginal is at most $\mathbb E_\beta|Y|$ by conditional Jensen. In the history filtration from coarsest to finest, $\mathbb E_\beta[|Y|\mid U_0,\ldots,U_j]=\mathbb E_\beta[|Y|\mid U_j]$ by the Markov property. The nonnegative martingale maximal inequality therefore yields for every $s>0$,
$$
 \Pr_\beta\left(\max_j|\mathbb E_\beta[Y\mid U_j]|>s\right)
 \le \frac{\mathbb E_\beta |Y|}{s},
$$
with no factor counting the steps. These estimates apply per chosen microscopic support and to typical gauge histories of its pushed pure law. They charge the original finest-scale flag and coefficient throughout. They do not provide a bound uniform in every fixed terminal gauge field or in the sum of every translate on the whole torus. [Original normalized kernels and history filtration](selected_history_comparison.md)

**Simultaneously flagged microscopic sites.** The same pure electric transfer estimate allows distinct temporal plaquettes to be marked simultaneously. Write $\rho=2^{3/2}\exp(-\beta t^2/4)$, which is less than one eventually on this calendar. Among $k$ prescribed distinct plaquettes, some coordinate axis occurs in at least $\lceil k/2\rceil$ of their orientations, since each of the $k$ faces uses two of the four axes. Taking that axis for time in the pure gauge transfer and lowering the stiffness by $\beta/2$ at precisely those plaquettes gives
$$
 \Pr_\beta(\text{all }k\text{ prescribed plaquettes have chord }>t)
 \le \rho^{\lceil k/2\rceil}.
$$
For $r$ prescribed sites to be flagged, choose one incident witnessing face at each site. There are at most $24^r$ choices, each with at least $\lceil r/4\rceil$ distinct faces. With $\alpha=24\rho^{1/8}$ this gives
$$
 \Pr_\beta(X\subseteq\mathrm{flags})\le\alpha^{|X|},\qquad
 \mathbb E_\beta e^{s|Y\cap\mathrm{flags}|}
 \le [1+\alpha(e^s-1)]^{|Y|}\qquad(s\ge0)
$$
for every site set $X$ or $Y$. The second bound follows by expanding the product over $Y$. All these statements use the same original positive bare Wilson integral. [Simultaneous lowered stiffnesses](../wilson/signed_window/temporal_plaquette_transfer.md)

Fix a microscopic site $o$ and sum over connected sets $X$ containing $o$, with adjacency given by positive periodic max-distance at most one. Such sets of cardinality $r$ number at most $80^{2(r-1)}$, since a traversal of a rooted spanning tree has $2(r-1)$ steps and each step has at most $3^4-1=80$ choices. Their original connected cover number is at most $r$, by using the sites of $X$ themselves as the centers. Suppose $F_X$ is a scalar coefficient or a tensor in a fixed finite-cutoff normed space, with $\sup_U\|F_X(U)\|\le A D^{|X|}$, where $A,D\ge0$. For any fixed $1\le p<\infty$ and cover exponent $b\ge0$, Minkowski's inequality gives
$$
 \left\|\sum_{\substack{X\ni o\\ X\ \mathrm{connected}}}
 e^{b\,\mathrm{coverNumber}(B,X)}
 \mathbf 1_{X\subseteq\mathrm{flags}} F_X\right\|_{L^p(\Pr_\beta)}
 \le\frac{A D e^b\alpha^{1/p}}{1-80^2 D e^b\alpha^{1/p}}
$$
whenever the denominator is positive. The bound also holds for the sum of the individual $L^p$ norms. If $A,D$ grow at most polynomially in $x$ while $b,p$ are fixed, its ratio to every fixed power of the original numerical forced allowance tends to zero. Conditional Jensen carries this estimate through any number of the same normalized gauge pushes. For the native `expand` cover price one may multiply the bound by $e^{81b}$. This controls the rooted subfamily whose entire connected microscopic site set is flagged. A physical forced activity may depend on unflagged sites beyond its specified flag inventory, and its supremum on a prescribed coarse field is a separate condition.

The same bound allows unflagged sites in $X$ when at least a fixed fraction $0<\theta\le1$ of its sites must be flagged. Indeed
$$
 \Pr_\beta(|X\cap\mathrm{flags}|\ge\theta |X|)
 \le \binom{|X|}{\lceil\theta |X|\rceil}\alpha^{\lceil\theta |X|\rceil}
 \le (2\alpha^\theta)^{|X|}
$$
eventually, since $\alpha\le1$. Replacing $\alpha$ by $2\alpha^\theta$ in the rooted bound yields the corresponding uniform $L^p$ statement for these activities and their normalized pushes.

Lean checks both the original order-and-power purchase and the lower bound on the forecast credit at every funded stage. [Funded inequalities](OctoberFundedMinorSlots.lean)
