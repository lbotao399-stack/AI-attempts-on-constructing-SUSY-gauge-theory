# The one-history sign test and the size of its gauge normalization

Wilson–Majorana B08, [Issue 107][issue], human operator Li Botao, OpenAI Codex. The input is [3fd3db8b][parent]. The November massive-QCD definition `YM.Massive.Calibration.Transported` requires the marked density at the cutoff and its calibrated reading. The chiral SU(5) lemma `paid` uses the partition of that same density. We use those prescriptions for the [original two-row Ward condition][ward], with its one adjoint Majorana field, full spatial sink, two centered time derivatives, antiperiodic temporal spin seam and two independently integrated histories. [Massive calibration][qcd] · [Chiral marked reading][chiral]

## The three sums in one-history moments

Let $V=N^4$, $3\mid N$, $N\ge36$, and let $w(q)=e^{-\beta(1-q)}$ be the Wilson weight of a plaquette of fundamental half-trace $q$. For a positive polynomial replacement of the plaquette weight let $M(Y)$ denote the one-history Haar integral of $Y$ times the product of those weights. The expectation $\mathbb E_d Y=M(Y)/M(1)$ uses a positive pure gauge measure. Here $\tau_i,s_i,c_i$ denote the original **undivided cofactor integrands** in the two physical spin projections $i=1,2$ of the mixing derivative, supercurrent derivative and full source respectively. They are real even at singular Wilson matrices by the [pointwise polynomial identity][reality]. At each history the numerator matrix $X$ has columns $\tau,s$ and the Ward denominator matrix has columns $c,\tau$ in that order.

For the numerator take the bare two-history reading $F(U,U')=\tau_1(U)s_2(U')-\tau_2(U)s_1(U')$. Independence gives the three sums of the [running-stiffness test][cubature] in the following form:
$$
\begin{aligned}
 I_d(1)&=M(1)^2,\\
 I_d(F)&=M(\tau_1)M(s_2)-M(\tau_2)M(s_1),\\
 I_d(F^2)&=M(\tau_1^2)M(s_2^2)+M(\tau_2^2)M(s_1^2)
                 -2M(\tau_1\tau_2)M(s_1s_2).
\end{aligned}
$$
The sign can also be tested using the **same** positive change of gauge weight for all four entries. Put $A=\mathbb E_d X$. Scale the true one-history gauge weight divided by its polynomial counterpart by a constant so that the resulting multiplier $r$ lies in $[1,b]$. The true pure-gauge-normalized matrix is $\mathbb E_d(rX)/\mathbb E_d r$. Its determinant times the square of the true pure gauge partition is the original undivided numerator. Every entry of $X$ retains its signed fermion cofactor.

For a real two-component spin-column combination $v$ write $w=Av$ in this paragraph and let $\Sigma(v)$ be the covariance of $Xv$ under $\mathbb E_d$. The single multiplier has
$$
 \frac{\operatorname{Var}_d r}{(\mathbb E_d r)^2}\le\frac{(b-1)^2}{4b}.
$$
Indeed $(r-1)(b-r)\ge0$, and $(b-u)(u-1)/u^2$ is maximized at $u=2b/(1+b)$. Let $\delta^2$ be any positive upper bound on the right-hand side. In every real testing direction $l$, Cauchy–Schwarz bounds the squared change of $l^T Av$ by $\delta^2 l^T\Sigma(v)l$. Therefore $\det A<0$ suffices for the original strict negative sign when, for every nonzero $v$, at least one of the following inequalities holds:
$$
 \|Av\|^2>\delta^2\operatorname{tr}\Sigma(v),\qquad
 (Av)^T\operatorname{adj}(\Sigma(v))Av>\delta^2\det\Sigma(v).             \tag{1}
$$
In fact the real symmetric matrix $ww^T-\delta^2\Sigma(v)$ has a positive eigenvalue exactly when its trace is positive or its determinant is negative. The latter determinant is $\delta^4\det\Sigma(v)-\delta^2 w^T\operatorname{adj}(\Sigma(v))w$. The testing direction given by a positive eigenvalue forbids a zero in direction $v$ anywhere on the segment between $A$ and the true matrix. This proves (1) also for covariance of rank zero or one. Reversing the initial determinant sign proves the corresponding positive criterion. A failed sufficient test leaves the original sign open.

## A positive degree-55 gauge weight at the first cutoff

At $N=36$, $\beta=4\log36$ set $q=\cos\phi$. Multiply the Taylor series for $\exp[(\beta/2)e^{i\phi}]$ and its conjugate. Keep the terms of orders $i,j$ for which $i+j\le120$ and $|i-j|\le55$. Pair conjugate terms. Since $\cos(k\phi)$ is the degree-$k$ Chebyshev polynomial at $q$, the result $p(q)$ has degree at most 55 in $q$ and rational polynomial coefficients in $\beta$. Use $e^{-\beta}p(q)$ as the plaquette weight.

Here $\beta<717/50$ by a lower Taylor sum for $\exp(717/200)$. The mass of the omitted terms of total degree greater than 120 is bounded by the first omitted power of $717/50$, divided by its factorial and by $1-(717/50)/122$. For a frequency of magnitude $k\ge56$, the combined mass of the two signs is at most
$$
 2\frac{(\beta/2)^k}{k!}\exp\!\left(\frac{(\beta/2)^2}{k+1}\right).
$$
This follows from $(k+j)!\ge k!(k+1)^j$. The exponential is less than three throughout the tail. Multiplying both tails by $e^\beta=36^4$ yields the pointwise relative bound
$$
 \left|p(q)e^{-\beta q}-1\right|\le
 36^4\left[\frac{(717/50)^{121}}{121!(1-717/6100)}
 +\frac{6(717/100)^{56}}{56!(1-717/5700)}\right]<2^{-66}.             \tag{2}
$$
In particular the replacement is positive. Write $\varepsilon=2^{-66}$. Since $(1-\varepsilon)/(1+\varepsilon)\ge1-2\varepsilon$, the ratio of the largest possible one-history multiplier to the smallest is at most $(1-12V\varepsilon)^{-1}$ by Bernoulli's inequality. Consequently (1) applies with $\delta^2=2^{-84}$.

Fix a spanning tree in the original gauge lattice. Starting from its root, change the link to each child into the gauge transformation at that child. Conditional on all tree links each of the other links is left and right translated by known group elements and remains independent Haar. The clover cofactor and its square are gauge invariant. The adjoint rotations have determinant one in the Majorana orientation. Set the tree links to identity and integrate only $3V+1=5\,038\,849$ independent links. Each remaining link belongs to six plaquettes. The original [two-copy bond exterior-power bound][bond] and the separated bare marks give degree at most ten for a product of two matrix entries, including coincident products within this one history. Thus degree $6\cdot55+10=340$ per remaining link suffices. The cyclic Hopf rule in [the prior proof][cubature] uses $58\,141$ phase pairs and $86$ radial nodes, hence $5\,000\,126$ positive nodes per link. The same rule computes all first and second moments for (1).

At rational bare mass this test has an exact decision procedure at the specified stiffness. Common positive gauge constants cancel in $A$ and $\Sigma$. In the [source compiler's rational quaternion frame][reality], normalized three-sphere Haar moments of each monomial are rational (odd powers vanish, and even moments are products of odd double factorials divided by $4\cdot6\cdots(4+2j-2)$ for total degree $2j$). Before normalization, the finitely many moments with the common $e^{-6V\beta}$ removed are rational polynomials in $\beta$. Clear the positive mass $M(1)$ after the same constant removal. The sign of the mean determinant and the universal quadratic-or-quartic inequalities (1) become a real polynomial decision problem on the charts $v=(1,x)$ and $(x,1)$, $-1\le x\le1$. Real quantifier elimination with a symbolic stiffness leaves a semialgebraic subset of the real stiffness line over the rationals. Its finite boundary points are real algebraic. By Hermite–Lindemann, $4\log36$ is transcendental, so interval refinement decides its component, including failure of (1). This argument does not determine which component contains the physical stiffness without the physical moment polynomials.

## Bounds for the full pure-gauge sum

Write $Z_{\rm g}$ for the original one-history pure Wilson partition and $z(s)=\int e^{-s(1-q)}\,dU$ for the normalized one-link Haar integral. There is a set of $k=3V-3$ elementary faces with independent Haar half-traces, meaning that their joint law is the product of the single-link half-trace laws. To construct it in dimension $d$, fix all nonwrap links in the first direction to identity and choose the rest of the gauge tree on the slice at first coordinate zero. For each transverse link, retain its representative on that slice. Change its successive translates into their $(N-1)$ consecutive nonwrap first-direction plaquettes. Conditional on the slice this triangular change preserves product Haar on the new variables. There are $(d-1)(N-1)N^{d-1}$ such faces.

The wrap links at the transverse vertices are still independent Haar. Root a tree of the transverse vertices. For each edge to a child change its wrap link into the corresponding seam plaquette, holding the parent wrap link fixed. For an edge from $x$ to $y$ its oriented product can be taken as $\Omega_x U_{0,e}\Omega_y^{-1}U_{N-1,e}^{-1}$, where $\Omega$ denotes the wrap link and $U_{t,e}$ the transverse link on slice $t$. The child-to-face change preserves Haar also for the reversed tree-edge orientation. Conditional on the transverse links its joint law is product Haar, independent of the preceding variables. Retain the root wrap link, and repeat on the transverse zero slice. The dimension-one count is zero. The count in dimension $d$ adds $(d-1)(N-1)N^{d-1}+N^{d-1}-1$ to the count in dimension $d-1$, giving $(d-1)(N^d-1)$. The four-dimensional change retains four cycle holonomies. Restoring arbitrary gauge changes preserves the face half-traces.

Lattice translations and axis permutations distribute the selected faces uniformly, with covered fraction $f=k/(6V)$. Write the full Wilson weight as the geometric mean over this finite symmetry group of the selected-face weights at stiffness $\beta/f$. Hölder's inequality and independence within each selected set give the upper bound
$$
  z(6\beta)^{3V+1}\le Z_{\rm g}\le z(\beta/f)^k .                    \tag{3}
$$
For the lower bound in (3), fix any spanning tree. Tilt each of the $3V+1$ free links independently by $e^{-s(1-q)}/z(s)$, and let $y$ be the expectation of $q$ under this one-link law. Its mean matrix is $yI$ by conjugation and inversion symmetry, with $0\le y\le1$. A plaquette with $j$ free links has mean half-trace $y^j$, since all its links are distinct. Each free link occurs on six plaquettes. Jensen applied to the ratio of the original density to the trial density gives
$$
 \log Z_{\rm g}\ge (3V+1)[\log z(s)+s(1-y)]
                   -\beta\sum_{p\;\mathrm{plaquettes}}(1-y^{j_p}).
$$
Use $1-y^j\le j(1-y)$ and $s=6\beta$ for (3). More sharply, $j\mapsto y^j$ is discretely convex. Among $6V$ integers in $[0,4]$ of total $6(3V+1)$ the sum of their powers is smallest with six fours and all other entries three. Thus at any $s>0$ the last sum is bounded above by $6V-(6V-6)y^3-6y^4$.

At $s=83$ this last lower bound and the upper bound in (3) give
$$
 -20.655<\frac{\log Z_{\rm g}}{36^4}<-15.818,qquad
 -41.311<\frac{\log I_d(1)}{36^4}<-31.635.                            \tag{4}
$$
Here $I_d(1)$ uses (2) and the original factors $e^{-\beta}$. The second enclosure follows from $(1-\varepsilon)^{12V}Z_{\rm g}^2\le I_d(1)\le(1+\varepsilon)^{12V}Z_{\rm g}^2$. The [rational replay](check_single_history_ward_moments.py) encloses the single-link Haar series and all constants in (2)–(4).

For any $s\ge1$ the integral $z(s)=(2/\pi)\int_0^2e^{-su}\sqrt{u(2-u)}\,du$ lies between $4s^{-3/2}/(3\pi e)$ and $\sqrt{2/\pi}\,s^{-3/2}$, by integrating over $[0,1/s]$ for the lower bound and over the positive half-line for the upper bound. Hence at $\beta=4\log N$,
$$
 \lim_{\substack{N\to\infty\\3\mid N}}\frac{\log Z_{\rm g}}{N^4\log\log N}=-\frac92 .
$$
For two histories the coefficient is $-9$, also for positive polynomial weights whose per-plaquette relative error stays uniformly below one. Equation (4) bounds the first full-lattice sum. The signed means in (1) remain unevaluated.

Distinct internal OpenAI Codex AI reviewers `transfer_review` (signed moments, covariance ranks, polynomial weight, link degrees and decision procedure) and `scope_review` (periodic Haar construction, variational bound, pressure limit) checked the arguments. The latter supplied the convexity improvement in (4). No score change.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[parent]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3fd3db8bf1701ed71e0d84a9e7132d2b927851f9
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L153-L168
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[ward]: ../../team_20261124/c14/canonical_source_metric_20261125/continuation/ward_mass/proof.md
[reality]: ../../team_20261124/c14/canonical_source_metric_20261125/continuation/physical_ward_compiler/proof.md
[cubature]: running_stiffness_ward_cubature.md
[bond]: finite_wilson_link_cubature.md
