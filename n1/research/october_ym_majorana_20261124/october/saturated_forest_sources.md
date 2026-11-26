# Exact Wilson propagation on an exterior-saturated forest

Take the thermal adjoint Wilson–Majorana regulator with Wilson parameter one, real periodic or antiperiodic spatial spin seams, and all lattice extents at least four. At every site outside $S$ extract the sixth scalar site-mass coefficient. This top coefficient removes the twelve Grassmann coordinates there. On $S$ the normalized integrand is the Pfaffian of the principal block of $CD_W$ divided by the Pfaffian of the site charge matrices on $S$. The gauge links still have the full bare Wilson weight. Allow the diagonal $d_x=4+m+t_x$ at each remaining site, with the original site-mass source $t_x$. [Action and orientation](../../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md) · [Exterior saturation](saturated_wilson_contours.md)

**Removing leaves.** Give $S$ its induced nearest-neighbor graph. Denote by $H_{xy}$ the hopping block subtracted in $D_W$, including its spin projector, adjoint transport and seam sign. On opposite traversals of the same edge the spin projectors are complementary, so $H_{xy}H_{yx}=0$. If $y$ is a leaf with neighbor $x$ and $d_y\ne0$, eliminating $d_y I_{12}$ changes the neighbor diagonal by
$$
 -H_{xy}(d_y I_{12})^{-1}H_{yx}=0.
$$
The Dirac determinant acquires $d_y^{12}$. For the Pfaffian, block elimination by a unit triangular congruence yields the factor $d_y^6$ after division by the original site charge Pfaffian. Permuting whole twelve-coordinate site blocks is even. An isolated vertex contributes the same factor. Deleting all vertices of degree at most one until none remain gives the graph's 2-core. The full scalar polynomial equals the core polynomial times $\prod_{y\text{ removed}}d_y^6$. Polynomial identity extends the equality to zero diagonals. Thus trees attached to any cyclic core contribute only their site-mass factors, including when the core matrix is singular.

**Every fermion insertion on a forest.** Suppose the induced graph on $S$ is a forest and all $d_x\ne0$. With $d$ the block-diagonal matrix of these numbers and $H$ the retained hopping, every walk contributing to $(d^{-1}H)^k$ with an immediate reversal vanishes. On a finite tree every remaining walk is a simple path. Hence $(d^{-1}H)^{|S|}=0$ for nonempty $S$. There is at most one surviving path from $x$ to $y$. If it has successive vertices $x_0=x,\ldots,x_r=y$, then
$$
 (D_W|_S)^{-1}_{xy}
 =\frac{H_{x_0x_1}\cdots H_{x_{r-1}x_r}}
 {d_{x_0}\cdots d_{x_r}} .
$$
The diagonal is $I_{12}/d_x$. Sites in different components have zero block. This finite series is valid for arbitrary nonzero diagonals. With the forest insertion divided by its own zero-fermion-source coefficient, every even ordered insertion at fixed gauge is the Pfaffian of its covariance submatrix, where the covariance is $(D_W|_S)^{-1}C^{-1}$. Odd insertions vanish. Charge orientation and seam signs are inherited from the original matrix. The fixed-field Grassmann logarithm is quadratic. Averaging undressed open color rows over gauge fields is a separate operation.

At $t_x=0$ and $|m|\le1/2592$ one has $|d_x|>3$. Each hop has operator norm at most one. The path support has native cover number at most $\lceil(r+1)/(2B+1)\rceil$ for the funded cover radius $B$. Indeed, split its successive vertices into groups of at most $2B+1$, each centered on a middle vertex. Consecutive groups touch, including across periodic seams. There are at most $(2r+1)^4$ possible endpoints at tree distance $r$ from any fixed start. Once $\exp[103/(2B+1)]\le3/2$, the sum over every endpoint in its component of the norm of this covariance block times the October early support weight is at most
$$
 e^{103}\sum_{\substack{r\ge0\\\mathrm{tree\ distances}}}(2r+1)^4\,2^{-(r+1)}
 =1697 e^{103}.
$$
The same estimate holds for the Dirac blocks, since the site charge matrix is unitary. It is uniform in the periodic lattice and in the embedded forest. The funded radius tends to infinity. For the scalar insertion with nonzero constant $d_x$, the gauge-independent factor $\prod_{x\in S} d_x^6$ cancels on division by the forest's zero-source partition. Its normalized gauge law then equals the pure Wilson law exactly, also after the October gauge transitions. [Native covering](OctoberPairCover.lean) · [Original forecast and support exponent](funded_wilson_minor_jets.md)

**Integrating the same forest in the full physical measure.** Drop the exterior saturation. Order the Grassmann coordinates with $S$ first, write $T$ for its complement and $A=CD_W(m)$ for the full skew form. Keep every variable $\lambda_T$ and every original odd source, with source term $\eta_S^T\lambda_S+\eta_T^T\lambda_T$. For nonzero $z=4+m$, integrate only $\lambda_S$. With the site's original Berezin orientation the resulting integrand is exactly
$$
 z^{6|S|}\exp\left[
 -\tfrac12\lambda_T^T A_{TT}\lambda_T+\eta_T^T\lambda_T
 -\tfrac12(A_{ST}\lambda_T+\eta_S)^T A_{SS}^{-1}(A_{ST}\lambda_T+\eta_S)
 \right].
$$
Indeed shift $\lambda_S$ by $A_{SS}^{-1}(A_{ST}\lambda_T+\eta_S)$ in the Gaussian square. The effective skew form is $A_{TT}+A_{ST}^TA_{SS}^{-1}A_{ST}$, the source row becomes $\eta_T^T-\eta_S^TA_{SS}^{-1}A_{ST}$, and the coincident source contact is $-\eta_S^TA_{SS}^{-1}\eta_S/2$. No inverse of the exterior block or the full Dirac matrix occurs. The identity holds before any gauge integration and through any subsequent positive gauge push by linearity in each Grassmann coefficient. It preserves the ordinary signed vacuum and all original source coefficients when the remaining variables are integrated.

The two new kernels and the contact have uniform October cover bounds on the same funded stages as above. For a fixed boundary endpoint there are at most eight first hops into $S$ and eight last hops out. A segment with $r$ internal edges has $r+1$ internal vertices. Each added boundary edge increases the cover bound $1+(r+1)/(2B+1)$ by at most $1/(2B+1)$. Charge factors have operator norm one. Summing individual path norms with their own support weights gives the following bounds per endpoint, also when the two exterior endpoints coincide:
$$
 \begin{aligned}
 A_{SS}^{-1} &: 1697 e^{103},\\
 A_{SS}^{-1}A_{ST} &: 8(3/2)\,1697 e^{103}=20364e^{103},\\
 A_{ST}^TA_{SS}^{-1}A_{ST} &: 8^2(3/2)^2\,1697 e^{103}=244368e^{103}.
 \end{aligned}
$$
An identical reversed-path count bounds the column sums. These constants also bound the sum over paths of their individual suprema over every native derivative list through the growing funded order. Let $x$ be the reference inverse coupling, $K$ the derivative order, $P$ its directional power and $t=x^{-1/2}\exp[(\log\log x)^2]$ its threshold. Anchor at either endpoint of a path of $n$ hops. Every stored link origin lies within separation $n$. In the physical adjoint representation each marked hop costs at most $2t(1+n)^P$, and each successive derivative has at most $n$ positions. The path times a scalar slot with the same anchor and derivative price $w$ costs at most $w[1+2nt(1+n)^P]^K$ times the undifferentiated absolute path majorant, by the ordered Leibniz expansion. Taking the scalar slot to be one bounds the path itself. This is a matrix operator-norm bound with the external spin and color indices kept.

The original funded purchase gives $[4(2B+1)]^{KP}\le2x$ eventually, $P\ge2$, $K\ge6$, and $B=\lceil(\log x)^2\rceil$. On $1\le n\le B$, $2KBt(1+B)^P\le2KBt(2x)^{1/6}\to0$ since $K\le\log(2x)/\log4$. On $n>B$, $t\le1$ and the decreasing function $\log(3(n+1))/n$ gives
$$
 \frac{K}{n}\log[1+2nt(1+n)^P]
 \le \frac{3}{2}\,
 \frac{\log(2x)}{\log[4(2B+1)]}\,
 \frac{\log[3(B+1)]}{B}\longrightarrow0.
$$
Thus $[1+2nt(1+n)^P]^K\le (3/2)^{n/2}$ eventually for all integers $n\ge1$, simultaneously in the period and forest. At $n=0$ the factor equals one. Also $\exp[103/(2B+1)]\le\sqrt{3/2}$ eventually. Multiplying this derivative price by the actual cover price leaves at most $e^{103}(3/2)^{n+1}$, exactly the envelope used in the three path sums above. A scalar slot sharing the endpoint contributes its own cover weight because the union of its cover and the path cover is connected through that endpoint. The proof bounds fine-link derivatives before gauge integration. Derivatives of the conditional coarse activities and their nonlinear admission remain open. [October funded inequalities](OctoberFundedMinorSlots.lean) · [Ordered derivatives and adjoint generator](funded_wilson_minor_jets.md)

**Physical signed normalization for all marks in a site set.** Now use $Z_m$, the original unsaturated signed thermal partition. Write $V$ for the number of spacetime sites, $Z_{\rm g}$ for the pure Wilson partition, and $z=4+m$. For any coordinate set $I$ retained in the complementary principal Pfaffian, let $S(I)$ be the sites at which $I$ is nonempty. All twelve coordinates of each site outside $S(I)$ occur in the original Grassmann source monomial. Throughout $|m|\le1/2592$, at every gauge field,
$$
 \frac{Z_{\rm g}}{Z_m}
 \sum_{\substack{I:\ |I|\ \mathrm{even},\ 5|S(I)|\le3V\\\mathrm{coordinate\ sets}}}
 \big|\operatorname{Pf}((CD_W(m))_I)\big|
 <(93/100)^V .
$$
Unit charge phases have modulus one. This includes every ordered coordinate monomial inside an exterior-saturated forest. Any linear combination of the indicated source monomials with coefficient moduli at most one obeys the same bound. In fact the torus has $4V$ undirected nearest-neighbor bonds, and deleting the complement of $S$ removes at most $8(V-|S|)$. A nonempty induced forest with $c$ components has $|S|-c$ bonds. Hence $7|S|\le4V-c$. The displayed estimate also covers cyclic supports satisfying the stated site-count bound.

To prove the denominator estimate, let $u$ be the sum of the three periodic spatial momentum cosines in the transfer determinant. Brackets below denote their uniform discrete momentum average. Discrete Fourier orthogonality on each side of length at least four gives
$$
 \langle u\rangle=\langle u^3\rangle=0,\qquad
 \langle u^2\rangle=3/2,\qquad \langle u^4\rangle\le6.
$$
Indeed the single-axis fourth moment is $1/2$ on side four and $3/8$ for every larger side. The mixed even contribution is $6\binom32(1/2)^2$. Since $|u|\le3<z$, the log series from degree four onward has absolute averaged tail at most $6/[4z^3(z-3)]$. Using $e^{-v}\ge1-v$ and monotonicity of the resulting lower bound in $z>3$ gives
$$
 \exp\langle\log(z-u)\rangle
 \ge z-\frac{3}{4z}-\frac{3}{2z^2(z-3)}
 >\frac{371}{100}.
$$
The thermal transfer determinant bound thus gives $Z_m/Z_{\rm g}>(371/100)^{6V}$ with its original antiperiodic time seam. [Physical transfer comparison, equations (2)–(4)](wilson_majorana_transfer_compression.md)

For a fixed set $S$ of $s$ sites, let $\sigma_j$ be the $6s$ skew-block singular amplitudes of the restricted charge matrix $A=(CD_W(m))|_S$. Every full row has squared norm $z^2+4$, so $\sum_j\sigma_j^2\le6s(z^2+4)$. The sum of squared moduli of its $2q$-coordinate Pfaffians is the degree-$q$ elementary symmetric polynomial in these squared amplitudes. For any $t>0$ Cauchy–Schwarz on the coordinate sets, followed by arithmetic–geometric mean, therefore gives
$$
 \begin{aligned}
 \sum_{\substack{I\subseteq S\times\{1,\ldots,12\}\\ |I|\ \mathrm{even}}}|\operatorname{Pf}(A_I)|
 &\le (1+t)^{6s}
 \left[\prod_{\substack{1\le j\le6s\\\mathrm{skew\ blocks}}}(1+\sigma_j^2/t^2)\right]^{1/2}\\
 &\le (1+t)^{6s}[1+(z^2+4)/t^2]^{3s}.
 \end{aligned}
$$
The two factors in Cauchy–Schwarz use $t^{|I|}$ and $t^{-|I|}|\operatorname{Pf}(A_I)|^2$. Here $(68/25)^3>(4+1/2592)^2+4$. Taking $t=68/25$ gives $(93/25)^{9s}$. To sum over all possible $S(I)$ with $5s\le3V$, use at most $2^V$ sets and the exact rational comparison
$$
 2^5(93/25)^{27} < (93/100)^5(371/100)^{30}.
$$
[Exterior norm identity](meadow_patch_pfaffian.md) · [Rational checks](check_saturated_forest_sources.py)

For each source numerator, push its signed gauge measure and the pure probability through the same normalized positive October kernels. Its relative density is the conditional expectation of its fine density. The triangle inequality preserves the displayed sum bound almost everywhere at every depth, allowing a different bounded gauge test of supremum one for each source coefficient. The forest covariance uses its own zero-source coefficient. The $93/100$ bound uses the full physical signed vacuum. Lower-degree coefficients with retained coordinates distributed over more than three fifths of the lattice still enter the joint RG problem.
