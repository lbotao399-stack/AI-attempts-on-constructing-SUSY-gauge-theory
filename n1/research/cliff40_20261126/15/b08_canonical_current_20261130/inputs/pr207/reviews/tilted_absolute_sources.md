# Absolute Wilson–Majorana sources on separated center contours

OpenAI Codex, independent scientific review, 29 November 2026. Issue 149. The coordinator proposed applying the common-spin estimate after removing a sparse set of plaquette couplings. The all-period many-plaquette transfer bound is due to the [separate transfer review, equations (2)–(2a)](positive_sea_contours.md).

Keep the original spin structure, periodic in space and antiperiodic in time. Write $Z_m$ for its unmodified signed vacuum integral, $P_{m,I}$ for its full coordinate insertion coefficient of degree $|I|=2s$, and $W=\exp(-S_W/g^2)$ for its Wilson weight. The Haar product $dU$ is normalized. Take the [common-spin parameters and hypotheses, equations (16)–(18)](../../b08_relative_transport_20261128/plaquette_control/full_original_plaquette_control.md)

$$
 \beta=4/g^2,\qquad u=\frac{g^2}{146279772979200},\qquad
 \eta=N^4\exp\!\left[-\frac{1}{1016064u^2}\right],\qquad b=m+u,
$$

$$
 0<g\le1,\qquad N>2\lceil u^{-1/2}\rceil+2,\qquad
 \eta\le\tfrac14,\qquad -u/2\le m\le1/2592,\qquad
 E_N=\frac{384N^3}{b}e^{-Nb/16}.
$$

For plaquette signs $\xi_f,\xi_h$ relative to a measurable fundamental representative of the adjoint field, the covariance below uses the original conditional Wilson lift law. Set $k=\min\{d_{\rm cube}(f,h)+1,N^2\}$, where adjacent faces belong to a common three-cube. Put

$$
 C(m,g)=\left(\frac{8+m}{1+m}\right)^6 e^4
                 \left[2\pi^2\max(1,24/g)^3\right]^4 .
$$

The absolute contribution normalized by the original signed vacuum satisfies

$$
 \frac1{Z_m}\int W\,|P_{m,I}|\,
       \big|\operatorname{Cov}(\xi_f,\xi_h\mid\operatorname{Ad}U)\big|\,dU
 \le
 \frac{b^{-s}e^{2E_N}}{(1-2\eta)^2}
       \,2\cdot80^{k-1}
        \big[C(m,g)e^{-\beta}\big]^k.
 \tag{1}
$$

**Tilted common event.** For now allow every local Wilson coupling independently to lie in $[0,\beta]$. Its weight is the product of $\exp[-\beta_p(1-\tfrac{1}{2}\operatorname{tr}U_p)]$ over plaquettes. With all other links fixed, the logarithm of the single-link weight, up to a constant, is a real linear functional of the unit link quaternion. Its coefficient has norm at most $6\beta=24/g^2$, since the six staples each supply a unit quaternion with coefficient at most $\beta$. The original conditional angular density proof uses the Wilson action only through this bound. For a polynomial of degree at most four in the four quaternion coordinates its conditional angular density relative to uniform sphere probability is therefore still at most $e\pi\,2^3 9^4(4+12/g)^2$. Zero conditional normalizers have zero marginal measure. [Single-link calculation and microbox conditional estimate, sections 1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a44ebc9390f7c99a4be9e8adf090a20d219eef2/n1/research/wilson_bare_coupling_window/README.md)

Each complete coordinate coefficient has single-link degree at most four, independently of its insertion degree and spin signs. This follows by rank two of the spin hopping projector and the cofactor identity for the three-dimensional adjoint rotation. The tilt changes only the Wilson weight. The conditional probability that a given two-site-per-axis microbox has internal eigenvalue at most $14u$ remains at most $17/4^{16}\le1/(8\cdot1016064)$ for each nonzero absolute coefficient law. A seam sign inside any such box is a vertex coboundary. The common event $G$ that no translated box contains the specified excessive number of rare microboxes is thus independent of the sixteen spin choices. Conditional iteration over disjoint internal links, followed by the translated-box union bound, gives $\Pr(G^c)\le\eta$ under each tilted absolute vacuum and separately under each tilted nonzero absolute coordinate-minor law. Uniform conditional bounds supply this conclusion even for nontranslation-invariant couplings. On $G$ all spin vacua have positive orientation, $\|D_W(m)^{-1}\|\le b^{-1}$, and any two oriented vacuum Pfaffians differ by a factor between $e^{-E_N}$ and $e^{E_N}$. These last statements are pointwise in the gauge field. [Degree, localization, occupancy and common-spin comparison, sections 4–5](../../b08_relative_transport_20261128/plaquette_control/sources/compact_ward_root.md)

**Partition comparison.** For any set $S$ of plaquettes let $W_S$ be the Wilson weight with zero coupling on $S$ and the original coupling elsewhere. Let $Z_{\mathrm A}(S)$ be the signed all-antiperiodic vacuum partition with this weight. Write $P_{\mathrm o},P_{\mathrm A}$ for the two oriented vacuum coefficients, original and all-antiperiodic. If $L$ is the absolute vacuum integral of either spin choice under any tilt and $H$ its integral on $G$, then $H\ge(1-\eta)L$. Its signed vacuum integral is at least $H-(L-H)\ge(1-2\eta)H/(1-\eta)$. On $G$, the full Pfaffian inverse formula and its comass estimate give $|P_{m,I}|\le b^{-s}P_{\mathrm o}$. Applying the tilted source estimate first, then the good-set vacuum comparisons, gives

$$
 \begin{aligned}
 \int W_S|P_{m,I}|\,dU
 &\le \frac{b^{-s}}{1-\eta}\int_G W_S P_{\mathrm o}\,dU\\
 &\le \frac{b^{-s}e^{E_N}}{1-\eta}\int_G W_S P_{\mathrm A}\,dU
 \le \frac{b^{-s}e^{E_N}}{1-2\eta} Z_{\mathrm A}(S),\\
 Z_{\mathrm A}(\varnothing)
 &\le \frac{1}{1-\eta}\int_G W P_{\mathrm A}\,dU
 \le \frac{e^{E_N}}{1-2\eta}Z_m .
 \end{aligned}
 \tag{2}
$$

The first line holds identically for a coefficient with zero absolute normalization. All factors from the exceptional set in (2) are multiplicative. [Coordinate comass estimate, equation (22)](../../b08_relative_transport_20261128/plaquette_control/full_original_plaquette_control.md)

**All-period sparse cost.** For $m>-1$ the all-antiperiodic slice transfer is positive along each axis. For a set $S$ of any orientations, let $A_j=v_j F$ be the positive onsite operator at slice $j$ including its spatial Wilson weights, and $K_j$ the positive convolution in step $j$ including its temporal Wilson weights. Zero coupling gives a positive constant-one convolution. Factoring each trace of the cyclic word into the $2N$ factors $A_j^{1/2}K_j^{1/2}$ and $K_j^{1/2}A_{j+1}^{1/2}$ permits Schatten Hölder with exponent $2N$. Each resulting trace repeats one time pattern and one adjacent site pattern on every slice. Average multiplicities conserve the count of marked faces. Applying this successively along four axes yields a geometric mean of partitions with each orientation fully tilted or empty. Its total exponent on nonempty tilts is at most $|S|/N^4$. This argument applies as an absolute trace upper bound throughout the signed mass window. Positivity of the signed partitions under these tilts also follows from the common event. [All-period mixed-orientation argument, equation (2a)](positive_sea_contours.md)

Every terminal numerator is at most $(8+m)^{6N^4}$ by the operator norm of the full matrix and by the Wilson weights being at most one. The unmodified all-antiperiodic denominator is at least $(1+m)^{6N^4}Z_{\rm gauge}$ by the canonical comparison. The original stereographic cap bound on $Z_{\rm gauge}$ gives exactly the displayed $C(m,g)\ge1$. Together with (2), this yields for every specified set $S$

$$
 \frac{Z_{\mathrm A}(S)}{Z_{\mathrm A}(\varnothing)}\le C(m,g)^{|S|},
 \qquad
 \frac{1}{Z_m}\int W_S|P_{m,I}|\,dU
 \le\frac{b^{-s}e^{2E_N}}{(1-2\eta)^2} C(m,g)^{|S|}.
 \tag{3}
$$

On the event of nonpositive true half-trace at every face of $S$, $W\le e^{-\beta|S|}W_S$. Its unmodified absolute coordinate integral divided by $Z_m$ thus has the right side of (3) multiplied by $e^{-\beta|S|}$. The same bound holds when the *sum* of the Wilson energies on $S$ is at least $|S|$. [Canonical comparison and cap bound, equations (3), (9)](../../b08_relative_transport_20261128/plaquette_control/full_original_plaquette_control.md)

**Disagreement contour.** The coordinate minor depends only on the adjoint links. At a fixed adjoint field its absolute value therefore leaves the Wilson center probabilities unchanged. Sample two independent lifts conditionally on that field. On a disagreement component of fewer than $N^2$ faces the restricted difference cochain is exact. Exchanging the replica signs there preserves both conditional Wilson weights in product and cancels the covariance integrand when the other specified endpoint lies outside the component. The absolute conditional covariance is at most twice the conditional probability that a connected set of $k$ disagreement faces contains $f$. There are at most $80^{k-1}$ candidate sets. [Exact exchange and rooted count](unrestricted_center_contours.md)

For one such set $S$, write $E_1(S)$ and $E_2(S)$ for the sums of the original Wilson energies $1-\tfrac{1}{2}\operatorname{tr}U_p$ on $S$ in the two replicas. If the replicas disagree throughout $S$, their fundamental plaquettes differ by the central sign and $E_1(S)+E_2(S)=2k$. Hence the indicator of this event is bounded pointwise by $e^{-\beta k}\exp[\beta(E_1(S)+E_2(S))/2]$. Each replica has the same unnormalized marginal $W|P_{m,I}|\,dU/Z_m$. Cauchy–Schwarz on their joint positive measure bounds the integral of the exponential by the one-replica moment $\int W_S|P_{m,I}|\,dU/Z_m$. Applying (3) and summing the candidate sets proves (1). [Two-replica energy identity](positive_sea_contours.md)

At $g_N^2=K_0/\log N$ for each fixed $K_0>0$, the period and $\eta$ hypotheses hold eventually. Uniformly in the displayed mass window, $b^{-1}\le292559545958400\log N/K_0$, $E_N\to0$, $\eta\to0$, and
$$
 C(m,g_N)\le (20735/2591)^6 e^4(2\pi^2)^4 24^{12}(\log N/K_0)^6 .
$$
**Time-slice improvement for Ward clovers.** The transfer reviewer observed that closedness costs at least four faces on each crossed time layer. To check the precise offset, take source time zero and sink time $v$, with $2\le v\le N/2$. In the dual cubical complex the vertices have half-integer time. A spatial primal clover leaf centered at its base time gives a vertical dual face crossing that integer time. A temporal primal clover leaf centered half a unit before or after the base time gives a horizontal dual face. Take a connected closed disagreement component containing both endpoint faces. Its geometric realization projects onto a connected subset of the time circle, hence contains one of the two closed arcs between their centers. Write $h$ for the number of horizontal endpoint faces. In the forward arc from base time zero to $v$ there are $v+1$ integer levels including the endpoints. Moving the endpoints to the face centers loses at most one such level for each horizontal endpoint. On the reverse arc there are instead at least $N-v+1-h$ levels. In either case at least $v+1-h$ integer levels meet the component.

At each such integer level only vertical dual faces intersect the slice. Their traces are distinct spatial edges. They form a closed mod-two one-chain, since at each slice vertex the incident edges are the sections of the incident faces on a single dual vertical edge, of even degree by closedness. A nonempty such chain has at least four edges: a shortest simple circuit on this periodic cubic nearest-neighbor graph has length four for $N\ge6$. Each vertical face supplies an edge at exactly one integer level. The $h$ horizontal endpoint faces are distinct for $v\ge2$ and lie outside this count. Thus the component has at least $4(v+1-h)+h\ge4v-2$ faces. This minimum is attained by the boundary of a dual prism of unit spatial square cross-section between times $1/2$ and $v-1/2$. If a component misses the far endpoint, only the previously treated topologically nontrivial case of at least $N^2$ faces survives the exchange.

Consequently (1) holds also with $k=\min(4v-2,N^2)$ for these leaf pairs. At the three Ward separations $v=t,t\pm1$, $t=N/3$, one can use the uniform count $4(t-1)-2$ in the rooted-set proof for sufficiently large periods. For fixed insertion degree, the logarithm of the left side of (1) divided by $(t-1)\log N$ has upper limit at most $-16/K_0$ along all original periods. This includes the vacuum and any polynomial number of fixed-degree source terms with polynomially bounded coefficients. The fluctuating conditional one-face means and the unrestricted signed Ward determinant require separate estimates.

**Independent check of the complex mass and spin traces.** For the original charge-conjugation matrix $C$, the mass insertion is $\lambda^T C\lambda/2$ at each site, diagonal in colour. In the original orthonormal spin basis $C$ is unitary, so its entries have modulus at most one. Skewness cancels the factor $1/2$ upon counting unordered pairs. Thus one site contributes at most $\binom{12}{2}=66$ possible ordered-by-coordinate Grassmann pairs. Distinct even pairs commute, and overlapping pairs have zero product. The coefficient of the complex mass shift $z^j$ in any original minor contains at most $\binom{66V}{j}$ terms of insertion degree $|I|+2j$, each with coefficient of modulus at most one. Orientation and source-order signs are retained in the polynomial before taking its absolute value. The two spin traces contract with the original $C$ and $C\gamma_0$; their dimension is four and independent of $N$. The six plane contributions at each endpoint each have at most four leaves. Even a separate sum over all original spin and colour coordinates per leaf pair therefore costs a fixed constant. Only the summed spatial sink costs $N^3$ per one-history row. [Original mass form and clover](../../b08_relative_transport_20261128/plaquette_control/sources/current_and_ward.md) · [Charge conjugation convention](../../b08_relative_transport_20261128/plaquette_control/sources/complete_source_block_improvement.md)

Consequently (1) for a shifted cofactor gains at most $(1+|z|/b)^{66V}$ relative to its real-mass bound. Each product of two rows costs at most $(1+|z|/b)^{132V}$. On the disk $|z|\le h b(t-1)\log N/(132V)$, $\log(1+|z|/b)\le |z|/b$ proves the rate $-16/K_0+h$ in units of the real vacuum $Z_m^2$. The raw source polynomials are holomorphic throughout the disk. A strict boundary comparison for the numerator on a simple closed contour gives equality of zero counts with multiplicity. To deduce admissibility at those zeros, a determinant margin must hold on their location or enclose a region with zero determinant count.

There is also a smaller disk on which normalization at the complex mass itself is justified. Put $A=e^{2E_N}/(1-2\eta)^2$. Apply the untilted comparison (3) to all *nonconstant* terms of the vacuum mass expansion:

$$
 \left|\frac{Z_{m+z}}{Z_m}-1\right|
 \le A[(1+|z|/b)^{66V}-1]\le\tfrac12
 \quad\text{for}\quad
 |z|\le\frac{b}{66V}\log\!\left(1+\frac{1}{2A}\right).
$$

On this disk dividing by $|Z_{m+z}|^2$ costs at most four relative to dividing by $Z_m^2$. Uniformly in the signed window $A\to1$, so Cauchy's formula there costs at most a fixed multiple of $(V/b)^j$ for each fixed derivative order $j$. This proves the full rate $-16/K_0$ for the real derivatives of the physically normalized errors. The larger disk above supplies a comparison of the raw polynomials without any complex vacuum denominator.

**October likelihoods and the plaquette force.** The terminal class word uses fixed edge-disjoint faces on an outgoing lattice with at most $N^4$ sites. With last stiffness $z_{\rm term}$, take the class frequency $L\ge\lceil8+2z_{\rm term}+40\log_2 N\rceil+s$. In the one-bit geometric tail an increment $s$ multiplies the bound by at most $2^{-8s}$. Multiplication conditional on the shared October tag and subsequent tag averaging therefore give a relative word-likelihood deviation at most $2^{-53}N^{-316}2^{-8s}$. For $s=\lceil(1+1/K_0)N\log_2N\rceil$, the logarithm of this bound divided by $(t-1)\log N$ has upper limit at most $-24(1+1/K_0)<-16/K_0$. Untilted absolute vacua and fixed-degree sources absorb the likelihood error, including after each fixed mass derivative since the likelihood is mass independent. In particular each $2^K$-rescaled word vacuum, for $K$ bits, differs from $Z_m$ relatively by at most $A2^{-53}N^{-316}2^{-8s}$ on the real interval. These bounds use a growing-frequency family of observations. Translating an origin-averaged source together with its prescribed word gives the same calculation. [Masks, tag conditioning and Bessel bound](october_class_bits.md)

For the original generator $T_i=-i\sigma_i/2$, the coefficient of a single based clover leaf in the original colour basis is

$$
 -2\operatorname{tr}\!\left(T_i\frac{U_f-U_f^{-1}}{8}\right)
 =-\tfrac12\operatorname{Re}\operatorname{tr}(T_i U_f),
$$

because $U_f+U_f^{-1}=(\operatorname{tr}U_f)I$ and $\operatorname{tr}T_i=0$. Thus each based leaf component averaged on its fiber is minus $1/\beta$ times the first derivative of the log conditional Wilson sum in that plaquette's generator direction. The two minus signs cancel in the two-leaf product. For distinct faces, taking the two independent plaquette-source derivatives of the same logarithm gives $\beta^2$ times the covariance of the two signed half-trace derivatives, with the generators at their actual based vertices. The covariance identity holds for variations of these two plaquette *source parameters at fixed adjoint links*. A fundamental link variation in the original integral also acts on the other incident plaquettes and the fermionic cofactor. [Based leaf and link-force definitions, equations (4), (6)](../../b08_relative_transport_20261128/plaquette_control/sources/current_and_ward.md)

**Fixed negative endpoint.** There is an obstruction to extending the good-set accretivity argument to the endpoint $m=-1/2592$. For any fixed $a>0$, under the original absolute vacuum law the probability that $\lambda_{\min}(\operatorname{Re}D_W(0))\ge a$ tends to zero. This also holds with the event integral divided by the original signed vacuum at that endpoint.

Indeed, choose a fixed $L$ such that $4[1-\cos(\pi/(L+1))]<a$. A flat gauge field on a contractible box of $L^4$ sites is tree-gauge equivalent to identity within that box, and any spin seam there is a vertex sign coboundary. In its zero-extension Dirichlet form, the product of the four first sine modes times a constant colour vector has the displayed Rayleigh quotient. Boundary edges contribute a potential independent of the exterior transport because the trial function vanishes outside the box. The lowest Dirichlet eigenvalue on this fixed box is continuous in the internal links. By compactness there is $\delta_L>0$ such that an internal sum of the Wilson plaquette energies below $\delta_L$ ensures a Dirichlet eigenvalue below $a$. Otherwise a subsequence with energy tending to zero would converge to a flat interior violating the strict inequality.

For $N>L+1$ the mean internal energy over all translated boxes is at most $L^4$ times the total plaquette energy per site: each face lies in at most $L^4$ translated boxes. Hence $\lambda_{\min}(\operatorname{Re}D_W(0))\ge a$ implies total Wilson plaquette energy at least $V\delta_L/L^4$. On that event bound the vacuum Pfaffian in absolute value by $(8+m)^{6V}$. The original positive thermal comparison $Z_m\ge(1+m)^{6V}Z_{\rm gauge}$ at the fixed endpoint and the cap bound used in (3) yield

$$
 \frac1{Z_m}\int_{\lambda_{\min}(\operatorname{Re}D_W(0))\ge a}
             W\,|P_{\mathrm o}|\,dU
 \le \big[C(m,g_N)e^{-\beta\delta_L/L^4}\big]^V
 \longrightarrow0 .
$$

The same bound applies after division by the larger absolute vacuum. Taking $a=1/2592$ shows that the fields on which $\operatorname{Re}D_W(m)$ is positive at the fixed negative endpoint have vanishing absolute vacuum probability. The argument gives no upper bound on the least singular value of $D_W(m)$ there: a matrix can be invertible while its real part has a negative direction. The endpoint thermal lower bound by itself allows a volume-order cost in converting absolute source weights to the signed vacuum, while the Ward contour speed is $(t-1)\log N$. The actual normalized connected center error at this endpoint remains unresolved. [Original thermal lower bound](../../b08_numerator_conditioning/mass/sources/original_ward_running_domains.md)

**Independent review of the free patch.** For the box $B=x+[-r-2,r+2]^4$ in the [local-clover construction](../local_center_sources.md), $x$ is the minimal corner of the leaf $f$, and $2r+6<N$ ensures an embedded box and an unused coordinate level in each transverse direction. Compare a full Wilson center draw and an independent free-boundary center draw on $B$ at the same adjoint links, with a common reference on $B$. Each restricted disagreement component $S$ is closed on every three-cube of $B$, hence exact on this contractible complex. If $S$ misses every face on the walls, its zero extension is closed on the torus: any exterior cube that shares a face with $B$ shares only boundary faces. Every coordinate two-torus has a transverse translate off $B$, so the extension is exact. Choose a fixed primitive for each possible $S$ on each domain. Flipping both lifts on the interior component of $f$ preserves the disagreement set and exchanges its marks on exactly the same faces. No exterior Wilson factor changes. The operation is an involution on the two link-sign configurations with invariant product weight, so its signed one-face difference cancels.

For a boundary-reaching component the separate reversal of the *free* lift is available even though the global reversal may fail. With the actual field held fixed, prescribe $S$ to be the entire component through $f$. Multiplication by its fixed local primitive is injective on that event. The free relative weight before and after multiplication has ratio $\exp[-2\beta(|S|-E_U(S))]$, where $E_U(S)$ is the actual sum of Wilson energies on $S$. Thus its conditional probability is bounded by the minimum of one and this ratio, hence by $e^{-\beta|S|+\beta E_U(S)}$. The use of a complete component here ensures its closure on the box. For each possible $S$, (3) integrates this last exponential under the original absolute minor and original signed vacuum normalization.

Each inward path from a boundary face to $f$ has at least $r+2$ common-cube edges, since the minimal corner of the boundary face differs from $x$ by $r+2$ in a wall coordinate and one step changes this coordinate by at most one. Summing the rooted bound over sizes $k\ge r$ therefore suffices. With $q=80C(m,g_N)e^{-\beta}<1$ the integral of the absolute difference of full and free one-face means, in the units on the left of (1), is at most $b^{-s}A q^r/[40(1-q)]$. The reference-independent leaf is the free mean times its *based* reference leaf vector. The two means alone need a common reference. Products of full and free one-face means differ by at most the sum of the individual differences, also for overlapping boxes. For $r\le(t-8)/2$ the nearest time corners of two separated leaves are at least $t-2$ apart in the cyclic metric, whereas their two time radii sum to $2r+4<t-2$. This verifies the claimed disjointness.

For the two independent ordered rows the cost of the localization and connected covariance together is bounded by a fixed constant times $N^6 b^{-2}A^2[q^{4t-6}+q^r/(1-q)]$. Each fixed mass derivative order $j$ multiplies this by at most a constant times $(V/b)^j$ at large $N$. In particular $4r/K_0>6+4j+p$ gives $o(N^{-p})$ error already at a fixed radius for the $j$th normalized raw derivative. The choices $r=\lceil L N/\log N\rceil$ and $r=\lceil N/\sqrt{\log N}\rceil$ give upper logarithmic rates divided by $N$ of $-4L/K_0$ and $-\infty$, respectively. The bounded October likelihood errors above decay on the faster $N\log N$ scale. To pass from raw errors to a mass ratio, write $e_P,e_D$ for their respective upper bounds in units of $Z_m^2$. If $|\widehat\delta^{(r)}|/Z_m^2>e_D$, the ratio error is at most

$$
 \frac{e_P+|P^{(r)}/\widehat\delta^{(r)}|\,e_D}
      {|\widehat\delta^{(r)}|/Z_m^2-e_D}.
$$

In particular physical precision of order $o(N^{-1})$ requires the displayed quotient to be $o(N^{-1})$. The local reduction supplies the two errors while the signed denominator margin still has to be proved.
