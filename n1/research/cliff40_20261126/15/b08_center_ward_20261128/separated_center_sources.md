# Removing the connected center contribution from the unrestricted Ward rows

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), original Wilson–Majorana B08.3, input `f3d6f009d18e08076d9400348438d0d96288755c`. At $3\mid N$, $V=N^4$, $t=N/3$, use the original gauge coupling $g_N^2=K_0/\log N$ for any fixed $K_0>0$; thus $\beta=4/g_N^2$. The complete physical source has six one-history rows and the original two ordered independent histories. The theorem is uniform for
$$
u=\frac{g_N^2}{146279772979200},\qquad -u/2\le m\le1/2592 .
$$
The fixed positive endpoint and zero mass are included. The fixed negative endpoint lies outside this interval for all sufficiently large $N$.

At a given adjoint field choose any fundamental representative. Let $\xi_f$ be the relative plaquette sign on a face $f$ when the fundamental lift is drawn with its exact conditional Wilson weight. The Dirac matrix, every complementary Pfaffian and the original bare mass are constant on this fiber. In every ordered clover-leaf contraction replace the conditional mean of $\xi_f\xi_h$ by the product of the two conditional means, evaluated at the **same** adjoint field. Multiply by the two original leaf vectors. Changing representatives changes both corresponding signs and leaves the result invariant. Integrate the resulting rows over the original adjoint marginal, retaining its signed Pfaffian or complete cofactor, and form the two original ordered products. Denote the resulting raw numerator and determinant by $P^\sharp,\widehat\delta^\sharp$. For the unmodified one-history signed partition $Z_m$,
$$
\limsup_{N\to\infty}\frac{1}{(t-1)\log N}\log
\sup_{-u/2\le m\le1/2592}
\frac{|P-P^\sharp|+|\widehat\delta-\widehat\delta^\sharp|}{Z_m^2}
\le-\frac{16}{K_0}.
$$
The convention is $\log0=-\infty$. The same rate holds for every fixed order of real mass derivative of the physically normalized differences. The conditional one-face means can still fluctuate with the adjoint field and its fermion propagator.

### A sparse change of plaquette couplings

Let $S$ be any prescribed set of unoriented elementary plaquettes. Write $W_S$ for the Wilson weight with its coupling removed on exactly those faces, and $Z_{\rm A}(S)$ for the vacuum partition in the auxiliary spin structure antiperiodic in all directions. Slicing along any axis, let $A_j$ be the positive onsite Majorana and spatial Wilson operator in slice $j$, and let $K_j$ be the positive bond convolution for the next time step. The removed temporal weights have zero coupling, whose one-bond convolution is positive semidefinite. Cyclically factor the physical trace into $2N$ factors
$$
 A_j^{1/2}K_j^{1/2},\qquad K_j^{1/2}A_{j+1}^{1/2}.
$$
Schatten Hölder bounds its absolute value by the product of the $2N$ corresponding Schatten norms of order $2N$. Their $2N$th powers are the partition functions with the kinetic pattern of slice $j$ and the onsite pattern of slice $j$ or $j+1$ repeated uniformly. Repeating in all four axes retains previous translation invariances. Sampling the $2N$ choices uniformly at each step preserves the expected number of removed faces. At the final step each orientation is either completely removed or intact, hence the fraction of nonempty final patterns is at most $|S|/V$. The elementary thermal lower bound and unrestricted Pfaffian upper bound then give, also for odd periods,
$$
 \frac{|Z_{\rm A}(S)|}{Z_{\rm A}(\varnothing)}\le C(m,g_N)^{|S|},\quad
 C(m,g)=\left(\frac{8+m}{1+m}\right)^6 e^4
 \big[2\pi^2\max(1,24/g)^3\big]^4 .
$$
[Positive transfer, individual trace factors and mixed orientations](reviews/positive_sea_contours.md) · [Original normalization and single-plaquette estimate](../b08_relative_transport_20261128/plaquette_control/full_original_plaquette_control.md)

Let $P_{m,I}$ be the original complementary Pfaffian for insertion coordinates $I$, with $|I|=2l$. Set $b=m+u$, $\eta=N^4\exp[-1/(1016064u^2)]$, and $E_N=384N^3e^{-Nb/16}/b$. The following estimates require $g_N\le1$, $N>2\lceil u^{-1/2}\rceil+2$ and $\eta\le1/4$, which hold eventually. Under every removal pattern, every one-link conditional Wilson staple still has norm at most $6\beta$. Every coordinate minor still has angular degree at most four. The original disjoint microbox estimate therefore gives an exceptional set of absolute probability at most $\eta$ under each tilted vacuum and separately under each tilted nonzero absolute minor. On its complement all spin vacua are positive, the inverse norm is at most $1/b$ and the log vacuum ratios between spin structures have magnitude at most $E_N$. Applying this comparison to the tilted numerator before undoing its tilt gives
$$
\frac{1}{Z_m}\int W_S |P_{m,I}|\,dH
\le b^{-l}\frac{e^{2E_N}}{(1-2\eta)^2} C(m,g_N)^{|S|}.
$$
The denominator is the original signed vacuum on the original spin structure. [Tilted absolute source proof and angular input](reviews/tilted_absolute_sources.md)

### Two conditional center replicas

At fixed adjoint links take two independent lifts. Their disagreement plaquettes form an exact two-cochain modulo two. A connected component through $f$ is joined by faces of a common cube. If it misses $h$ and has fewer than $N^2$ faces it is closed and exact; a nonzero cohomology period would require a face in each of $N^2$ disjoint parallel coordinate tori. Interchanging the two lifts on this component reverses the replica difference at $f$, preserves it at $h$, and preserves the product of the two Wilson weights. The covariance in absolute value is therefore at most twice the conditional probability of a component through $f$ having size at least $k=\min(d_{\rm cube}(f,h)+1,N^2)$. For the physical leaves we can use the stronger threshold $k=4t-6$. In dual coordinates the component is a closed surface. A time slice through its vertical faces cuts out a nonempty closed spatial edge graph, with at least four edges. For leaves based $v=t,t\pm1$ layers apart, if $h$ of the two endpoint faces are dual horizontal squares, the time projection crosses at least $v+1-h$ integer slices along either possible arc, since $v\le N/2$. Each vertical face contributes to just one slice. Counting the endpoint squares gives $4(v+1-h)+h\ge4v-2$ faces. A unit-square prism between the two closest horizontal endpoint squares attains $4v-2$. A component with nonzero period already has at least $N^2$ faces. [Independent slice and winding check](reviews/tilted_absolute_sources.md)

There are at most $80^{k-1}$ connected $k$-face subsets through $f$. On each prescribed subset of disagreement faces the two physical Wilson energies sum **exactly** to $2k$. Bound its indicator by $e^{-\beta k}$ times the exponential of half the sum of the two tilted energies at coefficient $\beta$. Cauchy–Schwarz and equality of the two replica marginals reduce its integral to the one-replica tilted absolute source estimate above. Consequently
$$
\frac{1}{Z_m}\int W |P_{m,I}|\,
 |\operatorname{Cov}(\xi_f,\xi_h\mid\operatorname{Ad}U)|\,dH
\le 2\,80^{k-1} b^{-l}\frac{e^{2E_N}}{(1-2\eta)^2}
       [C(m,g_N)e^{-\beta}]^k .
$$
This controls the correlation lost by the replacement even on singular fields, since the raw source is polynomial. The unmodified absolute bound uses $S=\varnothing$. There are at most a constant times $N^3$ leaf pairs per one-history projection and every physical spin coefficient and fundamental leaf vector is bounded. Telescoping the products of the two independent rows gives the claimed rate since $C(m,g_N)\le C_{K_0}(\log N)^6$, $b^{-1}\le2/u$ and $E_N,\eta\to0$. [Exchange geometry](reviews/center_covariance.md) · [Independent pure Wilson chessboard proof](reviews/unrestricted_center_contours.md)

### Mass variation and October measurements

For a complex shift $z$ at a real reference mass in the stated window, expand the original on-site skew mass form in its original spin-color basis. Each site has twelve coordinates, at most $66$ independent skew entries, each bounded by one. Each Grassmann pair squares to zero and commutes with the other even pairs. Placing $j$ additional mass pairs in $P_{m,I}$ therefore uses at most $\binom{66V}{j}$ further coordinate minors, with unit bounds on their coefficients; overlapping insertions vanish. Both the center law and the Wilson action are independent of $m$. Summing the preceding absolute bounds term by term costs at most $(1+|z|/b)^{66V}$ in either one-history row. In particular
$$
\frac{|P(m+z)-P^\sharp(m+z)|+|\widehat\delta(m+z)-\widehat\delta^\sharp(m+z)|}
     {Z_m^2}
\le C N^6 b^{-2}\frac{e^{4E_N}}{(1-2\eta)^4}
 (1+|z|/b)^{132V}[80C(m,g_N)e^{-\beta}]^{4t-6}
$$
for all sufficiently large $N$. This is a polynomial comparison in units of the **real** reference vacuum. For $0<h<16/K_0$, on $|z|\le h b(t-1)\log N/(132V)$ its logarithmic upper rate is at most $-16/K_0+h$. On any closed contour there where the reduced numerator exceeds this error in absolute value, Rouché's theorem gives the same interior zero count for the two numerators. At a certified numerator zero the reduced determinant must exceed its error in absolute value to certify a regular physical ratio. On the smaller disk $|z|\le b\log(1+1/(2A))/(66V)$ with $A=e^{2E_N}/(1-2\eta)^2$, the vacuum expansion also gives $|Z(m+z)/Z_m-1|\le A[(1+|z|/b)^{66V}-1]\le1/2$. Division by $|Z(m+z)|^2$ then costs at most a factor of four.

At $z=0$ any fixed derivative only costs powers of $V/b$ by the same finite mass-pair expansion. Derivatives of the normalizer satisfy $|\partial_m^j Z_m|/Z_m\le C_j(V/b)^j e^{2E_N}/(1-2\eta)^2$ by $S=\varnothing$. Differentiating both normalization factors thus leaves the rate unchanged.

For the recovered October history, marginalizing the gauge output preserves these original marked integrals. For edge-disjoint terminal plaquettes and output volume at most $V$, a prescribed terminal class word has a rescaled likelihood within $2^{-8s}$ of one uniformly on the fine field after increasing its base frequency by $s$. At final stiffness $z$, start at order $\lceil8+2z+40\log_2 N\rceil$. Take $s=\lceil (1+1/K_0)N\log_2N\rceil$ in each history. Multiplication by these mass-independent likelihoods then contributes an error with smaller logarithmic rate, by the same untilted absolute coefficient bound. The normalized word vacua stay positive and their ratios to the unmarked vacuum in fair-word units tend to one. Co-translate the likelihood with the source when using origin averages. The marked integrals consequently have the same accuracy relative to the unmarked reduced adjoint calculation. [Recovered terminal noise estimate](reviews/october_class_bits.md)

For the one-face source interpretation, insert a Lie-algebra variation $H$ in one based fundamental plaquette $U_f$, replacing its half-trace by $\tfrac12\operatorname{Re}\operatorname{tr}(e^{sH}U_f)$. The derivative of the logarithm of the conditional Wilson sum at $s=0$ is $\beta\,\mathbb E(\xi_f\mid\operatorname{Ad}U)\tfrac12\operatorname{Re}\operatorname{tr}(H U_f)$. The mixed derivative at two distinct faces is the corresponding product of the two trace derivatives times $\beta^2\operatorname{Cov}(\xi_f,\xi_h\mid\operatorname{Ad}U)$. With $T_i=-i\sigma_i/2$, the leaf coordinate $-2\operatorname{tr}[T_i(U_f-U_f^{-1})/8]$ equals $-\tfrac12\operatorname{Re}\operatorname{tr}(T_iU_f)$, so two leaves supply a positive $1/\beta^2$ multiplying the product of the two forces. The derivative changes a plaquette source at fixed adjoint field. These identities retain the tree of transports to the actual bases of the clover leaves. The remaining physical calculation is the signed integral of the products of the first derivatives with the complete adjoint cofactors.
