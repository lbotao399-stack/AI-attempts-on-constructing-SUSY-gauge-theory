# The fixed-size asymptotic separates even the massless even-flux vacua

Issue [1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), topology lane. OpenAI Codex with Renko6626 as human operator. Use the exact convention and pinned inputs of [FlatAnchor.md](FlatAnchor.md). In particular this is at vacuum angle zero. Take **one fixed even side** $N\ge2$ in all four directions, $V=N^4$, and vary only $\beta$ with bare mass $0\le m\le1$. These are mathematical estimates. The constants and the onset of the asymptotic may depend on $N$. This is not a bound with $N$ growing on the physical trajectory.

## Result

Write $Z_{B,m}$ for the original integrated unsquared Pfaffian and $b$ for the six periods of the external field. As $\beta\to\infty$ at fixed $N$, uniformly in $m\in[0,1]$,
$$
 \frac{Z_{B,m}}{Z_{0,m}}=
 \begin{cases}
 1 & b=0,\\
 \Theta_N(\beta^{-3/2}/\log\beta) & \text{28 noncut rank-two labels},\\
 \Theta_N((m+\beta^{-1})^2\beta^{-3/2}/\log\beta) & \text{7 nonzero cuts},\\
 O_N(m e^{-c_N\beta}) & \text{28 rank-four labels}.
 \end{cases}
$$
Here $c_N>0$. Thus the seven cut vacua at mass zero have ratio of order $\beta^{-7/2}/\log\beta$. The first line follows from the sign change of variables. For rank four the factor $m$ can be removed on both sides by taking the **first coefficient** at zero in the numerator. No odd massless vacuum is used for division.

A positive leading equivalent for rank two is in [RankTwo.md](RankTwo.md), using [the transverse lift](FlatAnchor.md). This note gives the denominator, rank-four bound and consequences. The logarithmic power in the untwisted pure integral is known. Compare [the pure central chart calculation §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/wilson_thermal_mass_root/README.md) and [its earlier temporal overlap application](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205/ward_mass_compact_residue.md). We give a direct tree-coordinate proof retaining the original four-AP Pfaffian and the entire convolution. No transfer of a Wilson-fermion normalization is involved.

## Denominator in tree coordinates

Put $t=\beta^{-1/2}$. For the untwisted plaquettes let $d=\max_p\|1-U_p\|$ in fundamental operator norm and $L=\frac12\sum_p\|1-U_p\|^2$. Strip off $e^{6V\beta}$ from the integral. The integrand becomes
$$
 e^{-L/t^2}\,p_m(U)\prod_p w(U_p),\qquad
 p_m(U)=\operatorname{Pf}(CD_m(U)).
$$
Here $w$ is exactly the smooth convolution without the Wilson exponential. The amplitude is bounded uniformly in $m$ and extends by zero off the support, since $0\le p_m\le1$ on the collar. At any central flat tuple its value is
$A_m=w(1)^{6V}p_m(\mathbf1)>0$.
This follows from center insensitivity, four antiperiodic meshes at identity, the explicit free singular square in [FlatAnchor.md](FlatAnchor.md), and the original sign orientation. Continuity near the tuple is uniform in $m$, and $\inf_m A_m>0$.

Fix a spanning tree in the nonwrapping cube, rooted at zero. Use the paths that successively increment coordinates in the order $1,2,3,4$ to reach any site. These monotone paths have the prefix property and give $V-1$ distinct tree edges. Set their links to one by rooted gauge change. Conditional on the tree variables the remaining links are translated independently on the left and right, so the integral of a gauge invariant scalar is exactly the product probability Haar integral on $3V+1$ remaining edges. Retain as four of these edges the closing wraps $Q_i$ of the straight coordinate loops at the origin. Write $U_e(Q)=1$ for nonwraps and $U_e(Q)=Q_i$ for each wrap in direction $i$. The other $3V-3$ edges are free variables.

For every edge one has
$$
 \|U_e-U_e(Q)\|\le C_N d,\qquad
 \|Q_iQ_j-Q_jQ_i\|\le N^2 d .
$$
Indeed appending an edge to the chosen path to its tail produces an ordered sequence with one appended step. Interchanging adjacent directions changes the ordered product by at most $d$, by unitary transport of a plaquette. Reorder the sequence to the path to its head, moving a full period in the appended direction to the beginning when wrapping. This gives the first estimate. Swapping two entire periods gives the second. Conversely at the exact seam assignment the only nontrivial plaquettes are commutators on double wraps.

Write $Q_j=q_j+v_j$ in unit quaternions with $v_j\in\mathbb R^3$ imaginary in the basis $I,J,K$. The commutator difference has norm $2|v_i\times v_j|$. Define $R=\max_i |v_i|$ and fix $0<\rho<1/2$. Use exponential coordinates $U_e=\exp(tY_e)U_e(Q)$ on all remaining $3V-3$ edges, omitting the antipode, a null set. Extend $Y$ by zero on the tree and the four distinguished wraps. With Euclidean length in the imaginary basis the product density for these edges is
$$
 \left(\frac{t^3}{2\pi^2}\right)^{3V-3}
 \prod_e\left(\frac{\sin(t|Y_e|)}{t|Y_e|}\right)^2 dY,\qquad |tY_e|<\pi .
$$
The path estimate gives $t|Y|\le C_N d$ by the chord-angle bound, absorbing the finite number of edges. Thus the exponential is bounded by $e^{-c_N |Y|^2}$. The region $R\le\sqrt t$ has $Q$-volume $O(t^6)$ since all four quaternions lie near signs. On $R\ge\rho$, fix an axis attaining $R$ and its imaginary direction $n$. Each of the other three imaginary parts has perpendicular component bounded by $C_{N,\rho}d$. In the chart on $S^3$ of perpendicular vector $z$ and circle angle for the remaining pair (real part, parallel component), Haar is $d^2z\,d\theta/(2\pi^2)$ for $|z|<1$. This follows by differentiating the parametrization with remaining radius $\sqrt{1-|z|^2}$. Splitting the exponential between these six coordinates and $Y$ bounds the contribution of both extreme regions by $O_{N,\rho}(t^{9V-3})$.

## The logarithmic annulus

For $\sqrt t<R<\rho$ use signed imaginary coordinates $Q_j=\sigma_j(\sqrt{1-|v_j|^2}+v_j)$, $\sigma_j=\pm1$. Absorbing each real-part sign into its imaginary coordinate preserves the lengths, the bounds and the Jacobian. Choose the unique largest row $\ell$ off a null set. Write
$$
 R=t^\lambda,\quad v_\ell=Rn,\quad
 v_j=R\xi_j n+(t/R)y_j\quad(j\ne\ell),\quad
 n\in S^2,\quad y_j\in n^\perp,\quad
 \xi_\ell=1,\ y_\ell=0 .
$$
There are sixteen choices of the real-part signs, $q_j=\pm\sqrt{1-|v_j|^2}$. The three other rows satisfy $\xi_j^2+(t/R^2)^2 |y_j|^2<1$. Their Lebesgue Jacobian together with the largest row is
$$
 R^2|dR|\,\big[R(t/R)^2\big]^3\,d\Omega(n)\,d^3\xi\,d^6y
 =t^6\log(1/t)\,d\lambda\,d\Omega(n)\,d^3\xi\,d^6y .
$$
For the four quaternions multiply by $(2\pi^2)^{-4}\prod_j |q_j|^{-1}$, bounded by a constant and tending to $(2\pi^2)^{-4}$ in the interior. By the commutator estimate $t|y_j|=|v_\ell\times v_j|\le C_N d$. Thus the rescaled integrand, after extracting the powers of $t$ and the logarithm, has an integrable majorant $C_N e^{-c_N(|Y|^2+|y|^2)}$ on bounded angular, longitudinal and $\lambda$ domains.

For each $0<\lambda<1/2$, $|\xi_j|<1$ and fixed $Y,y$, we have $R\to0$, $t/R^2\to0$ and the limiting configuration is central. Define
$$
 (\mathcal L Y)_{ij}(x)=Y_i(x)+Y_j(x+\hat i)-Y_i(x+\hat j)-Y_j(x)
$$
and let $s_i$ be the outgoing seam indicator. In the fundamental quaternion coordinates,
$$
 t^{-1}(U_{ij}(x)-1)\ \longrightarrow\
 H_{ij}(x)=(\mathcal L Y)_{ij}(x)+
 2s_i(x)s_j(x)\,n\times(\xi_i y_j-\xi_j y_i).
$$
Indeed the differential in $Y$ is evaluated in the central limit, giving the oriented sum. At $Y=0$ use
$[Q_i,Q_j]-1=(Q_iQ_j-Q_jQ_i)Q_i^{-1}Q_j^{-1}$,
with the group commutator on the left. The factor $Q_i^{-1}Q_j^{-1}$ tends to $\sigma_i\sigma_j$, which cancels the same factor in $Q_i Q_j-Q_j Q_i=2\sigma_i\sigma_j v_i\times v_j$. The product of two perpendicular corrections divided by $t$ tends to zero because $t/R^2\to0$.

Consequently, with $D=9V-3$, dominated convergence gives
$$
 e^{-6V\beta}Z_{0,m}= t^D\log(1/t)\,[C_N A_m+o_N(1)]
$$
uniformly for $0\le m\le1$. Explicitly
$$
 C_N=\frac{16}{(2\pi^2)^{3V+1}}
 \sum_{\ell=1}^4\int_0^{1/2}\int_{S^2}\int_{(-1,1)^3}
 \int_{\mathbb R^6}\int_{\mathbb R^{9V-9}}
 e^{-\frac12\sum_{x,i<j}|H_{ij}(x)|^2}\,
 dY\,dy\,d\xi\,d\Omega\,d\lambda .
$$
The two-dimensional perpendicular coordinates may use any measurable orthonormal frame. This coefficient is finite by the same majorant and positive since the integrand is positive. Uniformity follows by applying dominated convergence to the supremum of the amplitude error over the compact mass interval. In particular $\log(1/t)=\tfrac12\log\beta$. The logarithm comes from all interior annular scales, not just a ball about the identity.

A separate [determinant computation and check](FixedReview.md) evaluates this integral constant in terms of the ordinary scalar torus Laplacian.

## Comparison and exceptions

For rank two divide the equivalent in [RankTwo.md](RankTwo.md) by the preceding expression. In a cut class the flat Pfaffian is of order $m^2$ with a positive coefficient from the gapped complement, and its averaged quartic correction at zero is positive. Thus $m^2+\beta^{-2}$ gives the asserted uniform order. In a noncut class the flat massless Pfaffian is positive. For rank four no exactly corrected flat field exists by [the holonomy argument](FlatHaar.md). The corrected version of $L$ has a strictly positive minimum on the compact link space. On support $p_m\le m$ by A09 and the spectral mass law. Integrating, dividing by the untwisted lower bound and absorbing the polynomial prefactor into the exponential proves the remaining line. At $m=0$ the first-coefficient assertion follows by the right derivative at fixed $N,\beta$.

The difference also reaches a **normalized** observable. By [Transfer.md](Transfer.md), the full ordered microscopic numerator $G_B$ equals the vacuum at $m=1$. The rank-two equivalent at $m=1$ and at $m=0$ therefore gives
$$
 \frac{G_B}{Z_{B,0}}\ \sim\
 \begin{cases}
 1/p_0(\mathbf1) & b=0,\\
 1/p_0^{\rm fl} & b\ne0\text{ even, noncut},\\
 \beta^2/A_{B,N} & b\text{ a nonzero cut}.
 \end{cases}
$$
In particular the seven cut expectations diverge at fixed side while the corresponding untwisted expectation stays bounded. This is a growing-degree microscopic insertion as $N$ varies. In odd classes only its undivided version is used.

Hence for each fixed even $N$ there is a finite threshold beyond which $Z_{0,m}>Z_{B,m}$ for **all** nontrivial periods simultaneously and every $0\le m\le1$. At each fixed $N,m$ the difference is entire in $\beta$ by the bounded-trace exponential on a compact domain with $\beta$-independent amplitude. Its nonnegative real zeros are bounded and isolated, hence finite. For countably many even sizes and prescribed masses, any scalar trajectory parameter for which each $\beta_N$ is injective as a function of that parameter therefore admits at most countably many exceptional choices across all sizes and nonzero labels. This says nothing about a particular prescribed coupling at an exceptional value. There is no lower bound here on the separation for a chosen $\beta_N\asymp\log N$, no continuum weight limit and no strict ordering among all nonzero classes.
