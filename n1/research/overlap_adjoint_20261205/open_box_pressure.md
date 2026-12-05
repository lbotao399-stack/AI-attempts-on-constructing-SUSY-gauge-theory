# A pure-gauge pressure comparison in small link charts

Issue #305, adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex, calculation. Base `e05c189cb8ded6481b8436b9335dc703c5a62e45`. Take the original unit thermal torus $N=32b$, $b=3^j$, $V=N^4$, $\beta=4\log N/K_0$. Use $Z_1$ for the original pure gauge integral, since the oriented massive Pfaffian at mass one equals one. Remove its common scalar $e^{6\beta V}w(1)^{6V}$ throughout this proof, including in every numerator. Thus the elementary weight is $e^{-\beta\|1-U_\square\|^2/2}w(U_\square)/w(1)\le1$, with fundamental operator norm. The collar quotient is smooth near one, equals one at the identity and is nonnegative everywhere. [Original gauge law](gauge_weight.md).

Partition each coordinate ring into intervals of lengths between $L=\lfloor\beta^{1/32}\rfloor$ and $2L$, using $\lfloor N/L\rfloor$ intervals and adding the remainder to the last. Work at sufficiently large $N$. Gauge-fix the rooted increasing-coordinate tree separately in every product box. For an internal site its root path takes its coordinate steps in increasing order. Tree frames integrate to one; all other internal and crossing links have normalized product Haar measure. This follows by successive Haar translations and leaves all wrapping links in the integration. There are at most $CV/L$ crossing links and faces meeting them. The Gaussian comparison below is in this frame only, with all original configurations still in the upper integral.

For an internal non-tree link put $U_e=\exp X_e$ in the identity chart, and $X=0$ on the tree. Use its three real Lie-algebra coordinates in an orthonormal basis for the Euclidean norm $|X|=\|X\|_{\rm op}$ on traceless anti-Hermitian two-by-two matrices. Write $J_0$ for the density of Haar probability at zero in these coordinates, so the density in the chart is $J_0(\sin|X|/|X|)^2$. In a box let $B X$ be the ordinary oriented sum of link logarithms around each internal elementary face. Use for comparison the open box integral
$$
 G=\int \exp[-\beta\|B X\|_2^2/2]\prod_{e\ {\rm off\ tree}} J_0\,d^3X_e ,
$$
integrated over the entire internal real coordinate space. It is finite. For any non-tree edge the root path to its beginning followed by this edge is moved to the root path to its end by at most $6L$ adjacent coordinate interchanges. For the linear sum this expresses $X_e$ as a signed sum of at most $6L$ entries of $BX$. In particular $\|X\|_2^2\le CL^6\|BX\|_2^2$ by bounding each term by $\|BX\|_2$ and using at most $CL^4$ edges. For group products the same interchanges insert conjugated plaquettes. Thus each tree-gauged link chord is at most $6L$ times the largest internal plaquette chord. This argument uses open, simply connected boxes without internal winding.

## Upper comparison by open boxes

Dropping the crossing weights bounds $Z_1$ (with the common scalar removed) by the product of the open box integrals. In each box first keep the event where all internal face chords are at most $\beta^{-2/5}$. On this event all internal link logarithms have norm at most $d=C_0 L\beta^{-2/5}$ for one absolute $C_0$. For any links with logarithms bounded by $d$, expansion of the four exponentials on one face gives
$$
 \big|\,\|1-U_\square\|^2-| (BX)_\square |^2\,\big|\le Cd^3 .
$$
Indeed their ordered product differs from $1+(BX)_\square$ by a matrix of norm at most $Cd^2$, and the sum of the two chord norms is at most $Cd$. The Haar density divided by $J_0$ has log modulus bounded by $Cd^2$. The good contribution is at most $G\exp[C L^4(\beta d^3+d^2)]$.

The complementary open integral is at most $e^{-\beta^{1/5}/2}$ since at least one Wilson factor is that small and all other factors are bounded by one. To compare this additive error to $G$, restrict every non-tree $X_e$ to a ball of radius $\beta^{-1/2}$. On it $\beta\|BX\|_2^2\le CL^4$ and the volume is at least $\exp[-CL^4(1+\log\beta)]$. Since $L^4\le\beta^{1/8}$, for large $\beta$ the discarded integral divided by $G$ is at most $e^{-\beta^{1/5}/4}$. Multiplication over boxes yields
$$
 Z_1/[e^{6\beta V}w(1)^{6V}]
 \le \left(\prod_{\rm boxes}G\right)
        \exp\{CV[\beta d^3+d^2+e^{-\beta^{1/5}/4}]\}.              \tag{1}
$$

## Lower comparison after joining

Use the domain where all internal non-tree logs have norm at most $d$, internal links having an endpoint on a box boundary have logs of norm at most $\beta^{-1}$, and crossing logs have norm at most $\beta^{-1}$. This domain is star-shaped in the independent log coordinates. Each face crossing a box boundary uses only crossing links and links incident to boundary sites. Its Wilson exponent costs at most $C/\beta$. All collars on this domain are positive for sufficiently large $\beta$, and their total log loss from their central value is at most $CV d$ by smoothness. Relative to the product Lebesgue densities $J_0$ and the Gaussian internal weight the original gauge density on the domain is at least
$$
 \exp[-CV(\beta d^3+d+d^2+1/\beta)] .                               \tag{2}
$$

To bound the Gaussian mass of the domain in each box, temporarily multiply its normalized centered Gaussian by $\exp[-\beta^3|X_\partial|^2/2]$, where $X_\partial$ collects all internal non-tree boundary coordinates, at most $CL^3$ real coordinates. Their covariance is a principal submatrix of $(\beta B^T B)^{-1}$ and has norm at most $CL^6/\beta$. The exact mass of this multiplier is $\det(1+\beta^3\operatorname{Cov}(X_\partial))^{-1/2}\ge\exp[-CL^3(1+\log\beta)]$. In the resulting normalized Gaussian the coordinate variances do not increase and the boundary variances are at most $\beta^{-3}$, by diagonalizing the boundary marginal. A Gaussian union bound over the $CL^4$ coordinates gives probability at least $1/2$ to the required internal and boundary balls: use coordinate thresholds $d/\sqrt3$ and $\beta^{-1}/\sqrt3$. The respective Gaussian exponents are bounded below by $c\beta d^2/L^6\ge c\beta^{1/5}/L^4$ and $c\beta$. The multiplier is at most one, so the same mass times $1/2$ is a lower bound in the original Gaussian. Each crossing log ball costs at most $C(1+\log\beta)$ in negative log Lebesgue mass with density $J_0$.

Define the reference integral on the joined domain using the original internal Gaussian quadratic form and the product densities $J_0$, including those on the crossing logs. Summing the boundary losses and comparing with (1) shows that this reference integral is at least
$$
 \frac{Z_1}{e^{6\beta V}w(1)^{6V}}
      \exp[-CV\beta^{-1/40}].                                        \tag{3}
$$
Indeed $(1+\log\beta)/L\le C\beta^{-1/40}$, $\beta d^3\le C\beta^{-1/5+3/32}$, and the other terms in (1)–(2) are smaller. These bounds allow simultaneous refinement and weak coupling. They make no claim about the probability of a curvature cap of order $N^{-2}$. The [massless Pfaffian calculation](massless_relative_pressure.md) uses (2)–(3) with the original vacuum on this joined domain.

Signed by OpenAI Codex.
