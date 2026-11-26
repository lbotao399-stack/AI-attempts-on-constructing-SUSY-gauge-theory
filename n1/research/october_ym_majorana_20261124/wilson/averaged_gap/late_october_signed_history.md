# The signed fermion integral through late October blocking steps

This calculation uses the ratio-three specialization of the October kernel. The [funded-calendar calculation](funded_october_clamped_sources.md) uses the published sequence of odd factors.

Use the [October ratio-three Majorana kernel and charge normalization][kernel] on the thermal fine torus. Let $L=3^j$ be the product of the $j$ blocking ratios and $V_j=(N/L)^4$ the number of terminal sites. Compare two measures on the *same* fine and coarse gauge histories. In both, integrate the final gauge field, keep every original October gauge transition and put the terminal fermion equal to zero in the clamped integral. The reference weight is the signed bare Wilson Pfaffian times the actual positive, history-dependent terminal contact determinant. No identification of successive independent gauge links with products of the original links is needed.

Write $Q_L=Q_j\cdots Q_1$ for the product of the actual contractions along the sampled history and $c_L$ for their matrix contact, in the notation of [the composed kernel][contact]. The normalized Gaussian transform at each fixed history gives
$$
c_1=0,\qquad c_{3L}=\tfrac13(I+Q_{j+1}c_LQ_{j+1}^\dagger),\qquad
\tfrac13I\le c_L\le\tfrac12I\quad(j\ge1).
$$
Indeed adjoining one step adds an independent normalized Gaussian contact $I/3$ and transports the previous one by $Q_{j+1}/\sqrt3$. This uses only spin-trivial charge-compatible real contractions. Completing the kernel at zero terminal field multiplies the bare fine integral by the positive scalar $\det(c_L)^{1/2}$ and adds the positive matrix
$$
L^{-1}Q_L^\dagger c_L^{-1}Q_L
$$
to $D_W(m)$. This contact and terminal determinant may vary with all the sampled intermediate fields. Formula (6) of [the source calculation][contact] gives the scalar including its orientation. The algebraic composition is valid at fixed history by the recursion above. The fine-connection geometry used for the source's subsequent gap estimates is not required here.

Take $\beta=4\log N/K$ with fixed $K>0$, and let $g=c_*/[2(1+\beta)]$ with $c_*>0$ from the [bare curvature estimate](../ward_ensemble/bare_wilson_plaquette_gap.md). Use bare masses $m\ge-g$. If $V_j=o(\beta^2)$, then on the true absolute clamped law the negative Pfaffian probability tends to zero faster than every inverse power of $N$. Every fixed set of $2q$ orthonormal fine source rows has absolute coefficient integral divided by the same signed clamped partition at most $g^{-q}(1+o(1))$, with relative error independent of $q$. The signed clamped and contact-weighted signed bare history measures, each with its own partition normalization, have difference tending to zero in total variation. The statements hold for arbitrary finite stiffnesses at all sampled levels. They include fixed terminal volume and growing blocking depth.

**Control before division by a Pfaffian.** Let $F_k(U)$ be the bare comasses, with $F_0$ the absolute charge-normalized bare Pfaffian and $F_k=0$ above the top degree. Write $r=6V_j$ and use the original Markov probability kernels for all the coarse gauge fields conditional on the fine field. Without the terminal determinant these integrate to one. Let $d\nu$ be the original Wilson gauge weight times this sequence of kernels, multiplied by $\det(c_L)^{1/2}$. At $12V_j$ terminal spin-color coordinates this scalar lies in $[3^{-r},2^{-r}]$. For the bare good event $\operatorname{Re}D_W(0)\ge2gI$ and its complement $\mathcal E$, the [unblocked box estimate](../ward_ensemble/bare_wilson_plaquette_gap.md) therefore gives simultaneously in $k$
$$
\int_{\mathcal E} F_k\,d\nu\le\varepsilon'\int F_k\,d\nu,
\qquad \varepsilon'=(3/2)^r N^4 4^{-\lfloor\sqrt{1+\beta}\rfloor^4/81}.
$$
On good fields $D_W(m)$ has real part at least $gI$ and $F_k\le g^{-k}F_0$. Thus $\int F_k\,d\nu\le g^{-k}\int F_0\,d\nu/(1-\varepsilon')$ whenever $\varepsilon'<1$.

Expand the additional terminal quadratic form inside the Berezin integral. In an orthonormal skew basis of the unitary terminal charge, its $r$ pairs have coefficients of modulus one. The pullback of each row through $c_L^{-1/2}Q_L$ has norm at most $\sqrt3$. The bilinears are even and each decomposable pair squares to zero. Choosing $k$ pairs therefore costs at most $\binom{r}{k}(3/L)^k$ against $F_k$. With $2q$ additional unit orthonormal fine rows the corresponding bound uses $F_{q+k}$, since the norm of the exterior product is bounded by the product of row norms. This expansion includes singular bare matrices.

Let $P$ denote the oriented bare Pfaffian and $P_L$ the oriented Pfaffian after adding the terminal matrix, both divided by the original fine charge Pfaffian. On the good event, the clamped matrix has real part at least $gI$ as well. Moreover $P_L\ge P=F_0$ there. In fact the ratio squared is the determinant of $I+H^{1/2}D_W(m)^{-1}H^{1/2}$ for $H=L^{-1}Q_L^\dagger c_L^{-1}Q_L$. The inverse of an accretive invertible matrix is accretive. Thus each eigenvalue of the matrix added to the identity has nonnegative real part. Its determinant after adding identity has modulus at least one, and continuity along the segment of positive updates fixes the Pfaffian sign. The oriented charge is positive by continuation in the bare mass on the same good event.

The $F_{q+k}$ bounds above imply that the exceptional absolute clamped $2q$-row integral is at most
$$
\frac{\varepsilon'}{1-\varepsilon'}g^{-q}(1+3/(Lg))^r\int F_0\,d\nu .
$$
The good clamped vacuum integral is at least $(1-\varepsilon')\int F_0\,d\nu$. Put
$$
\rho=\frac{\varepsilon'}{(1-\varepsilon')^2}(1+3/(Lg))^r .
$$
The negative clamped fraction is at most $\rho$. On good fields the clamped $2q$-row bound is $g^{-q}P_L$ by Wick compression. Hence its full absolute coefficient divided by the signed clamped partition is bounded by $g^{-q}(1+\rho)/(1-\rho)$ when $\rho<1$.

Finally the same expansion, omitting the empty subset, gives
$$
\int |P_L-P|\,d\nu
\le \frac{(1+3/(Lg))^r-1}{1-\varepsilon'}\int F_0\,d\nu .
$$
For $V_j=o(\beta^2)$, the logarithm of $\varepsilon'$ is at most $-c\beta^2$ eventually. Also $L=N/V_j^{1/4}$, so $r/(Lg)\le C(1+\beta)V_j^{5/4}/N\to0$. Therefore $\rho$ decays faster than every inverse power, and the last display is $o(\int F_0\,d\nu)$. The signed reference partition is at least $(1-2\varepsilon')\int F_0\,d\nu$, and the signed clamped partition differs by at most the displayed error. Dividing by both partitions proves convergence in total variation for bounded tests of the entire gauge history. The comparison retains the contact scalar in the reference. It concerns the stated late steps and bare mass window. The interacting critical mass and the connected source expansion over the intervening steps remain open.

[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[contact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md

[Independent AI scope review](october_terminal_deletion_review.md)
