# Probability of a local change of overlap index at the running coupling

Issue #305, adjoint overlap C14/C15, input main 08c8cc5dd2020acc178aabc9aa1cbc96610d812e. Li Botao, operator. OpenAI Codex, derivation. The [cellwise action theorem](cubical_index_action.md) yields a probability estimate for all fillings of a fixed exterior.

Use $N=32\cdot3^j$, $\beta=3\log N/\pi^2$. For a connected set of $M$ fine edges, with connection meaning sharing endpoints, fix every other edge. Let $R$ be the union of unit four-cubes containing at least one variable edge and $E_R$ the sum of their cell energies. Call the exterior fillable at energy $\eta$ if a completion on the closed collar has $E_R\le\eta$. All such completions have the same overlap index for sufficiently small $\eta$, as proved below. A change means that the actual field has an index different from this value. The event requires both fillability and the index change.

Take any fixed $0<\alpha<14/15$, set $\eta=(\log\log N)^{-1/2}$ at sufficiently large $N$ and consider **all** connected sets of at most $M_N=\lfloor\alpha\log N/\log\log N\rfloor$ edges, anywhere on the torus. Under the scalar gauge law of the first physical Majorana block, uniformly for $0\le m\le1$, the probability of at least one change satisfies
$$
 \limsup_{j\to\infty}\frac{1}{\log N}
 \log\mathbb P(\text{at least one change})
 \le -\frac75+\frac{3\alpha}{2}<0 .                                  \tag{1}
$$
The same bound holds for the original vacuum and the complete terminal insertion at positive masses with $M_N(1+|\log m|)^2=o(\log N)$, $m\le1$. For any prescribed family of translated shapes with sizes bounded by $M_N$, the **mean fraction** of unfillable translates tends to zero when each shape is sampled over all its translates. These claims retain the temporal antiperiodic line and actual source-dependent weights.

## Conditional integral

Write $\mathcal P$ for the faces containing a variable edge. Every such face belongs to four cubes in $R$ and has its full deficit in $E_R$. Faces outside $\mathcal P$ stay fixed. For two admitted completions $U,U_0$, the local numbers $q_K$ agree outside $R$. With the common grading sign and (2) of the cellwise theorem,
$$
 E_R(U)+E_R(U_0)\ge
 \frac{9\pi^2}{5}\left|\frac{\nu(U)-\nu(U_0)}{4}\right|,
 \qquad E(U)-E(U_0)=E_R(U)-E_R(U_0).                                 \tag{2}
$$
The first inequality uses the triangle inequality separately on both cell integrals over $R$. Two low fillings must have identical index when $2\eta<9\pi^2/5$. On an index change from a low filling the action cost is at least $9\pi^2/5-2\eta$. Existence of a low filling in a given index sector defines a measurable exterior event: the closed supported configuration space is compact, the gapped integer index is continuous there, and projection preserves compactness. The conditional comparison below holds on exteriors of positive conditional normalizer. It requires no measurable choice of the low filling.

For all $p\in\mathcal P$ at $U_0$ the chord is at most $\sqrt{2\eta}$. Vary each of the $M$ links in its Haar ball of chord radius $\beta^{-1/2}$. Each affected chord grows by at most $4\beta^{-1/2}$ by telescoping the unitary product. For sufficiently small $\eta$ and sufficiently large $\beta$ all these chords stay below $1/1920$, so every affected convolution weight is bounded below by a fixed positive constant by compactness and the [strict positive collar](quantitative_normalization.md); all unaffected factors cancel. Summing the change in half squared chords and using $|\mathcal P|\le6M$ gives
$$
 \sup_{\mathrm{ball}}\beta[E(U)-E(U_0)]
 \le C\sqrt{\beta M\eta}+CM .
$$
The Haar volume of the product of these balls is at least $(c\beta^{-3/2})^M$, from the smooth positive Haar density in a fixed exponential chart. Every affected convolution weight is bounded above globally by its value at identity by Cauchy–Schwarz. Thus the quotient of the high-index numerator integral by the low-ball denominator integral costs at most
$$
 (C\beta^{3/2})^M
 \exp\!\left[-\beta(9\pi^2/5-2\eta)+C\sqrt{\beta M\eta}
             +CM+\sup_{U,U'}|\log p(U)-\log p(U')|\right].             \tag{3}
$$
Here $p$ is the positive fermion factor of the specified law, the supremum ranges over admitted completions of the same exterior, and the Haar volume upper bound for the numerator is one. On the ball the gauge support and index are constant along radial paths from $U_0$. Formula (3) bounds the conditional probability of change, also if other fillings of the low sector have large energy.

## Dependence of the physical weights on the number of changed links

For the first-block scalar, $p=\operatorname{Pf}(C L_m)$, $L_m=D_m+Q_3^*Q_3$, in the original width-three block. Its inverse norm is at most 156 on the collar. The Wilson stencil difference between any two admitted completions has rank at most $CM$ and trace norm at most $CM$: each changed link affects two fixed-size hopping blocks. With $H$ its Hermitian kernel, the binomial expansion for $\operatorname{sign}H$ uses $H/7$ and powers of $1-H^2/49$, of norm at most $q=97/98$. Telescoping the powers at the two endpoints costs at most $CMnq^{n-1}$ in trace norm at order $n\ge1$; the leading-factor differences cost $CMq^n$. Summing gives $\|D'_m-D_m\|_1\le CM$. Each changed link enters only a fixed number of width-three paths, giving the same trace norm bound on the change of $Q_3^*Q_3$. Apply $|\det(1+X)|\le e^{\|X\|_1}$ in both directions to the determinant ratio and take its positive square root. This proves $\sup|\log p(U)-\log p(U')|\le CM$ uniformly down to zero mass. [First physical lift and its orientation](first_lift_index_fluctuations.md)

For the literal positive-mass vacuum take $p_m=\operatorname{Pf}(CD_m)$ with $\|D_m^{-1}\|\le1/m$. For a polynomial in $H$ of degree $l$, its difference from the same polynomial in $H'$ has range in the span of $(H')^v\operatorname{im}(H'-H)$, $0\le v<l$, by telescoping each power. The span has dimension at most $CMl$. Truncating the sign at binomial order $n$ costs $Cq^n$ in operator norm for both fields with degree $2n+1$. The singular value at rank $a$ of $D'_m-D_m$ is consequently bounded by $C\exp[-ca/M]$, uniformly at all lattice periods (enlarge $C$ for the first $CM$ values). Left multiplication by the fixed grading preserves singular values. The determinant bound by the product of $1+$ singular values, in both directions, yields
$$
 |\log p_m(U')-\log p_m(U)|
 \le \tfrac12\sum_{\substack{a\\\mathrm{singular\ values}}}
       \log(1+Ce^{-ca/M}/m)\le CM(1+|\log m|)^2 .
$$
For the last inequality split at $a=\lceil C'M(1+|\log m|)\rceil$, bounding the tail by its geometric series. For the terminal top weight, after the common positive scalar is canceled, its ratio to $p_m$ lies between $1$ and $(1+t/m)^{r/2}$ with the actual terminal shift $t=(bc_b)^{-1}$, contact $c_b=(1-b^{-1})/2$, $b=N/32$ and fixed rank $r=12\cdot32^4$. This costs an additional $(r/2)\log(1+t/m)$ in the oscillation. Under the stated mass condition $|\log m|=o(\sqrt{\log N})$, hence $t/m$ tends to zero. [Terminal determinant comparison](terminal_link_vanishing_mass.md)

## Count the shapes and the fillable exteriors

There are $4N^4$ possible initial edges. From any initial edge a depth-first traversal of a spanning tree in the bounded-degree edge adjacency graph uses at most $2M-2$ steps and visits the entire connected set. Thus the number of shapes of size at most $M$ including their locations is at most $4N^4 C^M$. Insert (3). The term $(3/2)M_N\log\beta$ divided by $\log N$ tends to $3\alpha/2$. The terms $M_N$, $\beta\eta$ and $\sqrt{\beta M_N\eta}$ are each $o(\log N)$. The remaining exponent is $4-(3/\pi^2)(9\pi^2/5)=-7/5$. This proves (1) in each stated measure, with the same conclusion for smaller size cutoffs satisfying the corresponding mass condition.

For a fixed shape its region has at most $8M$ cubes, since an edge lies in eight unit four-cubes. The average of $E_R$ over all translations of the shape is exactly $|R|E/N^4$. This identity includes the blocking offset by sampling all translations. Under the first lift the energy shell $\beta E\le A N^4$ fails with probability at most $e^{-cN^4}$ for some fixed $A,c>0$. At $0<m\le1$ the same estimate for the original vacuum follows from $p_m\le1$, $p_m\ge p_0$ and the lower massless partition in pure-gauge units; the terminal comparison transfers it throughout the assigned mass window. Since $E\le12N^4$, every such law has $\mathbb E E/N^4\le C/\beta$. The observed field itself supplies a low filling whenever $E_R\le\eta$. Markov's inequality therefore bounds the expected unfillable fraction by $CM_N/(\beta\eta)$, which tends to zero. [First-lift shell](first_lift_index_fluctuations.md) · [Vacuum shell](terminal_link_vanishing_mass.md)

The event in (1) tests changes supported on the indicated connected edges with a low filling of that same exterior. Bounding the original charged source integrals in units of the zero-mass vacuum still requires a comparison on the remaining fields and scales.
