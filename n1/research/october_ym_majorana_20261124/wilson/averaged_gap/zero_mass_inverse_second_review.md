# Second review of the massless inverse moments of the second lift

Human operator Li Botao. Distinct OpenAI Codex AI scope review, 26 November 2026.

The extreme-value estimate and the removal of the finite-volume cutoff hold for the original two-block theory at exactly zero bare mass, with the final gauge field integrated. The positive density may be weighted by the absolute charge-normalized joint Pfaffian or by any nonzero full fine/intermediate complementary comass $F_k$. All constants in the probability estimate are independent of the source order.

**Reduction to two based rotations.** Denote by $s$ either the least singular value of $L_2$ or the least eigenvalue of its Hermitian part. The Hermitian part is nonnegative. On $s\le u$ choose a unit intermediate vector $y$ with $\operatorname{Re}\langle y,L_2 y\rangle\le u$; a right singular vector works by Cauchy–Schwarz. The original Schur lift $x=\sqrt3 L_1^{-1}Q_1^\dagger y$ obeys

$$
W+\|Q_1x-\sqrt3\,y\|^2+\|Q_2y\|^2
=\operatorname{Re}\langle y,L_2 y\rangle,\qquad
\|x\|\ge\sqrt3-\sqrt u .
$$

Here $W$ is half the full sum of squared covariant fine-bond differences. For $u\le(32N^5)^{-1}$ a fine site has norm at least $N^{-2}$. The scalar norm difference along a simple path of length at most $4N$ is at most $\sqrt{8Nu}\le(2N^2)^{-1}$. Thus every fine site has norm at least $(2N^2)^{-1}$. At a fixed site the two four-step loops in planes $01,23$ share no bonds. Telescoping their parallel transports gives a sum of squared residuals at most $8W$. Temporal seam signs cancel on each contractible plaquette. The stacked real color maps, tensored with the four-component spin identity, have the same least singular value $s_x$ as the original six-by-three color stack. Therefore $s_x\le\sqrt{32}N^2\sqrt u$; the draft's constant $8$ suffices.

**Exact Haar comparison.** Write the two imaginary quaternion parts as $v,w$. When $|v|\ge |w|>0$, put $n_1=v/|v|$, $n_2=w/|w|$. Since $\|(\operatorname{Ad}H-I)e\|=2|v\times e|$, the Gram matrix of the pair dominates $4|w|^2(2I-n_1n_1^T-n_2n_2^T)$. Its least eigenvalue is bounded below by

$$
4|w|^2(1-|n_1^Tn_2|)\ge
2\|w-(n_1^T w)n_1\|^2 .
$$

The two-coordinate projection of Haar probability on the quaternion sphere $S^3$ is uniform probability on the unit disk. Conditional on the first Haar holonomy, discard the length-ordering restriction after obtaining the necessary disk bound. The probability of this branch is at most $h^2/2$ for $s_x\le h$. The reverse branch has the same bound. Center-valued Haar quaternions have measure zero. The Haar probability for a pair is therefore at most $\min(1,h^2)$.

There are $M=\lfloor N/2\rfloor^4$ disjoint cubes of two fine sites in each direction. Each pair of based plaquettes provides two private links; all $2M$ have distinct supports. At fixed remaining links each of the chosen plaquette holonomies is a fixed left and right multiplication of one private link or its inverse. Thus the conditional product Haar law gives independent Haar holonomies. This holds for odd multiples of nine as well, on dropping the single terminal layer of sites in each odd direction.

**Change to the physical measure.** At fixed exterior and intermediate links, the unnormalized source tensor has degree at most 48 in each selected fine quaternion, uniformly in $k$. Its auxiliary-matrix proof deletes only marked physical slots, leaves all auxiliary slots, and preserves the original complementary Pfaffian and charge normalization. For each variable its tensor norm has supremum at most a fixed constant times its Haar integral. To see this, the restrictions of polynomials of degree at most 48 in fundamental quaternion coordinates are contained in the span of the $SU(2)$ matrix coefficients of spin $j/2$ for $0\le j\le48$. This follows by decomposing tensor powers of the defining representation. Its projection kernel has modulus at most

$$
\sum_{\substack{0\le j\le48\\\mathrm{representation\ degrees}}}(j+1)^2=40425
$$

by matrix coefficient orthogonality and the character bound. Convolution with the kernel reproduces each coefficient and so bounds the tensor norm by $40425$ times its integral without a factor for spinor dimension. Iteration in $2M$ variables costs $40425^{2M}$. The one-link interpolation in the draft supplies an alternative constant.

The global Wilson price has $6N^4$ terms and the first-noise price $4(N/3)^4$ terms, each bounded by two. The summed first tag probabilities equal one pointwise in the fine links. After removing common link normalizers the joint gauge density is bounded above by one and below by $\exp[-12\beta N^4-8b\beta(N/3)^4]$. Since $N^4\le81M$, the comparison costs at most $\exp[(972+8b)\beta M]$. It requires no lower bound on any genuine tag probability. $F_k$ appears on both sides of the relative comparison; exteriors with vanishing marginal contribute zero. Hence at either spectral edge and $0<u\le(32N^5)^{-1}$,

$$
\mathbb P_{F_k}(s\le u)\le
\big[32(40425)^2 e^{(972+8b)\beta} N^4u\big]^M .
$$

In particular the edge has no atom at zero. At a fixed $N$ this proof controls inverse powers $p<M$. At every fixed $p>0$ the condition holds for all sufficiently large $N$.

**Integrability.** Write the previous bound as $(e^{C_b(1+\beta)}N^4u)^M$. Choose $u_*=e^{-2C_b(1+\beta)}/(32N^5)$. The contribution of $[0,u_*]$ to the least-value inverse moment is at most

$$
\frac{p}{M-p}u_*^{-p}\left[\frac{e^{-C_b(1+\beta)}}{32N}\right]^M .
$$

It tends to zero at fixed stiffness and at logarithmic running. Between $u_*$ and $N^{-2}$ the expected spectral fraction is bounded by $\exp[-c_b\beta N^4]$, so its integrated contribution is at most $u_*^{-p}\exp[-c_b\beta N^4]$. For the least-value probability multiply this bound by the intermediate dimension $12(N/3)^4=972(N/9)^4$. The exponentially small term absorbs this dimension in both regimes.

Above $N^{-2}$ and below a fixed small $u_0$, the expected spectral fraction is bounded by $\exp[-c_b\beta/u^2]$. At fixed sufficiently large $\beta$ the inverse moments of the expected **normalized counting measures** are thus uniformly integrable as $N\to\infty$. Their inverse moments converge along each weakly convergent subsequence. At $\beta=4\log N/K$ choose $2c_b/(K u_0^2)>4$ so half the exponent absorbs the counting-to-minimum factor $12(N/3)^4$. This proves a uniform expected $p$th power of the inverse operator norm of $L_2$ and of its Hermitian part for every fixed $p>0$ and all sufficiently large $N$.

The signed-coupling Ward mass, inverse moments at arbitrary negative mass, and finite-volume exponential inverse moments do not follow from this power-tail estimate. The uncontrolled bare fine operator at zero mass is distinct from the sampled Schur operator studied here. [Counting bound](logarithmic_joint_tail.md) · [Joint source coefficients](logarithmic_joint_sources.md)
