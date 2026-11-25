# Quantitative reflected Ward denominators at negative critical-size Wilson masses

Li Botao, human operator. Independent calculation by OpenAI Codex. Use the original logarithmic Wilson trajectory $g^2=K/\log N$, $\beta=4/g^2$, $V=N^4$, the ordinary thermal partition $Z_m$, and the [three full reflected Ward sources](reflected_physical_ward_gram.md), normalized by their original $1/g$ clovers. Let $G_N(t;m)$ be their three-by-three reflected Gram at $t$ empty fine transfer steps, and $d$ their common fixed duration. All original compact links, both coherent halves and the signed physical vacuum are included.

Fix any $c>0$ and any $p>0$. For all sufficiently large $N$ there is a **single** real bare mass $m_N$ with
$$
 |m_N+c g^2|\le g^2\beta^{-p}
$$
such that at every disjoint gap $0\le t\le N-2d$, including each fixed nonzero physical time fraction,
$$
 e^{-C_{c,K,p}V\beta^{-35/32}}
 \ \le\ \lambda_{\min}(G_N(t;m_N))
 \ \le\ \lambda_{\max}(G_N(t;m_N))
 \ \le\ e^{C_{c,K,p}V\beta^{-35/32}} .                               \tag{1}
$$
In particular inserting the full physical Gram determinant costs $o(V/\beta)$ in the normalized logarithm even at these negative masses outside the original signed window. The same lower bound holds for the real two-spectator fit on real vectors and for its full third residual minimized over both fit coefficients. There is also an almost-everywhere statement at **unperturbed** $m_N=-c g^2$: for Lebesgue-almost every fixed $c>0$ all the absolute log eigenvalues are $o(V)$ along all large integer $N$, uniformly in the same time gaps. Along any fixed geometric choice such as $N=3^j$, (1) holds for almost every such $c$. The estimates control the pressure cost of the denominator; they do not determine the sign of its Ward numerator.

**Complex finite mass on the original two-gluino cofactor.** Write $Z_{F_1(z)}$ for the original pure-gauge integral reweighted by the comass of the unnormalized two-row Berezin tensor at a complex mass $z$. At $m=0$ let $A$ be the exact normalized massless free scalar tangent of [the signed vacuum response](signed_mass_vacuum_response.md). For each fixed $M$ and $|z|\le M/\beta$,
$$
 Z_{F_1(z)}/Z_0\le 2\beta\exp\{A V\operatorname{Re}z+
                C_M V\beta^{-9/8}(1+\log\beta)\}.                       \tag{2}
$$
Here $Z_0$ is the physical signed mass-zero partition, positive. To check (2) it is enough to consider the case $Z_{F_1(z)}>\beta e^{AV\operatorname{Re}z}Z_0$. The probability, reweighted by this positive comass, of $H_0<c_0/\beta$ tends to zero uniformly, with $H_0$ the Hermitian part of the mass-zero Wilson matrix and a sufficiently small fixed $c_0$. Indeed the [star and box gap](sign.md) used only the trigonometric degree of the tensor in a varied link, independent of the complex mass coefficients, and the norm triangle inequality. The event $E/V>32/\beta$, with $E$ the original Wilson plaquette energy, likewise has probability tending to zero. For detail, on $E/V\le\beta^{-1/2}$ the clipped trace estimate gives the uniform upper bound $V^{-1}\log F_1(z)\le f_0+o(1)$ with $f_0$ the pure-relative massless free pressure. It applies to the singular values of $(D_0+z)^\dagger(D_0+z)$: at each fixed clipping threshold their continuous polynomial trace approximants have the same massless flat limit, since $z\to0$ and the operator norms are bounded. Omitting one singular pair costs only a fixed logarithm at fixed clip. The pure probability of $\beta E>32 V$ is exponentially small at speed $V$ by the pure all-direction exponential moment used in [the real critical-mass comparison](critical_mass_sign_cost.md). On $E/V>\beta^{-1/2}$ retain half the pure action and bound the tensor by $10^{6V}$, giving a superexponential per-site bound. The assumed lower bound on $Z_{F_1(z)}$ and $V^{-1}\log(Z_0/Z_{\rm g})\to f_0$ make both upper costs negligible relative to $Z_{F_1(z)}$. These arguments work uniformly on the complex disk by the sequence criterion.

On the simultaneous good event put $G=D_0^{-1}$ and $v=1/\beta$. The skew matrix $C(D_0+z)$ has paired singular values also for complex $z$. Its cofactor comass times $v$ is bounded by $\det[(D_0+z)^\dagger(D_0+z)+v^2 I]^{1/4}$. Congruence by $G$ reduces the determinant relative to $P_0=\det(D_0^\dagger D_0)^{1/4}$ to the positive matrix
$$
 I+zG+\bar z G^\dagger+(|z|^2+v^2)G^\dagger G .
$$
Use $\log\det X\le\operatorname{Tr}(X-I)$ and $\operatorname{Tr}G\in\mathbb R$ by $\gamma_5$-Hermiticity. On this good event the [original zero-mass trace bounds](critical_mass_sign_cost.md) give $\|G\|_{\rm HS}^2\le CV(1+\log\beta)$ and $|(2V)^{-1}\operatorname{Tr}G-A|\le C\beta^{-1/8}(1+\log\beta)$. Thus $F_1(z)\le\beta P_0\exp[AV\operatorname{Re}z+C_M V\beta^{-9/8}(1+\log\beta)]$. Integrate on the good set, which contains at least half the total comass integral for large $N$. This proves (2) without dividing by any complex or negative-mass partition.

**A holomorphic determinant at the true physical gap.** Take the integer gap $t_*=\lfloor(N-2d)/2\rfloor$. Write $H_N(t;z)$ for the unnormalized original Gram, defined for complex $z$ by the original polynomial Berezin minors with the reflected source coefficients kept fixed. It is an entire matrix and equals $Z_m G_N(t;m)$ at real mass $m$. The fixed sources have only boundedly many clover paths and two Grassmann fields in each pairing, so on all backgrounds every unnormalized entry of the Haar integral is bounded in absolute value by $C\beta Z_{F_1(z)}$. Define the entire scalar
$$
 f_N(\xi)=\det H_N(t_*;\xi/\beta)\,
               Z_0^{-3}\exp[-3 A V\xi/\beta] .
$$
By (2) its log modulus on each fixed complex disk is bounded above by
$$
             B_N=C_M V\beta^{-9/8}(1+\log\beta).
$$
At zero mass the already proved [physical-time signed-window lower](reflected_physical_ward_gram.md) gives $\log f_N(0)\ge-o(N)$; this is more than sufficient since $N=o(B_N)$. All disk bounds apply on larger fixed concentric disks by choosing $M$ accordingly.

For completeness fix $R>0$ and bound the negative log on $[-R,R]$. Jensen's formula at radius $4R$ and the bound at zero imply at most $C_R B_N$ complex zeros in $|\xi|\le3R$, counted with multiplicities. Choose a radius $r\in(2R,3R)$ with no zero on its boundary. Divide by the finite Blaschke product on that disk with precisely the zeros inside it. The quotient has log modulus harmonic and at most $B_N$ on the disk, since the product has unit boundary modulus. At zero its log is at least $-o(N)$. Harnack's inequality applied to $B_N$ minus that harmonic function gives a lower bound $-C_R B_N$ on $[-R,R]$. A single disk factor has modulus at least $|\xi-z_j|/(4R)$ there, where $z_j$ is its zero. Thus
$$
 \log |f_N(\xi)|\ge-C_R B_N-
     \sum_{j\ {\rm disk\ zeros}}\log^+\frac{4R}{|\xi-z_j|},
                      \qquad |\xi|\le R .                              \tag{3}
$$
On any interval of length $0<\delta\le1$ the mean of each logarithm is at most $C_R+|\log\delta|$, by integrating the bound $\min(1,8R e^{-t}/\delta)$ on its normalized superlevel measure. There is therefore a real $\xi$ in any such interval inside $[-R,R]$ with log modulus at least $-C_R B_N(1+|\log\delta|)$. Also the measure where the sum in (3) exceeds $C_R B_N u$ is at most $C_R e^{-u}$ after increasing its constant. Indeed by Hölder over its $n$ factors the integral of the exponential of the sum divided by $2n$ is uniformly bounded: each remaining one-factor integral is bounded by the integral of $\max(1,\sqrt{4R/|\xi-z_j|})$ on the real interval. The case $n=0$ is immediate.

**Restoring the signed partition and all gaps.** For $|m|\le R/\beta$ the quantitative real signed mass response in [the critical sign-cost proof](critical_mass_sign_cost.md) gives
$$
       |\log(Z_m/Z_0)-AVm|\le C_R V\beta^{-35/32}.
$$
Its derivative computation from the actual site scalar cofactor applies on either real side of zero in the same shrinking interval; for the negative conclusions here only the negative side is needed. Choose the interval for $\xi$ around $-4c$ of width $\beta^{-p}$. Then $m=\xi/\beta$ obeys the required mass estimate, and $B_N(1+p\log\beta)\le C_{p,R}V\beta^{-35/32}$. Applying (3) at its selected real point and reinstating $Z_m$ gives the lower determinant at the central gap at this cost. The uniform upper on every gap follows directly from (2) and the physical partition bound; each Gram eigenvalue is bounded by its positive trace.

At fixed real $m$ the determinant is itself a positive transfer Laplace sum. Indeed the positive Gram is the sum over the transfer transitions and matched spins of positive weights $c_i x_i^t$ times rank-one matrices $u_i u_i^\dagger$. Exterior Cauchy–Binet expands its determinant with nonnegative coefficients $|\det(u_i,u_j,u_k)|^2 c_i c_j c_k$ times $(x_i x_j x_k)^t$. Finite spectral truncation and positivity justify passage to its convergent sum. Its log is convex on $[0,N-2d]$. A central value bounded below by $-D$ and endpoints bounded above by $D$ imply a lower bound $-4D$ throughout by the secant inequality across the midpoint (with a harmless fixed rounding constant). Determinant lower and trace upper then bound the smallest eigenvalue. This proves (1) simultaneously at every stated gap. The minimized residual is its Schur complement and is bounded below by the smallest eigenvalue, since its third coefficient is fixed at one.

Finally apply the exponential real-measure estimate after (3) with $u=3\log N$ and sum the exceptional lengths over all integers $N$. Borel–Cantelli and $B_N\log N=o(V)$ give the asserted lower for almost every fixed $c$ on each bounded subinterval. Their countable union covers $(0,\infty)$. On $N=3^j$ instead take $u=3\log(1+j)$; $B_N\log(1+j)\le C_R V\beta^{-35/32}$ there. The same normalization and temporal convexity finish the almost-everywhere assertion. The mass choices in (1) can approximate any specified negative tuning coefficient through arbitrary fixed inverse powers of $\log N$; a lower bound at every prescribed exact mass or a signed zero of the Ward numerator is still open.

**Sharper physical-time bounds.** The [rooted diagonal resolvent and physical normalization](critical_mass_anchored_normalization.md), (4)–(5), give the above complex determinant the smaller disk bound $B_N=C_R V\beta^{-3/2}(1+\log\beta)$. The real signed normalization at every target costs at most $C_R V\beta^{-3/2}(1+\log\beta)^2$. Hence the interval selection in (3) gives
$$
 \max_{0\le t\le N-2d}\max_{j\ {\rm Gram\ eigenvalues}}
  |\log\lambda_j(G_N(t;m_N))|
 \le C_{c,K,p} V\beta^{-3/2}(1+\log\beta)^2,
 \qquad |m_N+cg^2|\le g^2\beta^{-p}.
$$
For almost every fixed $c>0$ the same bound holds at the exact mass $-c g^2$ on any fixed geometric sequence of cutoffs. Along all integer cutoffs it holds at that exact mass with right side $C_{c,K} V\beta^{-1/2}(1+\log\beta)$. Indeed the two exceptional-set choices above multiply the smaller $B_N$ by $O(1+\log\beta)$ and $O(\beta)$ respectively. The upper bounds on the two endpoint traces and the lower bound on the midpoint determinant extend the resulting eigenvalue bounds to every gap as before.
