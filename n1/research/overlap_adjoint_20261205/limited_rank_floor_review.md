# Ranked singular-value floors and the exact physical source profile

Issue #305, C14, adjoint overlap, input main `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`. Li Botao (human operator); independent internal AI review and physical-profile calculation by OpenAI Codex, `/root/phase_review`. Use the original thermal torus, positive massless Pfaffian $p_0$, physical coisometry $Q_b$ of block width $b=N/32$, and fixed terminal rank $r=12\cdot32^4$. The orthogonal projection $P$ from [the core construction](block_local_soft_space.md) contains the range of $Q_b^*$, with $F=1-P$, $S$ the massless Dirac Schur complement, and $a_F>0$ the normalized [discarded Pfaffian](local_retained_schur.md).

### Review of the unrestricted ordered floor

For $K=D$ or $S$ let $M_{r,s}(K)$ be [the ordered product](ordered_source_minors.md) with the first $r$ singular values floored at $s$, before taking their square roots. Put $s=\alpha/N$ for fixed $\alpha>0$. If there are more than $r$ exact zeros this vanishes; otherwise every singular value below one occurs in quartets. For a squared eigenvalue $0<u<1$ the two conjugate eigenvalues of the Ginsparg–Wilson operator have even individual multiplicities by chirality times the antiunitary. The index on the zero-center background is divisible by four; both chiral kernel dimensions are even and the local Schur map preserves them. Hence the zero multiplicity on either space is divisible by four. Equal positive quartet factors may be split at slot $r$ only in multiples of four because $4\mid r$. The contribution from singular value one is one for $s\le1$, including when the retained dimension is not divisible by four. Each floored quartet contributes $\max(u,s^2)$, each unfloored quartet contributes $u$. Thus the product is nondecreasing and convex in $s^2$: on each interval of fixed active set it is a nonnegative constant times a nonnegative integer power, and crossing a positive threshold adds a nonnegative jump of slope. The zero constant case also qualifies.

At $m=1/N$ the [compensated scalar](compensated_mass_sharp_constants.md) $g_{m^2}(u)$ is at least $u$ and at least $(3/8)[u+m^2(1-u)]\ge3m^2/8$. Therefore $M_{r,s}(D)\le G_3(m)$ at every field for $\alpha^2\le3/8$. The ordered-minor Ward-family source bound holds with this smaller floor: a surviving term of degree $l\le r$ loses at most $\max(1,32/\alpha)^{l/2}$ compared with its physical floor $1/b$. The finite noise contacts keep their original coefficients.

For the massless Schur comparison replace $D$ temporarily by $D+\epsilon1$, $\epsilon>0$, and use its own Schur complement and normalized hard factor, both continuous at zero. The full determinant factorization is then strictly positive. After dividing the floored product by the corresponding determinant modulus to the one-half power, the remaining multiplier is
$$
 \prod_{\substack{1\le i\le r\\\mathrm{ordered\ singular\ slots}}}
       \max(1,s/\sigma_i)^{1/2}.
$$
For the two positive regularized lists, inverse compression gives $\sigma_i(D+\epsilon)\le\sigma_i(S_\epsilon)$. The projected singular-frame estimate in [the inverse proof](block_local_compensated_review.md) bounds the opposite ratio by $(1-2\eta)^{-1}$ for every active fine slot with $\sigma_i(D+\epsilon)\le s$. Indeed the regularized squared fine operator is $(1+2\epsilon)D^*D+\epsilon^2$, so the selected vectors lie in the original band with $\sigma_i(D)\le s$. The leakage $\eta=C(s^2+L^{-2})/h\le C_\alpha\beta^{-3/2}$ holds on every admitted field with $L$ of order $\beta$. A singular value larger than $s$ on the fine list contributes one on both lists. Multiplying the at most $r$ comparisons and taking continuity of the *undivided* products gives
$$
 a_F M_{r,s}(S)\le M_{r,s}(D)
 \le (1-2\eta)^{-r/2}a_F M_{r,s}(S).
$$
The proof covers every vanishing denominator; only the positive regularized determinants were divided out. Integrating preserves both inequalities and the same positive vacuum normalization. This floor takes a supremum over possible source directions; its normalized bound is sufficient for the physical rows.

### A single floor using the actual source projection

The following profile retains exactly the physical rows. Use the terminal orthogonal projection $Q_b^*Q_b$ in the original [centered Pfaffian polynomial](terminal_quadratic_response.md):
$$
 F_D(x)=(1-x)^{r/2}
   \frac{\operatorname{Pf}\big(C[D+xQ_b^*Q_b/(1-x)]\big)}
        {\operatorname{Pf}(C)} .
$$
This extends polynomially through $x=1$ and to complex $x$ by finite rank. On the fine lattice $\operatorname{Pf}(C)=1$. Define $F_S$ by the same formula on $P$, using its bilinear charge pullback and the restricted physical coisometry $Q_b|_P$. The charge normalization makes it independent of basis. The positive top density is $[(1+b^{-1})/2]^{r/2} F_D(x_b)$ at $x_b=2/(b+1)$. The prefactor is bounded above and below by fixed positive constants at this terminal resolution. For every complex $z$,
$$
 F_D(z)=a_F F_S(z).
$$
The source perturbation has zero discarded and mixed blocks. Thus Schur elimination gives the identity for real $0\le z<1$ with the same $a_F$; polynomial equality extends it to all $z$.

Write $d=\dim\ker D$. If $Q_b$ misses a nonzero null vector, $F_D$ vanishes identically. Otherwise the pinned centered-polynomial formula gives $F_D(x)=A_D x^{d/2}\prod_{\lambda>0}(1+x^2\lambda^2)^{m_\lambda/2}$, where the product ranges over distinct positive frequencies of the compressed skew-Hermitian physical propagator on $(Q_b\ker D)^\perp$, $m_\lambda$ is its even multiplicity at $i\lambda$, and $A_D>0$ is the fine nonzero-mode product times the square root of the kernel projection determinant given in that formula. In particular $\sum_{\lambda>0}m_\lambda/2\le(r-d)/4$ by counting both signs. For $x>0$, set the physical floor equal to zero when the polynomial vanishes identically, and otherwise set it to
$$
 E_D(x)=A_D x^{d/2}
 \prod_{\substack{\lambda>0\\\mathrm{distinct\ positive\ frequencies}}}
         \max(1,x^2\lambda^2)^{m_\lambda/2}.
$$
This has an exact expression using just the finite-rank polynomial:
$$
 E_D(x)=
 \exp\!\left[\frac1{2\pi}\int_0^{2\pi}
     \log|F_D(xe^{i\theta})|\,d\theta\right],
 \qquad E_D(x)\le F_D(x)\le 2^{(r-d)/4}E_D(x).
$$
For a single factor, the angular mean of $\log|1+v e^{2i\theta}|$ is zero for $0\le v<1$ by the convergent logarithm series. For $v>1$ factor out $v$ and apply the same identity to $v^{-1}$. At $v=1$ the isolated logarithmic zeros are integrable, with the same zero mean from $\int_0^{\pi/2}\log(\cos t)\,dt=-(\pi/2)\log2$ (add its sine counterpart and use the double-angle identity). Thus its exponential is $\max(1,v)$. The inequalities use $\max(1,v)\le1+v\le2\max(1,v)$. Define the identically zero case directly. For $d=0$, $A_D=p_0$; the floor equals the massless weight whenever all *observed* frequencies satisfy $x\lambda\le1$, independently of unobserved fine frequencies.

The angular formula and the exact Schur identity give $E_D(x)=a_FE_S(x)$ fieldwise, including on vacuum-zero and invisible strata. Consequently
$$
 \sup_N\frac{\int a_FE_S(x_b)\,d\mu_\beta}{Z_0}<\infty
 \quad\Longleftrightarrow\quad
 \sup_N\frac{\int T_b\,d\mu_\beta}{Z_0}<\infty .
$$
Here $d\mu_\beta$ is the original gauge weight and $T_b$ the physical top density. By [terminal normalization equivalence](terminal_normalization_equivalence.md) this is necessary and sufficient for the entire unamputated terminal source algebra against bounded gauge spectators at this fixed resolution and volume. The equivalence gives neither the integrated bound nor uniformity across terminal resolutions. The complete C14 gate remains open.

### Realization by one positive finite-rank mass insertion

The same floor has a real positive Pfaffian realization for $0<x<1$. Keep $H=Q_b\ker D$ and let $K$ on $H^\perp$ be the compressed skew-Hermitian physical propagator in [the original formula](terminal_quadratic_response.md). On fields where $Q_b$ detects the whole kernel define the terminal operator $\Theta$ as $x1$ on $H$ and $f_x(|K|)$ on $H^\perp$, where $|K|=(K^*K)^{1/2}$ and
$$
 f_x(v)=
 \begin{cases}
 0,&xv\le1,\\
 \sqrt{x^2-v^{-2}},&xv>1 .
 \end{cases}
$$
Set $\Theta=0$ on the other fields. This Borel operator is gauge covariant and $0\le\Theta\le x1$. Both summands preserve chirality and the antiunitary. Since $|K|$ commutes with both symmetries, the fine mass insertion $Q_b^*\Theta(1-\Theta)^{-1}Q_b$ is a positive charge-compatible matrix of rank at most $r$. All its nonzero rows belong to the original physical row space. Its coefficient depends on the measured fine field.

With the original Pfaffian orientation the exact identity is
$$
 E_D(x)=
 \det(1-\Theta)^{1/2}
 \frac{\operatorname{Pf}\{C[D+Q_b^*\Theta(1-\Theta)^{-1}Q_b]\}}
      {\operatorname{Pf}(C)} .
$$
To verify the identity on detected fields, hold $\Theta$ fixed while adding $\epsilon1$ to $D$. The determinant lemma, strict accretivity and continuity of the positive Pfaffian along the mass perturbation express the right side as $p_\epsilon$ times the positive square root of
$$
 \left|\det\{1+\Theta[Q_b(D+\epsilon1)^{-1}Q_b^*-1]\}\right|,
 \qquad
 p_\epsilon=\operatorname{Pf}(C[D+\epsilon1])/\operatorname{Pf}(C).
$$
On $H$ the divergent block has leading part $x\epsilon^{-1}Q_b\Pi_0Q_b^*|_H$ with $\Pi_0$ the fine kernel projection and strictly positive coefficient. Its inverse is bounded by a field-dependent constant times $\epsilon$; the off-diagonal blocks remain bounded. On $H^\perp$ the Schur limit is $1+f_x(|K|)K$. Since $p_\epsilon/\epsilon^{d/2}$ tends to the product of the nonzero fine singular values to the one-half power, the singular block supplies exactly the original factor $A_Dx^{d/2}$. On a frequency pair the remaining factor is
$$
 [1+f_x(\lambda)^2\lambda^2]^{m_\lambda/2}
 =\max(1,x^2\lambda^2)^{m_\lambda/2}.
$$
An empty $H$ omits the residue. An undetected kernel has $p_0=0$, and $\Theta=0$ makes the right side vanish. Thus the positive mass identity includes all fields without a massless inverse in the Pfaffian being integrated.

The terminal projection and frequencies used to select this mass can also be computed on the local Schur space. Indeed $Q_b\ker S=Q_b\ker D$. For $w\in H^\perp$, $Q_b^* w$ is orthogonal to both kernels and belongs to $P$. Hence $u=D^+Q_b^*w$ solves $Du=Q_b^*w$, where $D^+$ denotes the inverse on the orthogonal kernel complement and vanishes on the kernel. Elimination gives $SPu=Q_b^*w$. The difference $Pu-S^+Q_b^*w$ belongs to $\ker S$, so applying $Q_b$ and compressing the output to $H^\perp$ annihilates it. This proves equality of the two terminal $K$ matrices on $H^\perp$ and of the selected $\Theta$. The normalized hard Schur factor then gives the exact positive mass transfer also directly. The construction provides a fixed-rank bound on the insertion. The spectral choice of its coefficient uses the full background.

### Independent disposition on the physical phase and count criteria

I checked [the terminal profile proof](terminal_profile_floor.md) at Git blob `d3cc4f8b58133c320180f3f02633e43608f52cd5`. For the $M$ roots $z_j$ of $z^M=-1$, evaluating their monic root polynomial at $1/v$ gives $\prod_j(1-vz_j)=1+v^M$, also at $v=0$ by continuity. The product is over the stated phases. None of these factors vanishes for $v\ge0$, including $v=1$. Their geometric mean lies between $\max(1,v)$ and $2^{1/M}\max(1,v)$. The centered polynomial's monomial $x^{d/2}$ has the same modulus at every phase. Charging at most $(r-d)/4$ factors proves (2). An exact resultant replay independently checked this phase product at each integer $1\le M\le12$.

For (3), the positive profile law exists because its integral is at least the original $Z_0>0$. With the strict count convention, $n_U=0$ implies $d=0$ and $\mathcal M_U=p_0$ almost surely on that event; a frequency exactly at threshold has factor one. If its mean is at most $1-\delta$, the probability of zero count is at least $\delta$ by integrality. Hence $Z_0/\int\mathcal M_U(\rho x_b)d\mu_\beta\ge\delta$, and dilation by $1/\rho$ costs at most $\rho^{-r/2}$ for the undivided profile. In the other direction, on $n_U(\rho x_b)>0$ either $d/2\ge2$ or a positive-frequency factor is strictly active at both strengths. Its ratio under dilution costs at most $\rho^2$, while every other factor is nonincreasing under dilution. Therefore $\int n_U(\rho x_b)\mathcal M_U(\rho x_b)d\mu_\beta\le (r/4)\rho^2\int\mathcal M_U(x_b)d\mu_\beta$. Dividing by the correct smaller-strength profile integral yields the stated uniform margin after selecting fixed $\rho$. Finally $c_b/(1-x_b)=(1+b^{-1})/2$ recovers the exact physical top-word prefactor. I accept the finite phase estimate, the equivalence of (3) to all bounded-spectator terminal coefficients at the specified resolution, and this normalization. The below-one count estimate over the actual gauge law remains open.
