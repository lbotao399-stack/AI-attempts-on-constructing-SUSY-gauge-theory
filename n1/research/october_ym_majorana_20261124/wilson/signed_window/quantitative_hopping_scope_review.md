# Signed finite-radius comparison at arbitrary real hopping amplitude

OpenAI Codex, native-route reviewer for Li Botao. The [two-sided susceptibility](two_sided_hopping_scale.md) and [finite-background estimate](quantitative_hopping_finite_background.md) hold on their stated microscopic wedges. Their methods also give a common explicit interval for every real compact background, including a continuum Dirac zero. In the original notation take $g^2=K/\log N$, $|m|\le C_0 g^2$ and $m\ge-d_0/2$ in the signed window. Fix the real amplitude $s$ and smooth compactly supported connection $A$. Write $k$ for the complex dimension of the square-integrable kernel of its continuum Dirac operator at $sA$. For $R\to\infty$ with $gR^5\to0$, the original real normalized source integral is eventually positive and

$$
\Gamma_N(sA;R)=\left[\frac{1}{12\pi^2}
\int_{\mathbb R^4}\sum_{\substack{\mu<\nu\\\mathrm{coordinate\ planes}}}
-2\operatorname{tr}_{\mathbf2}F_{\mu\nu}(sA)^2\,d^4x+\frac{k}{2}\right]\log R
+c(s,A)+o(1).
$$

The sum is over the six coordinate planes of the four-dimensional lattice. In particular $R=\lfloor g^{-1/5}/\log(1/g)\rfloor$ gives $\log R/\log\log N\to1/10$. At any fixed ratio $\rho>0$ the scale increment is the bracket times $\log\rho+o(1)$ in the sense that the error in the complete increment tends to zero. The physical length $R/N$ tends to zero.

**Two-sided comparison in moments.** Use the absolute vacuum probability, restrict to the positive good event $H_0>d_0 I$, and extend all restricted errors by zero off this event. Both endpoints in the source box have distance at most $C_A R+2$ from its common ordered tree root. The rooted-gauge face bound in the [one-sided calculation](quantitative_hopping_scale_interval.md) upgrades each link chord to $C\sqrt p\,g(1+|y|)$ in probability $L^p$ for $p\ge2$, by its one-face exponential moment and the same ordered plaquette slides. The scalar comparison uses the periodic inverse, including its constant-mode cost $b^4/(N^2\sqrt{d_0})$ for a unit row envelope on the radius-$b$ ball. This is absorbed in its nonconstant $Cb^3$ term for all radii $b\le C\lceil g^{-1/2}\rceil$. For each cutoff row or column in the two-sided identity, the positive scalar quadratic form in its absolute entries can be bounded in probability $L^{p/2}$ by taking the sitewise $L^p$ norms first. The square root of this form on the endpoint error is thus at most $C\sqrt{p g}$ in probability $L^p$, since $R\le g^{-1/3}$ and the mass term costs $|m|\log(2/g)$. The two endpoint errors on opposite sides of the accretive inverse cost $Cpg$ in $L^p$, by applying their individual bounds in $L^{2p}$. For the remaining term $E_xF_w$, convolution of the two free decays gives $C\sqrt p\,g[(1+|x-w|)^{-1}+(1+R)(1+|x-w|)^{-2}]$, and the cutoff annulus adds $Cg^{3/2}$. Consequently the original rooted compressed inverse $G_U$ and the free compressed inverse $G_0$ obey

$$
 \|1_{\rm good}(G_U-G_0)(x,w)\|_{L^p}
 \le C\left[pg+\sqrt p\,gR(1+|x-w|)^{-2}\right].             \tag{1}
$$

For the Cartan Hessian the single-link trace in its own endpoint frame has $L^2$ cost $Cg$, since every conjugated traceless color generator has zero flat one-link trace. In its prescribed common frame the cross bubble uses (1) at $p=2$ and the free $(1+|x-w|)^{-3}$ decay. The resulting double source sum costs $C(gR^3+g^2R^6)$ as in the two-sided theorem. Complementary two- and four-row minors on the bad event cost $C\varepsilon d_0^{-2}$ per term before summation, irrespective of zeros of the vacuum Pfaffian. The finite-background proof at $gR^{10}\log(1/g)\to0$ also uses valid absolute-good-event subgaussian bounds, the polynomial choice of Pfaffian branch, and the all-degree bad-event comass. Its final real logarithm is legitimate. The odd-source decay at larger distance applies to the separated odd rows covered by that estimate.

**Perturbation of the finite-background determinant.** Use the finite support box of dimension at most $C_A R^4$. The norm $S_2$ is its Hilbert–Schmidt norm and $S_1$ its trace norm. Squaring the displacement weight in (1) and summing costs $C\log(2R)$ for each fixed $x$. Minkowski in $L^{p/2}$ thus gives

$$
 \|1_{\rm good}\|G_U-G_0\|_{S_2}\|_{L^p}
 \le C\big[pgR^4+\sqrt p\,gR^3\sqrt{\log(2R)}\big]\le CpgR^4.       \tag{2}
$$

Write $V_U,V_0$ for the actual hopping variation and its free counterpart. Both have operator norm $C_{s,A}/R$ as each column and row has a bounded number of hops and the ordered external multiplier differs from the identity by $C_{s,A}/R$. In $V_U-V_0$ each varied hop also contains one original link chord, giving each entry $L^p$ cost at most $C_{s,A}\sqrt p\,g(1+R)/R$. Each column of $G_0$ has bounded counting $\ell^2$ norm, because the squared decay has exponent six in dimension four. Multiplying out the bounded number of entries in each column and summing squared column norms gives

$$
 \|1_{\rm good}\|G_0(V_U-V_0)\|_{S_2}\|_{L^p}\le C_{s,A}\sqrt p\,gR^2.
$$

On good configurations interpolate the two local charge-skew covariances and hopping perturbations linearly, from the free to the actual values. With the fixed charge factors canceled in their determinant product this gives $H(t)=[G_0+t(G_U-G_0)][V_0+t(V_U-V_0)]$, $0\le t\le1$. The operator norm of the second factor is bounded uniformly by $C_{s,A}/R$. Subtracting $H(0)$, (2) yields

$$
 \left\|1_{\rm good}\sup_{0\le t\le1}\|H(t)-H(0)\|_{S_2}\right\|_{L^p}
 \le C_{s,A}pgR^3.                                                  \tag{3}
$$

Let $M_h=I+H(0)$ where $h=1/R$. The [zero-mode lift](uv_hopping_zero_mode_lift.md) writes $M'_h=M_h+Q_hE_h^*$ with $k$ orthonormal columns in each of $Q_h,E_h$. The stabilized inverse is uniformly bounded. The limiting nonsingular gradient Gram matrix gives $\|[I-E_h^*(M'_h)^{-1}Q_h]^{-1}\|\le C_{s,A}R$. The exact inverse is

$$
 M_h^{-1}=(M'_h)^{-1}+(M'_h)^{-1}Q_h
 [I-E_h^*(M'_h)^{-1}Q_h]^{-1}E_h^*(M'_h)^{-1}.
$$

The second term has rank at most $k$ and norm at most $C_{s,A}R$. For any matrix $T$ in the source box, the trace norm of its product with the regular inverse costs at most $C R^2\|T\|_{S_2}$. For the exceptional part it costs at most $C_{s,A}\sqrt{k}R\|T\|_{S_2}$. In particular for $T=H(t)-H(0)$ the random envelope

$$
 X=1_{\rm good}\sup_{0\le t\le1}\|M_h^{-1}(H(t)-H(0))\|_{S_1},
 \qquad \|X\|_{L^p}\le C_{s,A}pgR^5                                \tag{4}
$$

holds without a $k$-dependent exponent of $R$. More precisely the exceptional summand alone costs $C_{s,A}pgR^4$. Any sharper $S_1$ bound for $T$ itself can replace the regular cost in (4).

**Relative Pfaffian, including large fluctuations.** On the good event let the local Pfaffian polynomial evaluated on the interpolated skew pair be divided by its value at $t=0$. Its square is exactly $\det[I+M_h^{-1}(H(t)-H(0))]$. The inequality $|\det(I+T)|\le e^{\|T\|_{S_1}}$ gives the absolute bound $e^{X/2}$ at every $t$. If $X\le1/2$, the convergent trace-log expansion on the unit operator-norm ball has magnitude at most $2X$. Continuity from $t=0$ fixes the square root to its trace-log value, and the deviation at $t=1$ from one is at most $e^X-1$. At $X>1/2$ it is bounded by $1+e^{X/2}$. The moment expansion of $e^{2X}$ and $j!\ge(j/e)^j$ show $\mathbb E e^{2X}=1+O_{s,A}(gR^5)$ under $gR^5\to0$, using (4) also to bound the first moment. Moreover $1+e^{X/2}\le C(e^{2X}-1)$ when $X>1/2$. Thus the expected good-set deviation tends to zero. This argument accounts for paths at which the local polynomial can change sign or vanish.

On the original bad set the [all-degree comass](sign.md) for its own unnormalized minor, followed by the finite hopping expansion, costs at most $\varepsilon\exp(C_{s,A}R^4[1+\log(2R)+\log(1/g)])$ in vacuum units. The positive free Pfaffian is at least $R^{-k/2}\exp[-C_{s,A}(1+R^4)]$ by the zero-mode lift. Their ratio tends to zero since $\varepsilon\le C_K\exp[-c_K(\log N)^2]$. The absolute and signed vacuum normalizations differ by $1+O(\varepsilon)$. The resulting signed source integral divided by its positive free value is $1+o(1)$. The seven ordinary traces in the [free source expansion](uv_hopping_nonabelian_source.md) give the curvature term and a finite constant, and $|\det_8 M_h|=h^k(c+o(1))$, $c>0$, gives the additional $k\log R/2$. This proves the stated accumulated and finite-step laws.
