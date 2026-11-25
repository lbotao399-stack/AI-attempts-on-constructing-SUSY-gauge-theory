# The full physical source profile through the complete scalar-mass interval

Take the unconditioned periodic native gauge theory with either gauge action and $Vg_N^2\ll Q_N\ll V$, $g_N^2=K/\log N$. Use the [original finite continuum rows, contact and exterior norm](massless_finite_source_macroscopic_profile.md), with output dimension $h_N=o(Q_N)$ and $g_N^2 h_N\log(1+t M_N^2)=o(Q_N)$ at fixed $t>0$. Allow $0\le m_N\le1$ and put $|\log 0|=+\infty$. If $g_N^2|\log m_N|\to\alpha\in[0,+\infty]$, the positively normalized complete source norm at that actual mass has joint good rate for $(Q_0/Q_N,E'/Q_N)$ at speed $Q_N/g_N^2$ equal to

$$
 \mu(T^4)+2\alpha\|\nu\|_{\rm TV}
                 \quad\text{on }\mu\ge 8\pi^2|\nu|,
$$

and infinite rate otherwise. At $\alpha=+\infty$ this means precisely $\nu=0$ and $\mu\ge0$ at finite rate, with rate $\mu(T^4)$. Each individual ordered coefficient with any bounded gauge spectator has the corresponding upper bound in total variation with the original vacuum partition at its mass, or with the strictly massless partition, as denominator. All lower bounds for the full norm use its degree-zero coefficient.

**Finite mass coefficient.** At positive $m$, the [original bordered Schur formula](../../../../gluino_source_mass_endpoint.md) gives the coefficient on $r$ ordered rows as the vacuum weight times the Pfaffian of the corresponding principal skew covariance with full matrix $F_N(\not D+m)^{-1}C^{-1}F_N^T$. Its norm is at most $M_N^2/m$ by anti-Hermiticity and the unitary charge conjugation. The determinant square therefore bounds the coefficient modulus by $\mathcal W(\not D+m)(M_N^2/m)^{r/2}$. With $P_{U,m}$ the full source polynomial, summation of its squared coefficients with the given exterior weight yields

$$
  1\le\frac{\|P_{U,m}\|_t}{\mathcal W(\not D+m)}
           \le (1+tM_N^2/m)^{h_N/2}.
$$

The logarithm of the right side multiplied by $g_N^2/Q_N$ vanishes for finite $\alpha$, since $1+tM_N^2/m\le(1+tM_N^2)/m$. Thus the unchanged [massive vacuum profile law](massive_unconditioned_charge_profile.md), extended by [boundary rank](physical_index_boundary_rank.md), applies both before and after positive source normalization. The massive and massless vacuum logarithmic normalizations differ by $o(Q_N/g_N^2)$ by the rooted Haar comparison. Exact prescribed massive charge sectors at finite $\alpha$ have the same pointwise transfer of their conditional rates, with their corresponding exact-sector normalization as in the massive theorem.

**All faster mass removals.** For $m_N$ with $g_N^2|\log m_N|\to\infty$, one eventually has $0\le m_N\le N^{-A}$ for each fixed $A>0$, also on sequences taking the exact-zero value at an arbitrary set of cutoffs. Uniformly for $m,b$ small the [massless restricted-subspace proof](massless_finite_source_macroscopic_profile.md) gives the stronger mass-dependent bound

$$
 \|P_{U,m}\|_t\le e^{C(V+h_N)}(1+tM_N^2)^{h_N/2}
                          [C(b+m)]^{(n(b)-h_N)_+/2},
 \qquad C(b+m)<1.
$$

Indeed for $D_m=2-4B(L+m)^{-1}B^\dagger$ the exact relation is $D_m B=2B(L+m)^{-1}(\not D+m)$. On the original massless right singular subspace through $b$, $B$ retains all its dimensions and has a fixed lower singular bound there; $\|\not D u\|\le b\|u\|$. The image is therefore a $Cb+Cm$ small subspace of the site block. Restricting by the $r$ lower-left rows again loses at most $r$ dimensions. All other bordered singular values on normalized rows and the lifted heat factor satisfy the same uniform bounds for small $m$ by the original gapped inverse and heat subtraction. This proves the displayed inequality including $m=0$.

At $b=N^{-A}$ the border estimate has the same arbitrary-$A$ suppressing exponent at a nonzero signed profile as the massless source upper. The global Haar and genuine massless-denominator bounds, the action tail, and the neutral-energy local upper then apply as in that proof. For the neutral-energy open lower, on the charge-zero vacuum the [original mass derivative](../../../../sector_mass_matching.md) gives $\mathcal W(\not D+m_N)\ge e^{-CVm_N^2}\mathcal W(\not D)$ including the exact endpoint. The complete norm dominates this massive vacuum coefficient on the same event. The [original massless neutral-energy lower](massless_vacuum_macroscopic_profile.md) consequently persists for all these sequences. It supplies also the full partition lower with zero scaled cost; the unrestricted border bound supplies its reverse. For individual coefficients use $|P_{U,m,I}|\le t^{-|I|/2}\|P_{U,m}\|_t$. Its logarithmic cost vanishes at this speed, also for varying subsets. This establishes the full interval and its infinite endpoint with the original physical row normalization.
