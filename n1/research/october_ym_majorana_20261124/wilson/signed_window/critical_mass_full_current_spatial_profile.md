# Full original clover rows at zero spatial momentum for every vanishing Wilson mass

On the original one-antiperiodic thermal lattice at $g^2=K/\log N$, $\beta=4/g^2$, and any real $m_N\to0$, let $f,h$ be deterministic spatial profiles with norm $\|f\|_2^2=\sum_{x\;\mathrm{spatial\ sites}}|f_x|^2$. Form a single original local clover–gluino row by summing its translates with profile $f$: it can be the full unsplit mass spinor, a stage-30 unsplit supercurrent component, the magnetic spectator, or a fixed spin projection or linear combination of these. Each curvature is divided by $g$. At any two separated time strips $3\le t\le N-3$, the physical signed pairing satisfies
$$
                       |C_{f,h}(t)|\le C\|f\|_2\|h\|_2 .               \tag{1}
$$
There is no spatial-volume factor. For every fixed $0<\tau<1/2$ and nonnegative integer $r$, at $\tau N\le t\le(1-\tau)N$ the $r$th derivative of the thermal continuation and the $r$th unit-step difference both obey
$$
       |\partial_t^r C_{f,h}(t)|+|\Delta_t^r C_{f,h}(t)|
                     \le C r!\left(\frac{C_\tau}{N}\right)^r
                                  \|f\|_2\|h\|_2                       \tag{2}
$$
for all sufficiently large $N$ at fixed $r$. In particular $f=h=N^{-3/2}$ gives the actual two projected *unsplit mass columns* of [the point-split Ward fit](../mass_root/separated_point_split_ward_mass.md), after the original $1/(3g^2)$ normalization and spin trace. This result is unconditional at the matched mass on the full signed ensemble.

**Kinetic part.** Use the exact [placement and full electric Casimir estimate](critical_mass_full_current_spin_tail.md). An annihilation kinetic row at site $x$ is a fixed sum of $c_x^jD_i^j(x)/\sqrt\beta$; $c_x^j$ is the canonical site gluino, the color $j$ is contracted, and $D_i^j$ sums the left outgoing and right incoming skew generators. Creation is its adjoint up to a fixed coefficient. For $x\ne y$ the underlying gauge generators commute, even on a shared oriented bond, where they are the commuting left and right actions. They commute with the fermions. Thus the odd rows at different sites have zero anticommutator with one another's adjoints by the canonical anticommutation relations. For one site both squares are bounded in quadratic form by $C/\beta$ times the sum of the incident link Casimirs, by Cauchy–Schwarz over finitely many site, spin and color terms and $\|c_x^j\|\le1$. For the full profile its anticommutator consequently has thermal expectation at most
$$
 C\sum_{x\;\mathrm{spatial\ sites}} |f_x|^2
   \sum_{e\;\mathrm{incident\ bonds}}\mathbb E_\rho[l_e(l_e+2)]/\beta
                                                   \le C'\|f\|_2^2 .
$$
Here $l_e/2$ is the physical one-bond spin in the kinetic-centered state $\rho=T^N/\operatorname{Tr}_{\rm phys}T^N$. Each positive ordering of the two smeared rows is bounded by their anticommutator. The same proof with the spin projector on each individual bond gives $o(1)\|f\|_2^2$ for the discarded row at any cutoff $\lceil A\beta\rceil$, fixed $A>0$, by the physical spin tail. The common finite-order moment bounds justify the calculation by finite spin truncation at each cutoff.

**Terms centered on the spatial slice.** In the [original relative Fock calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ffcf47e2378999c739d8c9805d4fd8bcd8c1861/n1/research/wilson_physical_flux_current/current_review.md), put $H_B=\det B\,\Gamma(B^{-1})$ and $L=\exp(-c^TA_{\rm can}c/2)$ so that $F=L H_B L^\dagger$. The common fiber unitary $U=F^{-1/2}L H_B^{1/2}$ conjugates *all* the spatially summed terms at once. In its frame the relative annihilation row $F^{-1/2}c_xF^{1/2}$ is $H_B^{-1/2}c_x H_B^{1/2}$, since $L$ commutes with $c_x$. It is linear in annihilation rows with a one-particle $B^{1/2}$ or $B^{-1/2}$ factor according to the row convention. Both maps are uniformly bounded because $1+m\le B\le7+m$. For arbitrary coefficients $a_x^j$ on a fixed spatial gauge field the norm of the resulting CAR combination is at most $C(\sum_{x,j}|a_x^j|^2)^{1/2}$. The adjoint ordering has the same norm.

The coefficients of the magnetic clover are bounded by $C/g$ times the sum of its finite original plaquette imaginary parts. Those of the scalar-staple part of the relative electric commutator are $C/\sqrt\beta$ times $D_i^j\log v$, where $v$ is the spatial Wilson weight. They are bounded by $C\sqrt\beta$ times the sum of the incident spatial imaginary parts. Each coefficient therefore has uniformly bounded squared mean in the actual spatially centered thermal state, by the one-slice plaquette bound. Taking $a_x^j=f_x$ times these coefficients in the preceding fiber inequality yields the two thermal squared-norm bounds $C\|f\|_2^2$, since the final sums of squared scalar coefficients are gauge multiplications and commute with $U$.

It remains to bound the purely Fock part of the electric commutator. In the common frame $U$, its unscaled relative derivative at $x$ is the sum of the following expressions, with $D$ the indicated incident gauge generator:
$$
 H_B^{-1/2}(L^{-1}DL)H_B^{1/2},\qquad
 \big[H_B^{-1/2}(L^{-1}DL)H_B^{1/2}\big]^\dagger,\qquad
 \operatorname{tr}(B^{-1}DB)I-
       \mathrm d\Gamma(B^{-1/2}(DB)B^{-1/2}).
$$
The electric row in this part is the product of the relative annihilation row and this even expression, or the adjoint product, with the scalar $C/\sqrt\beta$. The original $DA_{\rm can},DB$ have only finitely many nonzero endpoint entries adjacent to $x$. Also $L^{-1}DL=-c^T(DA_{\rm can})c/2$. Hence, apart from the bounded scalar coefficient $\operatorname{tr}(B^{-1}DB)$, the even expression is a fixed finite sum of products of two CAR rows based near $x$ and acted on by one-particle $B^{\pm1/2}$.

These one-particle factors have uniform exponential tails in graph distance even on arbitrary spatial links. For instance $\|I-B/8\|\le q<1$ for all large $N$ and the binomial series for either power, truncated at degree $r$, has uniform error at most $C(q')^r$ for fixed $q<q'<1$. Polynomials of degree $r$ have range $r$ since $B$ has range one. In each fixed gauge fiber the unscaled odd electric Fock row $Y_x$ is therefore approximated in operator norm by an odd CAR polynomial supported in the radius-$r+C$ neighborhood of $x$ with error at most $Ce^{-cr}$. Its coefficients can depend on all gauge links: at this stage they are multiplication operators, commuting with the fermions and with one another. The scalar derivative coefficient may thus be kept exact. Uniform bounds on the individual linear factors and the finite number of products make both $\|Y_x\|$ and the approximation constant independent of the spatial volume. Disjoint supported odd polynomials anticommute with one another's adjoints. Taking $r$ a fixed fraction of $d(x,y)$ gives
$$
                  \|Y_xY_y^\dagger+Y_y^\dagger Y_x\|
                                               \le C e^{-c d(x,y)} .
$$
The torus row sum of this bound is uniformly finite in three spatial dimensions. The Schur estimate for the scalar kernel then bounds the operator norm of the smeared anticommutator by $C\|f\|_2^2$. Restoring $1/\sqrt\beta$ only improves the bound. No locality of the full many-body square root $F^{1/2}$ is needed; its common unitary canceled before the fiber estimates.

Polar placement transports these squared-norm estimates to the kinetic-centered physical trace, as in the local source calculation, with each original half-step offset retained. For any components $X,Y$ at their respective times, their thermal pairing is $\operatorname{Tr}(\rho^{1-z}X\rho^zY)$, where $\operatorname{Re}z$ is the fraction of the full circle between these times. The transfer spectral expansion and Cauchy–Schwarz bound its absolutely convergent sum by $C\|f\|_2\|h\|_2$ uniformly for $0\le\operatorname{Re}z\le1$: the imaginary powers only contribute phases. This proves (1) and holomorphy in the open strip by locally uniform convergence of finite spectral truncations, using endpoint thermal quadratic norms. Cauchy's estimate at time-fraction distance $\tau/2$ from the boundary and integration along the $r$ unit steps prove (2). Spatial translation invariance identifies the two normalized constant-profile sums with a sum over the sink against the spectator at the origin. The point-split temporal supercurrent and mixing-current rows in the Ward *numerator* require their own link-centered insertion, beyond this unsplit result.

**All six original condition-RC amplitudes.** The separate [PR 75 prescription, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md) uses *unsplit* $S_0,T_0,\chi$ with the full unsplit $\chi(0)$ probe. At $t=N/3$ it defines $s_i,\tau_i$ by a central time difference of the first two row pairings, and $c_i$ by the undifferenced third, in spin projections $i=1,2$. It keeps the original bare clovers without dividing by $g$. Therefore (1)–(2), restoring $g$ per row, give
$$
   |c_i|\le Cg^2,\qquad |s_i|+|\tau_i|\le Cg^2/N,\qquad
   |b_i+m_N c_i|=|s_i|\le Cg^2/N .
$$
The last equality uses its exact separated Ward identity with $b_i$ the original $B_0$ amplitude. With both spin projections at this same sea mass and separation,
$$
 |s_2\tau_1-s_1\tau_2|\le Cg^4/N^2,\qquad
 |c_1\tau_2-c_2\tau_1|\le Cg^4/N .
$$
These are absolute signed estimates on the original RC numerator and denominator. A normalized bound on their quotient requires a lower estimate on the determinant. No point-split replacement enters these RC inequalities.

In fact the RC amplitudes satisfy the stronger probe-dependent inequalities
$$
 |s_i|+|\tau_i|\le \frac{Cg}{N}\sqrt{c_2},\qquad
 |s_2\tau_1-s_1\tau_2|\le \frac{Cg^2}{N^2}c_2,\qquad
 |c_1\tau_2-c_2\tau_1|\le\frac{Cg}{N}c_2^{3/2}.                     \tag{3}
$$
For detail use the [actual reflected transfer spin projections](critical_mass_projected_ward_slope_window.md). The sum of the probe's two nonnegative parity norms is $c_2(t)$, and $|c_1(t)|\le c_2(t)$. Pad the local source kernels symmetrically to a common bounded duration; keep the same centers when forming their time translates. In the transfer spectral expansion of the positive reflected norm of a source $X=S_0$ or $T_0$, with center separation $t$, a central unit difference on the kernel multiplies each matrix element by $\pm\sinh(\log(\lambda_i/\lambda_j))$ after restoring the common exterior factors. Here $\lambda_i,\lambda_j>0$ are the two physical transfer eigenvalues. Consequently its squared reflected norm at separation $t$ equals
$$
 \frac{C_{X,X}(t+2)-2C_{X,X}(t)+C_{X,X}(t-2)}{4}\le Cg^2/N^2 .
$$
The original undifferentiated spin-summed reflected autocorrelation $C_{X,X}$ obeys (2) with bare row scale $g^2$. This identity follows termwise from $(e^{2v}-2+e^{-2v})/4=\sinh^2 v$, including degenerate eigenvalues. Finite spin matrices in the two original traces have bounded norm in the reflected pairing. Weighted Cauchy–Schwarz over the same eigenstate pairs and spin components against the undifferentiated $\chi$ kernel gives the first estimate in (3). Its other bounds follow by multiplication. This tests the Ward numerator relative to the actual measured positive mass column even where that column tends to zero.
