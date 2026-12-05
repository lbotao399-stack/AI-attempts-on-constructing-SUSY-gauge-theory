# Charged fillings in units of the original zero-mass vacuum

Issue #305, C14. Li Botao, operator. OpenAI Codex, derivation. Inputs 09bcc4b9e13adf3b87fa1def93823c69703717c0 (cellwise action and conditional comparison) and 29ecb7cb6d831372c48e16f5044e3528880ffa21 (the [marked Wilson resolvent](blocked_sparse_source_exclusion.md)). The measure below has zero bare gluino mass. For the terminal top word use its actual positive integrand $T_b=c_b^{r/2}|\det(D+tP)|^{1/2}$ with $P=Q_b^*Q_b$, $t=(bc_b)^{-1}$, $c_b=(1-b^{-1})/2$, and fixed $r=12\cdot32^4$. Write $p=|\det D|^{1/2}$ and $Z_0=\int p\,d\mu_\beta$ for the ordinary thermal vacuum. Here $d\mu_\beta$ includes every original fundamental gauge factor.

Fix $A<\infty$ before the cutoff limit. For a set of $M$ variable fine edges let $R,E_R$ be as in the [conditional cell-action estimate](local_index_change_probability.md). Call a neutral reference a supported completion $U_0$ with
$$
 E_R(U_0)\le\eta,\qquad \|D(U_0)^{-1}\|\le AN,\qquad
 \sup_{\substack{e\,\mathrm{variable}\\ z\in\Gamma}}
 \|D(U_0)^{-1}\mathrm{chir}(z-H(U_0))^{-1}P_e\|_{\rm HS}\le A .       \tag{1}
$$
Here $P_e$ projects onto the spin and colour coordinates at both endpoints of $e$ and $\Gamma$ is a fixed contour around the positive Wilson band, at positive distance from both bands on the admitted collar. Invertibility gives $\nu(U_0)=0$. Let $\mathcal U_N$ be the set of fields of nonzero index admitting the same exterior as at least one such reference for a connected mask of at most $\lfloor\alpha\log N/\log\log N\rfloor$ edges. With $\eta=(\log\log N)^{-1/2}$ and $\beta=3\log N/\pi^2$,
$$
 \limsup_{N\to\infty}\frac{1}{\log N}
 \log\left(\frac{1}{Z_0}\int_{\mathcal U_N} T_b\,d\mu_\beta\right)
 \le -7/5+3\alpha/2<0,\qquad 0<\alpha<14/15.                        \tag{2}
$$
This bounds all possible admitted fillings on those exteriors, including changes of any number of terminal averaging paths. Multiplying by a bounded fine-gauge test and replacing $T_b$ in the numerator by the absolute value of any fixed terminal source coefficient costs only the [fixed terminal algebra constant](terminal_normalization_equivalence.md). In particular boundedness of the complementary top integral in vacuum units is equivalent to boundedness of the full top integral in those units.

## The Wilson perturbation on one mask

Take any two supported completions $U_0,V$. Let $\delta$ be their largest variable link chord and write $R_0(z)=(z-H(U_0))^{-1}$. The Wilson stencil gives $\|\Delta H\|\le C\delta$ since each shift is a direct sum of unitary edge transports followed by a permutation, and fundamental variations bound adjoint variations by twice their chord. Also $\Delta H=P_{\rm mask}\Delta H P_{\rm mask}$ with $P_{\rm mask}$ the projection on the union of endpoints, of rank at most $24M$. From the contour formula for the Wilson positive projection, the half normalization of $D$ and the two-endpoint resolvent identity,
$$
 D(V)-D(U_0)=\frac{1}{2\pi i}\int_\Gamma
 \mathrm{chir}\, R_0(z)\Delta H(z-H(V))^{-1}\,dz .
$$
If $L_0^{-1}$ obeys the marked column bound (1) with $L_0$ in place of $D(U_0)$, the squared Hilbert–Schmidt norm for $P_{\rm mask}$ is at most the sum of the $M$ squared bounds at each $z$, allowing repeated endpoints. The outgoing resolvent is bounded on the contour by the gap. Its product on the right with the finite-rank stencil has Hilbert–Schmidt norm at most $C\sqrt M\delta$. Hence
$$
 \|L_0^{-1}(D(V)-D(U_0))\|\le C A\sqrt M\,\delta,\qquad
 \|L_0^{-1}(D(V)-D(U_0))\|_1\le CA M\delta.                          \tag{3}
$$
The trace bound pairs the two Hilbert–Schmidt factors before contour integration. Each bound uses only the reference inverse, including when the outgoing $D(V)$ has a kernel.

## Compare two different integrands before normalization

For the numerator at arbitrary $V$ apply $|\det(1+B)|\le\exp\|B\|_1$ relative to $D(U_0)$ with $B=D(U_0)^{-1}[D(V)-D(U_0)+tP(V)]$. The source projection can depend on every changed edge. Its entire contribution costs at most $tANr\le C_A r$ for $b=N/32\ge3$. Thus $T_b(V)\le p(U_0)\exp(C_A(M+r))$ at all admitted $V$, including singular outgoing vacua. On the denominator product ball of radius $\beta^{-1/2}$ the ordinary relative vacuum matrix in (3) has norm at most $CA\sqrt{M/\beta}<1/2$ eventually, uniformly for the stated masks. The logarithm series then bounds the absolute log determinant ratio by $2\|B\|_1$. Consequently $p(V)\ge p(U_0)\exp(-C_A M)$ throughout that ball. The collar and its Haar volume obey the same bounds as in the conditional cell-action estimate.

Use the action cost $9\pi^2/5-2\eta$ from changing the index relative to the reference and integrate over the changed coordinates. At fixed exterior the **top numerator divided by the ordinary vacuum denominator** satisfies (3) of the conditional cell-action estimate with a log cost $C_A(M+r)$. The low reference need only exist: the bounds on both integrals compare to the same value $p(U_0)$. The exterior event is measurable by compact projection: the inequalities include a positive lower singular-value bound, and the contour supremum is continuous on that compact set. Integrate each inequality over the exterior, then sum over the at most $4N^4 C^M$ located masks. The same exponent calculation proves (2). Unaffected zero gauge weights give zero to both raw integrals.

## Charged references and changes to the terminal tree

For a supported reference of arbitrary index replace $D(U_0)$ in both inverse bounds of (1) by $L_0=D(U_0)+tP(U_0)$. Let the event now require a change from the common low-filling index, and use the normalized terminal top law on **both** sides. Its probability satisfies the right exponent of (2). Here the low-ball determinant must retain the varying $Q_b$ as well.

The actual composed averaging paths in each terminal cell lie on its [rooted spanning tree](fixed_block_data_charge_insertion.md). Let $T_v$ be the fundamental root-to-vertex path product for vertex $v$ and $T_v^0$ its reference. For each varied tree edge, in order of increasing depth use $T_v(T_v^0)^{-1}$ at its child as the new integration variable. For a fixed parent this is the old edge variable up to left and right Haar translations or inversion; the change is triangular and preserves product Haar measure. On an unchanged tree edge the discrepancy at the child equals its parent's, since both products append the same edge on the right. Restrict each new variable to the $\beta^{-1/2}$ ball at identity and each changed non-tree edge to its usual ball. Every path product then has chord difference at most $\beta^{-1/2}$, and each varied edge at most $2\beta^{-1/2}$, by recovering it from its two endpoint products. The disjoint-cell coisometry, Cauchy–Schwarz with the original normalized row weights, and $\|\operatorname{Ad}g-\operatorname{Ad}h\|\le2\|g-h\|$ give $\|Q_b(V)-Q_b(U_0)\|\le 2\beta^{-1/2}$. Flat seam factors are fixed. Consequently on the low ball the relative perturbation from $t[P(V)-P(U_0)]$ has norm at most $C_A/\sqrt\beta$ and trace norm at most $C_A r/\sqrt\beta$ by rank at most $2r$. For arbitrary numerator fillings its trace norm is at most $C_A r$. Apply (3) to the $D$ part and the same determinant and Haar estimates to finish the top-to-top comparison. This construction includes masks intersecting the terminal tree. The vacuum-unit conclusion in (2) uses a neutral reference.

## Nonempty reference classes

For any fixed smooth thermal neutral connection with a physical gap as in the [smooth spectral comparison](smooth_thermal_singular_values.md), its fine $D$ has inverse norm at most $CN$. For a [smooth detected charged seed](full_chiral_saturation.md), the nonzero singular values are bounded below by $c/N$ and $P_{00}\ge c'>0$ on $\ker D$. With $0,\perp$ denoting the kernel and its orthogonal complement, eliminating the block $tP_{00}$ leaves
$$
 D_\perp+t S,\qquad
 S=P_{\perp\perp}-P_{\perp0}P_{00}^{-1}P_{0\perp},\qquad 0\le S\le1 .
$$
These inequalities follow by minimizing the positive quadratic form of $P$ over the kernel coordinate. On the complement $\operatorname{Re}D_\perp^{-1}=1$. The inverse of $1+t S^{1/2}D_\perp^{-1}S^{1/2}$ therefore has norm at most one. The finite-rank inverse formula bounds $\|(D_\perp+tS)^{-1}\|$ by $\|D_\perp^{-1}\|+t\|D_\perp^{-1}\|^2\le CN$. The two block elimination factors have norm at most $1+\|P_{00}^{-1}\|$ and $(tP_{00})^{-1}$ has norm at most $CN$. Thus $\|L_0^{-1}\|\le CN$. All these inverse norm conclusions persist on a whole product ball of radius $c_0/N$ about the respective seed for sufficiently small fixed $c_0$: the Wilson-sign norm changes by $Cc_0/N$ on the gapped collar, while a terminal path of at most $4b$ links changes its product by at most $4bc_0/N$ and its contribution to $tP$ by at most $Cc_0/N$.

The uniform marked bound on those balls follows from the local chart and free marked-column calculation in [the physical link comparison](physical_patch_link_force_review.md). Explicitly, around either endpoint choose its smooth chart cutoff $\chi$ equal to one near that edge. For a site vector supported there let $y=\mathrm{chir}\,R_0(z)v$ and $y_f$ its free counterpart. The local Wilson resolvent comparison gives $\|y-\chi y_f\|\le C/N$. The free thermal $D_{1/N}^{\,f}$ has $\|(D_{1/N}^{\,f})^{-1}y_f\|\le C$ by the four-dimensional Fourier shell estimate. On the chosen patch,
$\|L_0\chi-\chi D_{1/N}^{\,f}\|\le C/N$ follows from the Wilson contour, the cutoff derivative, the positive mass perturbation at $1/N$, and $\|tP\|\le C/N$ when present. Apply $L_0^{-1}$ to the difference from the approximate solution $\chi(D_{1/N}^{\,f})^{-1}y_f$. Its residual is at most $C/N$, so the solution norm is bounded. The fixed endpoint rank gives (1). On all those product balls the face chords are at most $C/N$, hence $E_R\le CM/N^2$. These classes include neutral identity-link and detected charged exteriors on open sets. Their unrestricted probabilities under the massless integrals remain to be estimated.
