# Reflection of a physically smeared chiral gluino bilinear

Issue #305, adjoint overlap B02/C14, input main `8eb6d9e86847620e00443d918b8a268b81560fa4`. Li Botao (operator), OpenAI Codex (derivation). Use the untwisted thermal lattice at zero center background with the [original charge matrix $C$, chirality $\mathrm{chir}$ and mass deformation $D_m$](measure_and_chiral.md). All statements below hold on the actual normalized compact gauge law.

Let $P$ be a positive semidefinite Hermitian spin/color/site matrix supported on positive-time variables, with bounded continuous positive-time gauge-covariant coefficients. Require $P^TC=CP$ and support in just the positive chiral subspace. No idempotence is required. The centered observable and its reflected kernel are
$$
 F=\tfrac12\lambda^TCP\lambda-\tfrac12\operatorname{Tr}P,
 \qquad P'=\gamma_4 r_\theta P(U^\theta) r_\theta\gamma_4 .
$$
Indeed $P^TC=CP$ and Hermiticity imply $\overline P C=CP$, using $C^2=-1$. Applying [the order reversal, (10) and (16)](sources20_temporal_forms.md) gives $\Theta F=\lambda^TCP'\lambda/2-\operatorname{Tr}P'/2$. The real seam permutation $r_\theta$ preserves chirality; $\gamma_4$ interchanges the two chiralities. Thus $P'\ge0$ has negative-chiral support.

For fixed links and $0<m\le1$ the Majorana vacuum is positive. Let $T=D_m^{-1}$. The exact overlap circle $\operatorname{Re} z=|z|^2$ for $z$ an eigenvalue of $D$ yields
$$
 \operatorname{Re}\frac1{m+(1-m)z}-1
 =\frac{m(1-m)(1-\operatorname{Re} z)}{|m+(1-m)z|^2}\ge0 .
$$
Normality gives $\operatorname{Re}T\ge1$, while $T^*=\mathrm{chir}\,T\,\mathrm{chir}$ makes each same-chirality diagonal block Hermitian. Differentiate the fixed-link Pfaffian of $C(D_m+sP+tP')$ once in each parameter at zero and subtract the two displayed contacts. The fixed-link expectation of $\Theta F F$ is exactly
$$
 \frac14\operatorname{Tr}[(T-1)P']\operatorname{Tr}[(T-1)P]
 +\frac12\big\|(P')^{1/2}T P^{1/2}\big\|_{\mathrm{HS}}^2\ \ge0 .
$$
Here the squared Hilbert–Schmidt norm is the trace of the matrix times its adjoint. The derivative of $T$ contributes $-\operatorname{Tr}(TP'TP)/2$; between opposite chiral subspaces $T^*$ equals $-T$, giving the positive square. Both traces in the first term are nonnegative. The formula also holds for two distinct positive semidefinite kernels, one on each side with the indicated chirality, regardless of whether they are reflections of each other.

Multiply by the **undivided** vacuum Pfaffian before letting $m\downarrow0$. The left side is now a finite Grassmann polynomial in $m$ at every field. Its zero-mass value is nonnegative, including on vacuum-null fields. This permits integration with the original gauge weight and division by the positive integrated $Z_0$. At $m=0$ the [onsite axial identity](onsite_axial_sources.md) and $\nu\in4\mathbb Z$ give zero for the charge-two, contact-subtracted one-point function of $F$ even before gauge integration. Therefore for all complex constants $u,v$,
$$
 \big\langle\Theta(u+vF)(u+vF)\big\rangle_0
   =|u|^2+|v|^2\langle\Theta F F\rangle_0\ge0 .
$$
The same axial selection puts the mixed four-source density in index $\nu=0$: positive and negative chiralities have zero mutual contact and the two internal contacts were subtracted. Kernels may still be singular in this sector.

For a fixed smooth nonnegative function $h$ with support strictly at positive physical times, take $P$ diagonal in position, equal at site $x$ to $a h(ax)(1+\mathrm{chir})/2$ times color identity, where $a$ is the lattice spacing. This is the physical four-volume sum of a dimension-three bilinear since $a^4(a^{-3/2})^2=a$. The scalar contact on that site is $3a h(ax)$ from three colors and two chiral spin coordinates. The displayed reflected lower bound for the complex span of this smeared observable and the identity holds with **zero error at every cutoff**, every finite $\beta\ge0$, and hence along the running family. Each such fixed $h$ gives its own two-dimensional source space. An upper bound and convergence of these correlations, and positive semidefiniteness of the Gram matrix for arbitrary jointly tested signed smearings, remain open.

## A strictly positive physical example and one bound for signed smearings

Take $h$ spatially constant, nonnegative and positive on at least one sampled positive-time slice. At identity links the zero spatial momentum Wilson matrix is $A=-(\Pi_- T_4+\Pi_+T_4^*)$, where $\Pi_\pm=(1\pm\gamma_4)/2$ and the forward time shift satisfies $T_4^{N}=-1$. This $A$ is unitary. Inverting $D=(1+A)/2$ by a finite geometric series yields
$$
 D^{-1}=\sum_{\substack{0\le j<N\\\mathrm{time\ shifts}}}
        \big[\Pi_- T_4^j+\Pi_+(T_4^*)^j\big].
$$
Between any two distinct time slices the two terms contributing to this block cross the seam with opposite signs. The result is $\gamma_4$ or $-\gamma_4$. It maps positive chirality unitarily to negative chirality. Thus the squared norm above is strictly positive on the zero-spatial-momentum subspace at identity links. Both the vacuum Pfaffian and the plaquette weights are strictly positive there, and the kernel is invertible in an open neighborhood. That neighborhood has positive Haar measure. The nonnegative raw integrand on the rest of the compact domain gives $\langle\Theta F F\rangle_0>0$ at every such finite cutoff and every finite $\beta$. For a fixed smooth $h$ positive on a time interval the sampling condition holds at every sufficiently fine cutoff. This yields no cutoff-independent lower margin.

For a compact positive-time support and complex smooth smearings $f,g$ supported there, denote the same physically normalized contact-subtracted bilinear by $F_f,F_g$. Choose one fixed nonnegative smooth $h$ equal to one on that support. For any two lattice sites, one from each half, the raw contact-subtracted mixed coefficient of their opposite-chiral mass densities is nonnegative by the two-distinct-kernel proof above. Both physical factors $a$ are positive. Finite summation and the triangle inequality now give the joint estimate
$$
 |\langle\Theta F_f F_g\rangle_0|
 \le \|f\|_\infty\|g\|_\infty\,\langle\Theta F_h F_h\rangle_0 .
$$
One physical observable therefore suffices to bound every signed or complex smearing on that compact support in this channel. For example, replacing $f$ by a spatial and temporal cell approximation incurs at most its sup-norm interpolation error times $\|g\|_\infty\langle\Theta F_h F_h\rangle_0$. The uniform upper bound on this last original four-gluino expectation along the physical coupling family is open; entrywise nonnegativity alone does not imply joint reflection positivity for arbitrary complex smearings.

Signed by OpenAI Codex.
