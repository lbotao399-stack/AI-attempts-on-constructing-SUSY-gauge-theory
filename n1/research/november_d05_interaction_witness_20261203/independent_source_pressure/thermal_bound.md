# A separated spatial-plaquette and scalar-mass response on the signed Wilson law

Local handoff for Renko6626, Issue #299, Wilson–Majorana D05. Derivation and exact check by OpenAI Codex, independent thermal-transfer lane. The scientific input is project main `496b64b7c802cf87e13431a8b22630ea45a352a2`. This is an upper bound for a specified family. A positive continuum lower bound on renormalized marks remains open. The [frozen gate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/milestones/catalog.md#L4670-L4691) requires D04, C16, scale normalization, independent Wick subtraction and fixed noncoincident tests.

## Original signed sources

Use the periodic spatial and gauge boundaries, antiperiodic Majorana time seam, gauge group SU(2), physical Gauss space, and ordinary signed thermal partition function of the original Wilson regulator. Take a periodic box of side $N$, $3\mid N$, $N\ge36$, $\beta_N=4\log N$, and $|m|\le1/2592$. Define $h_p=1-\mathrm{tr}_{\boldsymbol 2}(U_p)/2$ for one spatial elementary plaquette and $X_y$ as the measurement-side representative of a **positive bare mass shift** at a site. The underlying two-variable action deforms the gauge multiplier by $e^{t h_p}$ and $D_W$ by $s\Pi_y$, with the rank-twelve spin-color projector in the original four-component variables. Thus the $+s$ mark differentiates the full oriented Pfaffian polynomial. In the convention $e^{-\lambda^T C D_W\lambda/2}$ its Berezin insertion is $-\lambda^T C\Pi_y\lambda/2$. Replacing $e^{t h_p}$ by $e^{-t h_p}$ reverses the final mixed derivative. The plaquette source leaves the temporal kinetic kernel fixed.

Write $T=J^*J$, $S=JJ^*$, $Z=\operatorname{Tr}S^N>0$ and $\rho=S^N/Z$ on the physical space. In the frozen coherent coordinates on the measurement side,
$$
  X_y=d\Gamma(b_m^{-1/2}\pi_y b_m^{-1/2}),\qquad
  0\le X_y\le c I,\qquad c=6/(1+m).
$$
Here $b_m\succeq(1+m)I$ is the one-particle slice operator and $\pi_y$ is the rank-six coherent spin-color projection. The exterior-power derivative holds over the full mass cap by the stated lower bound on $b_m$. Spatial gauge multiplication commutes with $X_y$ on this side. Neither operator needs to commute with $S$. For two distinct cuts $r=1,\dots,N-1$ steps apart, coherent insertion and $JT^{r-1}J^*=S^r$ give the source derivative
$$
 C_{p,y}(r)=\partial_t\partial_s\log Z(t,s)|_{0,0}
  =\operatorname{Tr}(h_p\rho^{r/N} X_y^\circ\rho^{1-r/N}),
  \quad X_y^\circ=X_y-\operatorname{Tr}(\rho X_y)I .
$$
The centering uses the same signed denominator for both one-point functions. Dividing the Pfaffian derivative by the Pfaffian at each gauge field is unnecessary. In the trace $0\le\operatorname{Tr}(\rho X_y)\le c$, so $\|X_y^\circ\|\le c$. At $r=0$ the full mixed relative coefficient is $h_p X_y$ by differentiation of independent gauge and mass factors. The additional gauge–mass contact after the product is zero. Two mass derivatives on the same cut instead differentiate the middle exterior power. For frozen one-particle directions $H,K$, the second relative derivative is $d\Gamma(H)d\Gamma(K)-d\Gamma(HK)$, equivalently its self-adjoint symmetrization for Hermitian directions. The separated proof below takes one mass derivative.

The physical gauge-loop multiplication and same-cut contact are identified in the [canonical signed spatial response, lines 3–11](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_original_spatial_current_contact.md#L3-L11). The finite source coefficient and transfer powers come from the [local positive mass shift, lines 5–23](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_signed_local_mass_insertion.md#L5-L23), the [arbitrary-slice coherent source, lines 5–22](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_scalar_arbitrary_thermal_slices.md#L5-L22) and the [previous antipodal source domination, lines 5–24](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_antipodal_adjoint_marginal.md#L5-L24).

## Bound at each thermal separation

The earlier flux packet proves the same two-arc exponent for a temporal kinetic plaquette and a bounded gauge-invariant insertion, including a coherent bilinear. We apply its endpoint/midpoint interpolation to the spatial Wilson multiplier with the actual local mass shift, evaluate the constants from the simultaneous spatial pressure, and give a sharpness example with commuting slice sources. [Earlier thermal interpolation, lines 75–93](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/wilson_physical_flux_current/static_review.md#L75-L93).

The actual simultaneous spatial pressure controls the single spatial-slice expectation of the sum of all $3N^3$ spatial plaquette deficits by $102N^3/(5\beta_N)$. Space-time translations and cubic spatial symmetry identify their individual means. Consequently
$$
 0\le h_p\le 2I,\quad \mu=\operatorname{Tr}(\rho h_p)
 \le M_N=\min(2,34/(5\beta_N)),\qquad
 \operatorname{Tr}(\rho h_p^2)\le2\mu .
$$
Only the single-slice marginal is used here. The path-space Pfaffian weight can have negative sign. [Original full-cap domain and transfer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/november_majorana_transfer_20261201/simultaneous_spatial_tilt.md#L18-L35) and [pressure bound (15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/november_majorana_transfer_20261201/simultaneous_spatial_tilt.md#L230-L245).

Set $u=\min(r/N,1-r/N)$. The original-law centered mixed response obeys
$$
 \boxed{|C_{p,y}(r)|\le c\,2^{1/2-u}\mu^{1/2+u}
              \le c\,2^{1/2-u} M_N^{1/2+u}.}
$$
For a same-cut pair the commuting multipliers give the stronger bound $c\mu$. The antipodal bound $c\mu$ follows directly by positive order at $u=1/2$.

To prove the estimate, let $F(z)=\operatorname{Tr}(h_p\rho^z X_y^\circ\rho^{1-z})$. On $\Re z=0$, rotate $X_y^\circ$ by $\rho^{iv}$. Thermal Cauchy–Schwarz gives $|F(iv)|\le c\sqrt{2\mu}$. On $\Re z=1/2$, functional calculus and order give
$$
 -c\rho\le \rho^{1/2+iv}X_y^\circ\rho^{1/2-iv}\le c\rho .
$$
Trace against positive $h_p$ to obtain $|F(1/2+iv)|\le c\mu$. Hadamard's three-lines theorem between the two boundaries gives the formula for $0<r/N<1/2$. Hermitian adjunction and cyclicity give $F(1-u)=\overline{F(u)}$ for real $u$. The case $\mu=0$ follows directly by positivity on the support.

For trace-class endpoint control, first restrict to finite spectral projections $P_k$ of $\rho$ which increase to its support. Use $P_k h_p P_k$, $P_k X_y^\circ P_k$ and $P_k\rho P_k$, keeping the original centering. The complex powers have unitary imaginary parts on each restricted space. The strip function is bounded there by Schatten Hölder, uniformly in imaginary time, since the exponents for the two powers sum to one and $\operatorname{Tr}(P_k\rho)\le1$. Both boundary constants above continue to hold, by $(P_k h_p P_k)^2\le P_k h_p^2 P_k$ on that space. For real $0<u<1$ spectral truncations of $\rho^u$ converge in Schatten norm $1/u$, and likewise for the complementary power. Hölder passes the interpolated bound to the original trace. The genuine transfer on this cap also has zero kernel by its positive temporal convolution and invertible finite-volume spatial factors. No uniform inverse of $S$ is used. [Transfer injectivity, line 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_original_spatial_current_contact.md#L5).

## Fixed physical tests and the missing lower estimate

Let $G_N=\sum_p w_p h_p$ and take the mass direction $D_W\mapsto D_W+s\sum_y v_y\Pi_y$. Suppose every pair in the two supports has circular temporal distance at least $\epsilon N$, $0<\epsilon\le1/2$, at fixed physical period. By linearity and $M_N\le2$,
$$
 |\partial_t\partial_s\log Z_N|\le
 \|w\|_1\|v\|_1\,c\,2^{1/2-\epsilon} M_N^{1/2+\epsilon}.
$$
This covers genuinely disjoint smooth physical time slabs with a fixed positive buffer, with no coincident product or infinite-volume claim. Bounded total weights force this bare response to vanish. Even weights with product $o(\beta_N^{1/2+\epsilon})$ force vanishing. This obstruction costs the fixed physical *fraction of the temporal period* and does not give a uniform gain $\epsilon$ when the period grows with the buffer held fixed.

There is a second consequence if a physically normalized scalar mark $B_N$ already has bounded centered reflected norm on this trajectory. Put the gauge mark and scalar mark in opposite open thermal halves, with both compact supports a fixed physical distance from both reflection planes. In the physical transfer reflection pairing, Cauchy–Schwarz gives
$$
 |\langle G_N B_N\rangle_c|\le
 \|w\|_1\sqrt{2M_N}\,
       \big\langle \Theta B_N^\circ B_N^\circ\big\rangle^{1/2}.
$$
Indeed the reflected norm squared of a single centered spatial multiplier at arbitrary distance from a reflection plane is bounded by its equal-time thermal variance. In a spectral basis the positive summands are $|(h_p^\circ)_{ij}|^2 p_i^{1-\alpha}p_j^{\alpha}$; weighted arithmetic–geometric mean and interchange of $i,j$ give the equal-time upper bound. Apply the triangle inequality to the smeared gauge mark. This version places the entire physical scalar renormalization in a **separated**, same-hierarchy reflected norm. Its boundedness is an additional analytic input. It does not require a coincident scalar variance. For an original single gauge and single mass source, the first bound above is unconditional on the declared cap.

For spacing $a=L/N$, a smooth physical mass variation of engineering dimension one enters the bare dimensionless Dirac operator as $s\,a A(ay)$, before mass renormalization. Thus $v_y=a A(ay)$ has total absolute weight of order $a^{-3}$ on a four-dimensional test of fixed nonzero support. A physical mass-source renormalization factor multiplies this weight. Treating it as a bounded-total-weight direction would erase three powers of $a^{-1}$. Likewise a raw bounded-weight average of $h_p$ is distinct from a renormalized gauge energy-density insertion. The classical $a^{-4}$ normalization of a plaquette energy, its coupling normalization and its subtractions must be specified independently. Additive identity subtractions cancel in this mixed derivative. Gauge-dependent mixings require their own separated correlators and their Wick predictions. The bounds establish decay for the specified source classes and leave the sign and size of the correctly renormalized two-block response open.

## Sharpness of the information supplied by pressure and transfer

A finite transfer example separates the limitation of the inputs from any claim about the Wilson spectrum. Fix $0<\tau<1/2$, $k>0$, $k\ne1$, $0<\delta<1$. Take $D=\operatorname{diag}(1,\delta,k\delta)$, $\rho=D/\operatorname{Tr}D$, $v=(\sqrt\delta,1,1)^T$, $w=(1,1,-1-\sqrt\delta)^T$. Let $h,X$ be the orthogonal projections on these vectors. Both are positive contractions and $hX=Xh=0$. In fact
$$
 \mu=\frac{(2+k)\delta}{(2+\delta)(1+(1+k)\delta)},\qquad
 \operatorname{Tr}(h\rho^\tau X\rho^{1-\tau})
 =\frac{(v^TD^\tau w)(v^TD^{1-\tau}w)}
        {\|v\|^2\|w\|^2\operatorname{Tr}D}.
$$
The first numerator factor is asymptotic to $(1-k^\tau)\delta^\tau$, the second to $\sqrt\delta$. Subtracting the one-point product, of order $O(\delta)$, therefore gives
$$
 C(\tau)\sim \tfrac16(1-k^\tau)\delta^{1/2+\tau}.
$$
Either sign is possible by varying $k$. At $\tau=1/2$ a projection commuting with $\rho$, with $h=X$ and mean $\delta$, has centered covariance $\delta(1-\delta)$. Therefore the power in the bound cannot improve from just transfer positivity, the stated one-point bound and commuting positive slice multipliers. The construction uses a three-state Hilbert space, and makes no assertion about realization of these matrices by Wilson links.

From this directory run `python3 -I -B check_thermal.py`. The checker uses exact rational arithmetic for a representative $\tau=1/4$ family, verifies the cyclic identity and endpoint contact, the leading centered coefficients of both signs, and the endpoint norm inequalities on samples. It does not evaluate a Wilson path integral or prove the analytic interpolation by enumeration.
