# The joined electric contact between the original propagated currents

Use the cap, signed normalization and [slab moment bounds](electric_slab_moments.md) in the companion proof. The original $χ$, electric and magnetic clover–gluino marks are summed on a spatial slice with $N^{-3/2}$ on each side, so two marks retain the prescribed $N^{-3}$ normalization. A factor $\sqrt\beta$ in the estimates below measures a bare mark in units of its thermal size. The inserted physical operator and mass prescription are unchanged.

The [endpoint pressure argument](endpoint_maxwell_ward.md) supplies the Maxwell law and the unbounded one-link input for every mass sequence on the cap, including both constant endpoints. The arguments below first establish the result with their original vanishing-mass inputs.

## Physical word bounds at separated times

The [source identities][spatial] represent each full mark by finitely many native groups at their actual clocks. For the kinetic group the adjoint and direct squared forms of the $\sqrt\beta$-scaled mark are bounded by $C(1+\overline{C_e/\beta})$. Indeed the aligned leaf is $2/\beta$ times the spatial sum of constant CAR pins times the corresponding invariant Haar generators. The CAR anticommutator controls its square by the mean of $1+C_e$ before multiplying by $4/\beta^2$. Left and right actions and both coherent orders are included. The spatial Wilson force part of a scaled electric mark has squared form bounded by a constant times $\overline{\beta(1-q_P)}$ over the finitely many face orientations: its coefficient is the original logarithmic derivative of the spatial Wilson weight divided by $\sqrt\beta$, contracted with the bounded coherent linear pin. The scaled magnetic square has the same bound by the clover chord inequality. The fermionic force correction has bounded unscaled relative pin and exponentially local odd anticommutator before the bare $1/\beta$ factor. These comparisons are uniform on the cap by the bounds on the occupation matrix $1+m\le b\le7+m$ and on its finite-rank link derivatives. The estimates hold in each mark's physical frame. The polar unitary intertwines the two transfers; it carries each dominating operator together with its thermal state. Fixed fractional-step displacements are retained when summing the groups.

Write $M$ for one such scaled group and $Q$ for its positive squared-form bound, $MM^\dagger\preceq Q$. By equation (4) of the [slab proof](electric_slab_moments.md) and its spatial counterpart, $\omega(Q^p)\le C_p$ for every fixed $p$ in the appropriate frame. For $u>0$ with $p=N/u\ge2$,
$$
 \|T^u M\|_p^p\le \operatorname{Tr}(T^u Q T^u)^{p/2}
                   \le Z\omega(Q^{p/2}).
 \tag{1}
$$
First compare the eigenvalues of the two sandwiched positive operators. The last step is the Araki–Lieb–Thirring trace inequality. It also holds for the adjoint in its original orientation. Bounded cutoffs followed by convergence in the weighted Schatten norms justify the use of the complete electric groups. For example, projection onto finitely many transfer eigenvectors on either side converges in these ideals by (1) and density. No estimate of a nonsandwiched power of a sum of noncommuting operators is used.

Consider an ordered word of $s$ such broad spatial sources with cyclic spacings at least $\eta N$ before the bounded native displacements, for fixed $s,\eta>0$. In each term put the whole preceding heat gap $T^u$ with its mark and use (1), or subdivide the heat to keep $N/u\ge2$ and put the surplus in an unmarked Schatten factor. The reciprocal exponents add to one and cancel $Z$ exactly. For a bounded spatial profile satisfying $N^3\max_x |r(x)|^2\le C\|r\|_2^2$ the same form dominations hold with that profile norm squared, by the [ordered-source proof][words]. In the original bare units the resulting bound is
$$
 \left|\langle M_1^{\rm bare}\cdots M_s^{\rm bare}\rangle\right|
 \le C_{s,\eta}\,\beta^{-s/2}
       \prod_{\substack{1\le i\le s\\\text{spatial source profiles}}}\|r_i\|_2 .
 \tag{2}
$$
Bounded additional separated neutral insertions cost their norms. This improves the earlier $\beta^{-1}$ estimate for the fixed higher degrees of these broad source profiles. The bound on two original rows also gives $H(X,X)\le C/\beta$ in [the short-clock estimate](ward_short_clocks.md), since its two gaps exceed two steps and the two-source estimate of the same donor applies at those lags. Thus on the whole mass cap the actual integrated Ward numerator satisfies $|P_N|/Z_N^2\le C/[N^2\beta^2]$. Its negative endpoint requires a one-sided margin.

## Removing the physical energy filter at a quadratic root

Use two spatially translation-invariant half-histories at the same root. For one scaled mark let $D=T^a M T^c$, $a+c=N/2$, $a,c\ge\eta N$. The Hilbert–Schmidt square is normalized by $Z$. Write $V_e=1+C_e/\beta$ in the kinetic frame, and use the bar for its direction mean. Since the mark, heat powers and their spectral filters commute with spatial translations, cyclicity gives the exact equality
$$
 \|V_e^{1/2}D\|_2^2=\|\overline V_e^{1/2}D\|_2^2 .
 \tag{3}
$$
This uses the first power of $V_e$ in the trace. It does not identify nonlinear functions of a single link with those of its spatial average.

The [two-sided modular transfer proof][tail] now has an $N$-independent constant. Explicitly, $H=-N\log(T/\|T\|)$ on its support, and $M_{>R}$ is a smooth high-pass multiplier on the energy differences of $H$, vanishing on $[-R,R]$ and equal to one beyond $R+1$ in absolute value. Split into the two orientations. For $0<\epsilon<\eta/2$ shift the left and right heat lengths by opposite amounts $\epsilon N$, in the direction giving a Fourier multiplier $g$ with $\|\widehat g\|_1\le C_\epsilon e^{-\epsilon R}$. This bound follows by translating the cutoff profile and applying the $H^1$ Fourier estimate to the remaining exponential. With $a',c'$ the shifted lengths, $u=a'/2$, and $p=N/u$, the three factors in the Schatten bound are
$$
 \|\overline V_e^{1/2}T^u\|_p,\qquad
 \|T^u g(\operatorname{ad}_H)M\|_p,\qquad \|T^{c'}\|_{N/c'} .
$$
The first is at most $[Z\omega(\overline V_e^{p/2})]^{1/p}$, the second at most $\|\widehat g\|_1[Z\omega(Q^{p/2})]^{1/p}$ by (1) and unitary Fourier averaging. The last equals $Z^{c'/N}$. The reciprocal exponents sum to $1/2$ and $p$ is bounded in terms of $\eta$. Therefore
$$
 Z^{-1/2}\|V_e^{1/2}T^a M_{>R}T^c\|_2\le C_{\eta,\epsilon}e^{-\epsilon R}.
 \tag{4}
$$
The unfiltered scaled mark has a bounded norm in (3) by the same splitting. For a single group originally written with shifted powers the shifts are used before the estimate. A sum of these bounds handles the full mark with its original electric force and magnetic terms. Taking $R\to\infty$ in (4) is uniform in the cutoff and the entire mass cap. This pays the unfiltered external-source estimate in the [joined-root calculation][filtered] on these invariant histories. With only the right macroscopic collar the same bound holds for the negative-energy tail; with only the left it holds for the positive tail, by [the original one-sided identity][one]. The mixed pairing of two unrestricted histories below uses both collars.

## A scalar replacement on the actual signed histories

Now let $m_N\to0$ on the cap. For two (possibly different) scaled physical half-histories $D_1,D_2$ as above let $G=Z^{-1}\operatorname{Tr}D_1^\dagger D_2$. For inserting a one-link scalar $S_e$ replace the middle identity by $S_e$ in that trace. Spatial invariance replaces it exactly by $\overline S_e$, also for a signed mixed reading. If $\|\overline S_e-s_0\|_{L^p(\omega)}\to0$ for every fixed $p$, then the difference from $s_0 G$ tends to zero. Indeed apply the proof of (4) without filtering, using $|\overline S_e-s_0|$ in place of $\overline V_e$ and its polar sign between the two weighted histories. Both factors have vanishing normalized Hilbert–Schmidt bounds. The same reasoning works for an ordered word separated from the root and between its marks by fixed positive fractions of the period: assign positive heat portions to both sides of the root and apply (1) and Hölder to the remaining factors.

In particular $C_e/\beta$ at the root reads $3G/8+o(1)$. For the literal color-summed pair on the *same* kinetic plaquette, let $w$ be the imaginary quaternion vector of that plaquette. The [original kinetic identity][joined] gives its full relative mark
$$
 \beta R_\ell=-4C_e/\beta+3Q_\ell,\qquad
 Q_\ell=\ell/\beta+I_{\ell+2}(\beta)/I_{\ell+1}(\beta),
 \qquad d=\ell+1 .
$$
The two adjacent Bessel bounds in [the pressure proof][pressure] imply
$1-5/(2\beta)\le Q_\ell\le 1+(d+1/2)^2/(2\beta^2)$.
By (4) of the companion proof, $\|\overline Q_\ell-1\|_{L^p}\le C_p/\beta$ throughout the full mass cap. Hence the true spatially averaged $\beta R_\ell$ tends to $3-4(3/8)=3/2$ in all fixed thermal $L^p$ on a vanishing-mass trajectory. If $G^{\rm bare}$ uses the two **bare** clover sources and $G_{w^2}^{\rm bare}$ inserts $\sum_i w_i^2$ at the specified empty midpoint step, their exact normalizations give
$$
 \boxed{\quad\beta^2G_{w^2}^{\rm bare}-\tfrac32\beta G^{\rm bare}\longrightarrow0.\quad}
 \tag{5}
$$
The application uses the actual heat lengths on either side of the inserted step and both physical histories in the same frame. No mark collides with the root. For separately neutral histories, Haar twirling at the base of the link replaces two same-endpoint generators $J_e^iJ_e^j$ by $\delta^{ij}C_e/3$ on the physical space (the identity matrix here is the invariant Euclidean metric of the generator basis). Likewise the tensor $w_i w_j$ gives one third of the traced contact in its diagonal entries. A color-carrying spectator at that vertex changes these twirls.

There is a signed mixed-link check on (5). At one site sum the outward Hermitian electric generators from its six incident bonds. Gauss invariance identifies this sum on a physical vector with minus the Fock color generator at that site; the gauge and matter generators commute. The squared matter charge has norm at most $2(2+1)=6$ since the two spin species each contribute exterior powers of the adjoint. On the physical space the sum over the fifteen unordered, distinct incidences of the scalar products of outward generators equals half the squared matter charge minus half the sum of the six link Casimirs. Dividing by $\beta$ and taking the spatial mean therefore sends this **sum** to $-9/8$ in all fixed thermal $L^p$, with the same replacement in mixed histories. The bounded matter term commutes with the link Casimirs. The individual fifteen coefficients are not determined by this calculation.

For a fixed spatial plaquette at a separated *spatial-slice* root, use instead its actual quaternion vector $v_P$. The [one-slice signed curvature law][spatiallaw] and [mean defect][mean] give uniform integrability of $\beta(1-q_P)$: $q_P\to1$ in probability, $\beta(1-q_P)=\beta |v_P|^2/(1+q_P)$ away from $q_P=-1$, and both limiting and actual limiting means are $3/4$. The equality is used on $q_P$ close to one; that event has probability tending to one. Thus $\beta |v_P|^2\le2\beta(1-q_P)$ is uniformly integrable. Block translation as in the companion proof, followed by its spatial moment bound, gives $\overline{\beta |v_P|^2}\to3/2$ in each fixed $L^p$. More generally two fixed spatial faces transported to a common vertex have $\overline{\beta v_P\cdot v_Q}\to3\Pi_{PQ}$. The fixed-block Gaussian covariance of the products is the sum of two products of projection kernels per color, whose block-mean variance is at most $6/M$ for $M$ translates by Cauchy–Schwarz on the square-summable rows. The spatial root therefore has the same scalar value as (5) for a single face. The proof compares the color trace of the specified contacts. Different temporal leaves of the full clover, coincident source variations and the Ward determinant still have independent mixed terms.

## What the opposite-sign part contributes

In the original electric spectral law $d^2/\beta$ tends to $X$, of density $2x^{1/2}e^{-x}/\sqrt\pi$ on $x>0$. Thus $\beta R_\ell$ has limiting law $3-X$. For a bounded continuous test its spatial average tends to the corresponding scalar in all fixed $L^p$, by (5) of the companion proof and its fixed-block argument. The same holds for the sign indicator because $X$ has no atom at 3, and for the positive and negative parts by the one-link uniform integrability, the upper bound $|\beta R_\ell|\le C(1+d^2/\beta)$ and the spatial moment estimate. Consequently on the evolved scaled histories the negative-sector projector reads $p_-G+o(1)$, and the absolute negative contact reads $b_-G+o(1)$, where
$$
 p_-=\operatorname{erfc}(\sqrt3)+2\sqrt{3/\pi}\,e^{-3},\qquad
 b_-=6\sqrt{3/\pi}\,e^{-3}-\tfrac32p_- .
$$
Here $p_-=\Pr(X>3)$ and $b_-=\mathbb E(X-3)_+$. These formulas follow by integration by parts in the gamma density. The positive contact reads $(3/2+b_-)G+o(1)$. For a nonnegative reflected square they give relative statements if its scaled $G$ has a strictly positive lower bound. In general (5) and these sign-resolved results are absolute. They concern the spectral sign of a genuine two-electric insertion. The Pfaffian and the full B08 numerator use different signs.

## Centered Ward rows and the two independent histories

For a fixed macroscopic guard one can take the centered difference before the limit in (5), including its factor of $N$. To see this, move a marked clock in $D$ by a complex fraction $z$, replacing its adjacent powers by $T^{a-Nz}$ and $T^{c+Nz}$. A fixed disk $|z|<\eta/4$ leaves both real parts positive with macroscopic margins. The same Schatten factorization bounds the weighted norm on the whole disk: the imaginary powers are unitary, commute with the heat, and may be left next to the corresponding source in the one-sided bound (1). For adjointed histories use $D(\bar z)^\dagger$. Finite spectral truncations give holomorphic trace functions and converge on smaller disks by the weighted ideal bounds (or by local boundedness and convergence at real clocks). With the absolute residual weight $|\overline S-s_0|$, their suprema tend to zero, since the fixed-order thermal moments tend to zero uniformly over the bounded range of Hölder exponents. Cauchy's estimate bounds each fixed derivative by a constant times this vanishing supremum on a smaller disk. In particular $N$ times the centered one-site difference of the scalar replacement error tends to zero. The two displaced traces still use their actual neighboring Ward times and the same empty root step.

Use $P_N=Z^2\det(\tau,d)$, where $d$ here is the full centered derivative column, and $\widehat\delta_N=Z^2\det(c,\tau)$ with $c$ the mass column. The bare normalized undifferentiated readings are $O(\beta^{-1})$ and the centered ones $O(1/(N\beta))$ by the same disk estimate with identity weight. Write $P_N^{[w^2]}$ or $\widehat\delta_N^{[w^2]}$ when a **single** original history in the ordered determinant has the color-summed $w^2$ insertion at a separated kinetic root, with the other independent history unmodified. With both sheets summed the single-link root here equivalently inserts the *spatially averaged* root for an original fixed-origin probe. Translation invariance is used only in that precise sense. Bilinearity now gives at every vanishing bare-mass trajectory on the cap,
$$
 \begin{aligned}
 \frac{N^2\beta^2}{Z^2}\left(\beta P_N^{[w^2]}-\tfrac32 P_N\right)&\longrightarrow0,\\
 \frac{N\beta^2}{Z^2}\left(\beta\widehat\delta_N^{[w^2]}-\tfrac32\widehat\delta_N\right)&\longrightarrow0 .
 \end{aligned}
 \tag{6}
$$
The native supercurrent column $s$ satisfies $d=s+2\tau$ before marking. For clarity, a subscript $w$ here means the separated $w^2$ insertion on that column alone. In the native order the exact first-history determinant is $\det(\tau_w,s)=\det(\tau_w,d)-2\det(\tau_w,\tau)$. The second-history determinant is $\det(\tau,s_w)=\det(\tau,d_w)-2\det(\tau,\tau_w)$ by linearity on the marked sheet. The centered estimate above gives $\beta\tau_w-(3/2)\tau=o(1/(N\beta))$ and $\tau=O(1/(N\beta))$. Alternation then makes either extra determinant $o(1/(N^2\beta^3))$. Thus (6) holds also with each native history marked separately.

The root can be put in either of the two histories. The identical replacements for the negative projector and the negative part use $p_-$ and $b_-$ in their corresponding units. Equation (6) is an absolute error at the scale of the centered rows; division by a smaller actual Ward determinant requires a separate lower bound. In particular the limiting coefficient $3/2$ is proved on $m_N\to0$. At the separate fixed endpoint $m=-1/2592$, (1)–(4) give the uniform estimates without assigning this coefficient.

[spatial]: ../ward/NEAR_POLE_SPATIAL_SUM_AND_MARKED_MASS_RESPONSE.md
[words]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage45_wilson_signed_magnetic_20261128/signed_uncut_electric_source_words.md
[tail]: ../ward/JOINT_ELECTRIC_MODULAR_TAIL.md
[one]: ../continuum/ONE_SIDED_ELECTRIC_ENERGY_GAP.md
[filtered]: ../ward/PHYSICAL_MODULAR_FILTER_ELECTRIC_UI.md
[joined]: ../ward/TWO_ELECTRIC_KINETIC_CONTACT_SPECTRUM.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
[spatiallaw]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md
[mean]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_plaquette_coefficient.md
