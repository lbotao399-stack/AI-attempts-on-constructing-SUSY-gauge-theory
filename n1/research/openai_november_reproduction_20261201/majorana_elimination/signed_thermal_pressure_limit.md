# Thermodynamic pressure and scalar mass response of the signed thermal law

Wilson–Majorana B08/C14, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex calculation on [4815a4bb][input]. Keep the original [November Wilson stencil and its adjoint specialization][stencil], normalized gauge Haar, periodic spatial fermions and the antiperiodic time trace. For $V=N^4$, let $Z_m$ be the original oriented thermal partition. At every fixed real bare mass in $|m|\le1/2592$ and fixed stiffness $\beta\ge1$, its infinite-volume log pressure per site $p(m,\beta)$ exists. Uniformly throughout the cap,
$$
 \left|V^{-1}\log Z_m-p(m,\beta)\right|
       \le C/N+C\log(2+\beta)/N^4 .                                        \tag{1}
$$
This applies to the actual negative endpoint, to both spatial spin structures below and through bare mass zero. Raw finite gauge configurations may carry either Pfaffian sign.

## Closing all four directions in the physical normalization

First impose antiperiodic fermion seams in all four directions of a rectangular periodic gauge torus with sides at least four. The [all-antiperiodic reflection calculation][all] permits any axis as ordinary thermal time. The canonical one-step transfer $T$ on the Gauss-invariant space then depends on the three transverse lengths and the local parameters only. If $A$ counts transverse sites and $n$ is the chosen length, the partition is exactly $\operatorname{Tr} T^n$. Indeed the [Berezin Jacobian][jac] from the hopping form is $(2\kappa)^{6An}$, and the [slice factor (3)][canonical] contributes exactly $(2\kappa)^{6A}$ at each slice. Rotating axes preserves the charge form and the orientation fixed at zero hopping.

The original [two-step trace estimate][entropy] yields, writing $\lambda=\|T\|$,
$$
 0\le\log\operatorname{Tr}T^n-n\log\lambda
       \le\log\operatorname{Tr}(T/\lambda)^2
       \le CA+\tfrac{27}{2}\log\beta,\qquad n\ge2.                        \tag{2}
$$
Here the upper bound extends to rectangular transverse sides and their spatial spin seams as follows. The spatial occupation matrix stays between $1+m$ and $7+m$ and its pair shear has uniformly bounded one-particle norm. Thus the full Fock density lies between $e^{-CA}I$ and $e^{CA}I$ under each spatial sign choice. The two-step trace is at most $e^{CA}$ times the pure two-slice partition: the Gauss integral has nonnegative gauge kernel and the absolute Fock character is at most $2^{6A}$. The [rooted plaquette count][count] is $3(2A-1)$ on this rectangle. Hence $\operatorname{Tr}T^2\le e^{CA}\beta^{-(18A-9)/2}$. For the lower bound on $\lambda$, use the invariant Fock vacuum after the lower form comparison. The spatial Wilson half-density trial state in [the Rayleigh calculation][entropy] gives $\lambda\ge e^{-CA}\lambda_1(\beta)^{3A}\beta^{-9/2}$, where the single-link constant eigenvalue is $\lambda_1(\beta)\ge c\beta^{-3/2}$. The spatial tree counts in this trial bound are $2A+1$ remaining links and $2(A-1)$ independent faces, including for unequal transverse lengths. Substitution leaves $27/2$ as the logarithmic exponent in (2).

Concatenate two periodic lengths $l,r$ with the other three sides fixed. The extensive terms in (2) cancel, so the absolute change from the sum of their two log partitions is at most $2CA+27\log\beta$. Tile a common multiple of two cubic lengths, joining periodic rectangular boxes one axis at a time. For initial side $N$, the sum of join areas divided by the final volume is at most $4/N$, and the number of joins divided by that volume is at most $1/N^4$. Applying (2) gives a Cauchy limit and (1) for all-antiperiodic cubes.

Return to the original spin structure using temporal transfer alone. Each of the three spatial spin changes interpolates the sign on $N^2$ spatial wrapping bonds on each time slice. The real bond coefficient passes through zero and keeps contraction norm at most one. In particular $B_m\ge(1+m)I$ throughout. The [relative Fock form comparison (4)][form] bounds the logarithmic cost per interpolated bond by an absolute constant uniformly on the cap. The change is gauge covariant, and min–max on the same Gauss-invariant space bounds the logarithmic cost in the $N$th trace power by $CN^3$. After division by $V$ this proves (1) with the original spatial seams.

## Original scalar insertion after the volume limit

Let $\tau=\log(1+m)$ be the [source mass variable][convex]. In this variable the original finite-volume log pressure is convex, and its slope is in $[0,6]$. This uses the full canonical Fock occupation sectors. In the original Berezin convention the mass insertion is $\Sigma=\tfrac12\sum_{x\,\mathrm{sites}}\lambda_x^T C\lambda_x$, where $C$ is the original charge form. The slope in $m$ is $-\langle\Sigma\rangle_m/V$. By (1) the infinite-volume pressure is also convex in $\tau$. At each of its differentiability points the thermodynamic scalar insertion converges to $\partial_m p$. For fixed $\beta$ the exceptional set of masses is at most countable.

There is a finite-size estimate in the original mass measure. Let $\epsilon_N$ be the right side of (1) and let $\ell$ be the length of any chosen subinterval of the cap in the variable $\tau$. For $0<h<\ell/2$ take forward and backward secants of length $h$ on its interior. The finite slope lies between the limiting slope at $\tau-h$ minus $2\epsilon_N/h$ and that at $\tau+h$ plus $2\epsilon_N/h$, using one-sided slopes at a kink. Integration of the difference of these monotone bounded slopes costs at most $12h$. The two ends cost at most a further $12h$. Changing variables back to the bare mass cancels the derivative Jacobian, giving
$$
 \int_{m_1}^{m_2}\left|-\frac{\langle\Sigma\rangle_m}{V}
                        -\partial_m p(m,\beta)\right|dm
 \le 24h+2\ell\epsilon_N/h .                                                \tag{3}
$$
For fixed interval the right side is $O(\sqrt{\epsilon_N})$ by choosing $h=\sqrt{\ell\epsilon_N/12}$ when it fits. The limit is taken at the same stiffness as the finite measurement.

One can further take the volume limit **first** in the previously proved [signed scalar tangent][tangent]. Write $A$ in the following formula for the donor's scalar tangent, the sixfold Brillouin-zone integral of the flat Wilson scalar propagator in its equation (1). For every fixed $M>0$, sufficiently large real $\beta$ and $|m|\le M/\beta$, both one-sided mass slopes satisfy
$$
 \left|\partial_m^\pm p(m,\beta)-A\right|
       \le C_M\beta^{-1/2}(1+\log\beta).                                   \tag{4}
$$
To see this take $N=3\lceil e^{\beta/4}/3\rceil$, $\beta_N=4\log N$. At fixed $m$ the all-antiperiodic thermodynamic log pressure is 12-Lipschitz in stiffness. Indeed for each of the six plaquette orientations separately choose a transfer axis outside that plane. Its derivative with respect to that orientation's coupling is minus the mean of spatial plaquette defects per site, between $-2$ and zero by positivity of the one-slice thermal marginal. This argument works for six different positive couplings; telescope the six changes and pass to the volume limit. Thus on the mass cap $p(m,\beta)$ differs from the original finite pressure at $\beta_N$ by at most $C/N+C\log(2+\beta_N)/N^4+12|\beta_N-\beta|$. Take secants at $\tau\pm1/\beta$. The resulting error after division by the secant length is bounded by $C\beta e^{-\beta/4}$. The finite derivative throughout these secants is $(1+m)A+O_M(\beta^{-1/2}(1+\log\beta))$ by the donor on a slightly larger mass band. The factor $1+m$ varies by at most $C/\beta$ across a secant. Convexity traps both limiting slopes, proving (4) after dividing by $1+m$. This estimates a bare scalar insertion, including its contact normalization. The interacting signed Ward numerator with its two separated current projections is still open.

## Both slopes on the whole cap, including the negative endpoint

There is also a uniform comparison outside the shrinking band in (4). Write $W(p)=\sum_{\mu\,\mathrm{axes}}(1-\cos p_\mu)$ for the free Wilson term on $[-\pi,\pi]^4$ and $L=(W(p)+m)^2+\sum_{\mu\,\mathrm{axes}}\sin^2p_\mu$. For $|m|\le1/2592$, including both endpoints, the same physical pressure obeys
$$
 \left|\partial_m^\pm p(m,\beta)-
     6\int_{[-\pi,\pi]^4}\frac{W(p)+m}{L}\frac{d^4p}{(2\pi)^4}\right|
       \le C\beta^{-1/8}.                                                    \tag{5}
$$
In particular both slopes are greater than $119/100$ throughout the cap for sufficiently large $\beta$. The upper estimate for the difference of any two pressures divided by their mass difference follows by integrating (5); its error $C\beta^{-1/8}$ is independent of the width of the mass interval.

For a proof let $p_{\rm g}(\beta)$ be the thermodynamic pure Wilson log pressure per site. The [quarter-power canonical comparison][routed] gives a uniform pressure error $C\beta_N^{-1/4}+C/N$ between the signed-minus-pure pressure on the running lattice and the free thermal pressure there. The proof of its first equation applies on the slightly larger interval $|m|\le2/2592$: the routed path lengths, Bessel eigenvalue shifts and Haar bounds are mass independent, the occupation matrix stays between $1-2/2592$ and $7+2/2592$, and the resulting Fock sandwich and one-bond relative bounds are uniform. This is precisely the [compact-subinterval hypothesis][form]; the curvature mask in later applications of the routed comparison is unnecessary here. Equation (1) and its pure counterpart, proved by taking the trivial Fock fiber in (2), transfer the estimate to the two thermodynamic pressures. Both are 12-Lipschitz in stiffness by the six one-slice comparisons above. Use the same $N=3\lceil e^{\beta/4}/3\rceil$ as in (4).

In the free pressure $3\int\log L\,d^4p/(2\pi)^4$, write $w_\mu=1-\cos p_\mu$. Then
$$
 L=m^2+2(1+m)W+2\sum_{\mu<\nu\,\mathrm{axis\ pairs}} w_\mu w_\nu,
 \qquad W\ge 2|p|^2/\pi^2 .
$$
The flat finite thermal pressure uses the corresponding momentum sum with an antiperiodic shift in time. Its difference from the integral is at most $C/N$ uniformly even at $m=0$. On cells farther than $C/N$ from the origin use $|\nabla_p\log L|\le C/|p|$ and sum the oscillations over spherical shells. The fixed number of central cells contribute at most $CN^{-4}(1+\log N)$, since the smallest sampled momentum norm is at least $\pi/N$ and the logarithmic singularity is integrable. Thus $p(m,\beta)-p_{\rm g}(\beta)$ is within $C\beta^{-1/4}$ of the displayed free pressure throughout the enlarged mass interval. Its free second mass derivative is bounded uniformly: $|\partial_m^2(3\log L)|\le6/L$, whose integral is bounded by the integrability of $1/W$. The first derivative is also bounded. The free second derivative in $\tau=\log(1+m)$ is therefore bounded. Trap both thermodynamic slopes by secants in $\tau$ of length $\beta^{-1/8}$; the free curvature cost and the pressure error divided by the length are both at most $C\beta^{-1/8}$. Converting the slopes to $m$ proves (5).

For the strict sign take $d=1/2592$. The normalized integral of $W$ is 4. Enclosing the momentum cube in the four-ball of radius $2\pi$ gives $\int W^{-1}d^4p/(2\pi)^4\le\pi^2/8$. Since $\sum_{\mu\,\mathrm{axes}}w_\mu^2\ge W^2/4$, the expanded symbol gives $L/W\le m^2/W+2(1+m)+3W/4$ almost everywhere. Apply Jensen to the inverse of this positive quantity and use $L\ge2(1-d)W$ for the possible negative contribution $m/L$. The free integral in (5) is at least
$$
 6\left[\frac1{5+2d+d^2\pi^2/8}-\frac{d\pi^2}{16(1-d)}\right]>\frac{119}{100}.
$$
The strict excess is independent of $m$. This supplies a sign for the original scalar derivative at fixed negative mass after the volume limit; the separated Ward fit involves its own current insertions.

## Finite signed scalar and a complex neighborhood of the actual endpoint

Write $F(m)=3\int\log L\,d^4p/(2\pi)^4$ for the free pressure just estimated. The original finite pressure differs from $p_{\rm g}(\beta)+F(m)$ by at most $C\beta^{-1/4}+\epsilon_N$ on the enlarged interval. Applying the same convex secants of length $(\beta^{-1/4}+\epsilon_N)^{1/2}$ now to the *finite* pressure gives
$$
 \left|V^{-1}\partial_m\log Z_m-F'(m)\right|
 \le C(\beta^{-1/8}+\sqrt{\epsilon_N}) .
$$
This applies when the secants fit the enlarged interval, in particular on the running family at sufficiently large $N$. It holds on a fixed neighborhood of each cap endpoint by using a slightly smaller part of that enlarged interval. The finite bound is on the original signed insertion. At a possible infinite-volume kink, (5) bounds its slope jump by $2C\beta^{-1/8}$.

On $\beta=4\log N$ the entire physical partition has no zero within complex mass distance $c\beta^{1/8}/V$ of *any* real point of the closed cap. To prove this, use the [original radial comparison][radial] $|Z_{m+z}|\le Z_{|1+m+z|-1}$. The new real mass is $m+\operatorname{Re} z+O(|z|^2)$ uniformly, and $F''$ is bounded. Integrate the finite scalar estimate along this real segment to get
$$
 \left|e^{-VF'(m)z}Z_{m+z}/Z_m\right|
 \le \exp[CV(\beta^{-1/8}|z|+|z|^2)] .
$$
At radius $8c\beta^{1/8}/V$ this upper bound is at most two for a sufficiently small fixed $c$. The centered entire function equals one at zero. Summing its Cauchy coefficient bounds throughout the disk of one eighth the radius bounds its distance from one by $2/7$. All the original normalized finite Grassmann coefficients are consequently holomorphic on these endpoint disks since their undivided Berezin numerators are polynomials. In the shrinking critical-size band the [earlier disk][tangent] is larger. Zeros of the additional Ward calibration determinant are a separate condition.

[Finite trace, join-count and convexity checks](check_signed_thermal_pressure_limit.py). Internal OpenAI Codex reviewer `transfer_review` checked the spin comparison and exact thermal normalization and identified the sharper rectangular entropy input in (2), and checked the whole-cap secants and Jensen lower bound. The finite-volume mass convexity and tangent are imported from their pinned proofs.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4815a4bbfa5fa6b26557868588a5252b7536d3f7
[stencil]: november_qcd_source_review.md
[all]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md
[jac]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md
[canonical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
[count]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/sector_normalization.md
[entropy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/arbitrary_physical_time_cuts.md
[form]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md
[convex]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/team_20261124/b08/mass_convexity.md
[tangent]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_integrated_sea_zeros.md

[routed]: routed_signed_pressure.md
[radial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/wilson_complex_sea_sector.md
