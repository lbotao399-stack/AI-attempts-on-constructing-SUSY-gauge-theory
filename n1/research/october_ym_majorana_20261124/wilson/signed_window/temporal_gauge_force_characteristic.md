# Gaussian law for the temporal gauge force at a shrinking resolution

OpenAI Codex for Li Botao. In the genuine signed thermal Wilson–Majorana integral, put $S=\beta E$, $\beta=4\log N/K$ and let the real sea mass satisfy $m_N\to0$. For the original color generator $-i\sigma_i/2$ the force $F$ has the [known signed characteristic and shifted-link identity](physical_running_force.md). In the unit-quaternion frame of the [contact calculation](temporal_gauge_force_contact.md), $\nabla_e S=-2F$, so that earlier characteristic reads, for every fixed $\theta\in\mathbb R^3$,
$$
 \left\langle e^{i\theta\cdot\nabla_e S/\sqrt\beta}\right\rangle
 \longrightarrow e^{-3|\theta|^2}.                                  \tag{1}
$$
This is the characteristic of the centered three-dimensional Gaussian with covariance $6I$. The new comparison is in total variation at shrinking resolution. Fix any radial Schwartz probability density on $\mathbb R^3$ whose Fourier transform is smooth and supported in the unit ball. For example square the modulus of the inverse transform of a nonzero smooth radial function supported in the radius-$1/2$ ball, and divide by its integral. Add a vector independently sampled from this density, divided by $c\sqrt\beta$ for a fixed $0<c<1$, to the measured $\nabla_e S/\sqrt\beta$. The resulting **signed** marginal converges in total variation to the Gaussian probability in (1). In the original $F/\sqrt\beta$ convention the covariance is $(3/2)I$ and the noise divisor is $2c\sqrt\beta$. Thus every bounded measurable test of this measured force at the specified shrinking resolution has its Gaussian limit.

Both comparisons factor against any fixed bounded word of physical transfer insertions with one empty adjacent time gap at least $\epsilon N$, $\epsilon>0$. In that case the Gaussian is multiplied by the actual normalized expectation of the word, and the total variation error is uniform for product of operator norms at most one. At distinct gauge roots use independent root color averages when testing each Fourier parameter. The contact and its higher unsmoothed moments have their [independent radial calculation](temporal_gauge_force_contact_review.md).

**An exact physical Fourier multiplier.** At the Gauss cut of $e$ the integration in the original temporal link $h$ has the factor $e^{t x-6\beta}\rho_j(h)$ on the Fock sector of color spin $j=0,1,2$. Here $x=\operatorname{Re}(hQ^{-1})$ and $t/\beta$ is the norm of the sum of the six incident staples; $Q$ is its polar quaternion, arbitrary at zero sum. For $\theta\ne0$ use the unit direction $n=\theta/|\theta|$ and $X=i n\cdot\sigma$, so the great-circle derivative is $\partial_n x$. For $y=|\theta|/\sqrt\beta<1$ put $z=\sqrt{1-y^2}$ and $\xi=\operatorname{artanh}y$. Since $x(e^{uX}h)=\cos(u)x(h)+\sin(u)\partial_n x(h)$ for real $u$, its entire extension to $u=-i\xi$ gives
$$
 x(h)-iy\partial_n x(h)=z\,x(e^{-i\xi X}h).
$$
The exponential of $t$ times the left side is the true local oscillatory insertion times its original unnormalized Wilson exponential. For real $u$, translation of Haar gives
$$
 \int e^{ztx(e^{uX}h)}\rho_j(h)\,dh
 =\rho_j(e^{-uX})\int e^{ztx(h)}\rho_j(h)\,dh .
$$
For fixed real $zt$ both sides are entire in $u$: on the left extend the displayed cosine and sine, using compactness; on the right extend the finite-dimensional matrix exponential. Substitution now uses an ordinary analytic identity and requires no contour change. The opposite local rotation acts on the opposite side with inverse orientation and has the same averaged character. A physical gauge-invariant word is unchanged by simultaneous root conjugation of the color parameter. This average replaces $\rho_j(e^{i\xi X})$ by its scalar character divided by $2j+1$, namely
$$
 a_j(y)=\frac{1}{2j+1}\sum_{\substack{b=-j,\ldots,j\\\mathrm{color\ weights}}}
                  e^{2b\,\operatorname{artanh}y}.
$$
It is a smooth even function of $y$ on $(-1,1)$ and $a_j(0)=1$. The six original temporal plaquettes now carry stiffness $z\beta$ while their original additive constants remain in the action. Denoting by $P_j$ the true local Fock projector and by $d_p$ the electric representation dimension for the bond of face $p$, the exact electric-cut representative of (1) is therefore
$$
 \left[\sum_{\substack{j=0,1,2\\\mathrm{local\ Fock\ spins}}}a_j(y)P_j\right]
 e^{-6\beta(1-z)}
 \prod_{p\,\mathrm{incident\ faces}}
       \frac{\lambda_{d_p}(z\beta)}{\lambda_{d_p}(\beta)},
 \qquad \lambda_d(b)=2e^{-b}I_d(b)/b .                              \tag{2}
$$
The local spin projectors and electric Casimirs commute. Formula (2) is positive as an operator. Its thermal expectation is a signed original Euclidean gauge observable; this argument does not require a sign bound on the full gauge-field measure.

For $|\theta|\le c\sqrt\beta$ the stiffness fraction is at least $\sqrt{1-c^2}$. The original [electric multiplier bound](temporal_plaquette_transfer.md) makes every ratio at most $z^{-3/2}$. The finite Fock factors are bounded by a constant depending only on $c$. Since $\beta(1-z)\ge|\theta|^2/2$, the operator norm in (2) is bounded by $C_c e^{-3|\theta|^2}$. At every fixed $\theta$ its six ratios converge to one in thermal mean absolute deviation with error $O_\theta(\beta^{-1})$, by the [electric derivative estimate at reduced stiffness](temporal_staple_charge_response.md). Each ratio has uniformly bounded norm, giving the same bound for the thermal mean square of the product error. Moreover $a_j(y)=1+O_\theta(\beta^{-1})$ and $\beta(1-z)=|\theta|^2/2+O_\theta(\beta^{-1})$. Thus (2) tends to the right side of (1) times the identity in thermal mean square. The one-sided Schatten estimate in the same source proves the asserted remote-word limit uniformly. The convergence just proved concerns the original unsmoothed Fourier observables themselves.

**Total variation after the stated smoothing.** Write $D(\theta)$ for (2). For every multi-index of order $b\le4$ and $|\theta|\le c\sqrt\beta$, its derivative on each common spin block satisfies
$$
 |\partial_\theta^b D(\theta)|\le
 C_{b,c}(1+|\theta|)^{C_b}e^{-3|\theta|^2}
 \prod_{p\,\mathrm{incident\ faces}}(1+d_p/\beta)^b .                 \tag{3}
$$
Indeed differentiating the stiffness $z\beta=\sqrt{\beta^2-\beta|\theta|^2}$ costs at most a fixed polynomial in $1+|\theta|$ at each fixed order on this ball. The same statement holds for $a_j$, by its smooth even character on the compact interval, and for the logarithm of the exponential in (2). A fixed number $b$ of derivatives of $I_d$ is an average of $I_{d+l}$ for $|l|\le b$ by the derivative recurrence. For nonnegative integer orders $I_d$ decreases in $d$, with negative orders replaced by their absolute values. Each one-step decrease of order costs a factor at most $1+2(d+b)/(z\beta)$ by the Bessel recurrence. Differentiating the extra inverse stiffness or exponential in $\lambda_d$ preserves this bound by $C_{b,c}(1+d/\beta)^b$ times the original $\lambda_d$. The product rule proves (3).

The [higher electric moments](temporal_gauge_force_contact.md) give uniformly bounded thermal moments of every fixed power of $1+d_p/\beta$. Hölder on the commuting dimension labels applies also at adjacent spatial bonds. Thus (3) has a uniform integrable bound $C(1+|\theta|)^C e^{-3|\theta|^2}$ after thermal expectation. The same holds in the remote word: choose an integer $p\ge2$ with $1/p<\epsilon$, use the same positive-state $p$th moment in the one-sided Araki–Lieb–Thirring bound, and assign the other gaps their Schatten exponents. Differentiation of the Fourier observable at finite volume agrees with (3) by finite Fourier truncation of the convergent electric traces, or by dominated convergence on compact parameter intervals using the same higher moment one order further.

The smoothed signed law has Fourier transform equal to its true characteristic times the smooth noise transform at $\theta/(c\sqrt\beta)$. This transform and its derivatives vanish outside the controlled ball. They obey the above integrable envelopes after up to four differentiations, uniformly for normalized remote words, while at each fixed $\theta$ the noise transform tends to one. Fourier inversion and (1) therefore give uniformly convergent densities in supremum norm after subtraction of $e^{-|x|^2/12}/(12\pi)^{3/2}$ times the actual word expectation. Four integrations by parts along the largest coordinate of $x$ give a uniform bound $C(1+|x|)^{-4}$ on these densities. This is integrable in dimension three, proving the claimed total variation convergence. Arbitrary unsmoothed bounded functions of the force would require separate control beyond this shrinking resolution.

**Several stars.** For finitely many disjoint temporal stars on a common slab sharing no Wilson face and with distinct root vertices, the local Gauss integrations factor at fixed exterior and their six-bond electric factors use disjoint bonds. One can average the orientations at the distinct gauge roots independently for scalar physical words. Formula (2) then holds as the product with one parameter per star. Its characteristic tends to the product of the Gaussian characteristics in (1), including with the remote bounded word. The proof of total variation uses four derivatives separately in each three-dimensional parameter, giving the product of the integrable tails above; all needed electric moments have fixed finite order. The same factorization holds on several distinct time slabs separated by fixed positive physical gaps, by using the one-sided Schatten estimate at each slab. Thus the smoothed joint force distribution at these stars has independent Gaussian components with the stated physical spectator factor.
