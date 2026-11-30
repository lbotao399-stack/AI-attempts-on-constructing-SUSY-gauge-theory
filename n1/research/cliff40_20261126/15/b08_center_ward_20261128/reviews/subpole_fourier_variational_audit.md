# A variational lower bound for the physical Fourier clover

Independent calculation for Issue 149, on the compatible even cubic tilings of the [strict-subpole signed theorem][strict]. Let $\beta=4/g^2=4\log N/K$, $K>0$, and $-b/\beta\le m\le0$ for fixed $b<b_{\rm pole}$. Use the original Wilson matrix $D=D_m$, the spacetime Fourier clover source $\Phi$ with its $V^{-1/2}$ normalization, and the allowed four-momentum $p_N$. The spin/plane labels and the trace over external spin columns are as in the [physical source identity](physical_matsubara_spin_gram.md#the-original-spacetime-sources). Inner products of matrix-valued sources below include this column trace.

**Positive good part and fourth moments.** Use the translation-invariant full absolute vacuum probability to perform the local limits. The [constrained chessboard bound][strict] gives $Z_{\rm abs}/Z_m=1+O(e^{-c\beta^2})$. On the common unmarked event the original oriented vacuum is positive and $D$ invertible. In original signed-vacuum units the exceptional vacuum costs $O(e^{-c\beta^2})$ and the exceptional two-row comass costs $O(\beta e^{-c\beta^2})$. The whole source norm is bounded fieldwise. Apply the source identity before restricting to a specific mesobox tiling. Any fixed operator polynomial in Wilson shifts has bounded norm, so deleting the exceptional event from mean values of such bounded expressions costs $o(g^j)$ for every fixed $j$. This does not require the unmarked event to be translation invariant.

For a face with fundamental half-trace $q_p$, rotate either incident axis to time under the signed all-antiperiodic functional. Its [one-face transfer bound, (4)][transfer] gives a signed mean of $e^{\beta(1-q_p)/2}$ of magnitude at most $2^{3/2}$. The [positive lift and all-seam variation comparison][clusters] transfers it to the absolute physical law with additional cost $C e^{\beta-c\beta^2}$, since its supremum is $e^\beta$. Therefore the scaled chord $|I-U_p|/g$ has bounded moments of every fixed order, uniformly in site and mass on the strict strip. Products of any fixed finite number of such chords have the corresponding bounds by Hölder. The [absolute-law weak Maxwell theorem][maxwell] can consequently be used for the fourth and higher moments needed below. A fixed tree gauge and spanning plaquette surfaces make the link transports in any fixed rooted patch converge to identity in every fixed moment. The scaled transported imaginary parts converge jointly to the centered three-color Maxwell curl.

**Commutator spectral measure.** Fix a real polynomial $f$, put $S=DD^\dagger$, $\xi=f(S)\Phi$, and $Z=[D,D^\dagger]\xi$. The Wilson scalar part $W=\operatorname{Re}D_0$ is spin independent. Hence $[D,D^\dagger]$ is a linear combination of commutators of a scalar covariant shift and a spin-weighted covariant shift. Along equal or opposite directions the commuting shifts cancel. In the remaining terms two signed paths with the same endpoints differ by an elementary plaquette. Their difference is exactly a unitary path times $\operatorname{Ad}U_p-I$, up to orientation and the chosen root. Its first variation is an adjoint color action of the plaquette curl. This identifies the fixed-local-limit row of $V^{1/2}e^{-ip_N\cdot x}Z(x)/g^2$ as a finite sum of a Maxwell curl acting by color cross product on a linear combination of translated Maxwell clovers. One may take $p_N\to p$ and the unit plane coefficients $v_N\to v$ along subsequences throughout. Every path offset $a$ retains its phase $e^{ip\cdot a}$. At a seam the spin sign cancels the lifting sign of the allowed plane wave. The terms omitted in the linearized plaquette and transported clover have vanishing normalized second moments by the preceding higher moment bounds.

This finite quadratic Maxwell field has zero mean, since its color contraction is antisymmetric and the two-point color covariance is proportional to the identity. Its translation spectral measure has a bounded density on the Brillouin torus. Indeed the curl covariance has a bounded Fourier multiplier, the projection onto exact two-cochains. In the centered quadratic covariance Wick's two cross-patch contractions have Fourier transforms given by convolutions of bounded symbols with finite path phases. The local Wick contraction vanishes with the mean. In particular the modulation by $p$ does not create an atom.

Define the positive measure $\mu_N(I)=g^{-4}\mathbb E_{\rm abs}\langle Z,\mathbf1_I(W)Z\rangle$ on the compact Wilson half-Laplacian spectral interval $[0,8]$. Each fixed power of $W$ in its moments expands into finitely many transported paths after translation averaging. The preceding fixed-patch convergence gives convergence of all these moments to the scalar spectral measure of the flat half-Laplacian on the corresponding modulated quadratic field. On that field $W$ has multiplier $\sum_\mu(1-\cos k_\mu)$, whose only zero on the torus is the origin. The limiting measure $\mu$ therefore satisfies $\mu(\{0\})=0$. Polynomial approximation gives weak convergence. For $Q=\theta W+\eta I/\beta$ with fixed positive constants, splitting at any continuity point $\delta>0$ gives
$$
\frac{\mathbb E_{\rm abs}\|Q^{-1/2}Z\|^2}{\beta g^4}
\le\frac{\mu_N([0,\delta])}{\eta}
+\frac{\mu_N([0,8])}{\beta\theta\delta}.
$$
Taking $N\to\infty$ and then $\delta\downarrow0$ shows $\mathbb E_{\rm abs}\|Q^{-1/2}Z\|^2=o(g^2)$, using $\beta g^2=4$. The same upper estimate holds with the unmarked indicator inserted by positivity.

**The test and its limit.** On unmarked configurations the [lifted Wilson form](../physical_period/subpole_winding.md) supplies $H=\operatorname{Re}D+\lambda D^\dagger D\ge Q$ with fixed $\lambda,\theta,\eta>0$. Set $y=D^{-1}\Phi$. Then
$$
\langle y,Hy\rangle=\operatorname{Re}\langle\Phi,y\rangle+\lambda\|\Phi\|^2,\qquad
HD^\dagger\xi=D^\dagger(\operatorname{Re}D+\lambda S)\xi+\tfrac12[D,D^\dagger]\xi .
$$
Consider any subsequence on which the signed response divided by $g^2$ is bounded above, as required to violate a finite lower bound. The contact mean divided by $g^2$ is bounded, and the omitted signed cofactor is negligible. Thus the unmarked mean of $\|Q^{1/2}y\|^2$ is $O(g^2)$. Cauchy–Schwarz and the spectral estimate give an unmarked mean of $|\langle y,Z\rangle|$ of order $o(g^2)$. Positivity of the square at $y-D^\dagger\xi$ now gives the lower bound from the unmarked mean of
$$
2\operatorname{Re}\langle\Phi,(\operatorname{Re}D+\lambda S)f(S)\Phi\rangle
-\langle D^\dagger f(S)\Phi,H D^\dagger f(S)\Phi\rangle
-\lambda\|\Phi\|^2
$$
up to $o(g^2)$. All three expressions have finite range for each fixed $f$. Restore the absolute law, divide by $g^2$, and take its fixed-patch Maxwell limit.

Let $d\nu_p(k)$ be the nonnegative Fourier spectral measure of the limiting modulated linear Maxwell clover, summed over its external columns. Its bounded density follows directly from the same curl multiplier. Its total mass is the limiting contact divided by $g^2$, uniformly bounded away from zero for all unit plane choices and both temporal spins. For the flat massless symbol write $w(k)=\sum_\mu(1-\cos k_\mu)$ and $s(k)=w(k)^2+\sum_\mu\sin^2 k_\mu$. The preceding lower bound converges to
$$
\int\big[(w+\lambda s)\big(2f(s)-s f(s)^2\big)-\lambda\big]\,d\nu_p(k).
$$
For fixed $\delta>0$, approximate $1/(s+\delta)$ uniformly by real polynomials on the operator spectral interval. This limit is taken after the cutoff limit for every fixed polynomial. At $s>0$ the resulting integrand is
$$
\frac{w}{s}-\left(\frac{w}{s}+\lambda\right)\frac{\delta^2}{(s+\delta)^2}.
$$
Since $2w\le s\le8w$, it is bounded uniformly in $\delta$, and the sole zero of $s$ has zero clover spectral mass. Dominated convergence yields the lower limit $\int (w/s)\,d\nu_p$, the real free response. In particular the signed physical response divided by its absolute physical contact has lower limit at least $1/8$. Compactness of the Brillouin torus and the unit plane sphere makes this statement uniform in all allowed momenta, running masses, temporal spins and plane vectors.

In fact the free ratio has a strict uniform margin above $1/8$. With $v_\mu(k)=1-\cos k_\mu$, the identity $8w-s=2\sum_{\mu<\nu}(1-\cos k_\mu\cos k_\nu)$ shows that $w/s$ reaches $1/8$ only at the all-$\pi$ corner and has limit $1/2$ at the origin. All linear clover densities have a common finite bound and their integrals have a positive common lower bound. A sufficiently small neighborhood of that corner therefore carries less than half the total measure uniformly. On its complement the continuous ratio has minimum greater than $1/8$.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.

[strict]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[clusters]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_curvature_clusters.md
[maxwell]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
