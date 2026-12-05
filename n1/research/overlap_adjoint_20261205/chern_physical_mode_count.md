# A lower count at every physical spectral scale from the boundary-phase Chern number

Issue #305, C14. Li Botao, operator. OpenAI Codex, calculation. On the entire original thermal collar write $K_t(D)$ for the number, with complex multiplicity, of singular values of the massless adjoint overlap at most $t$. For $N=32b$, $V=N^4$ there is an absolute $c>0$ such that on **every** admitted gauge field
$$
 K_t(D)\ge c V t^4,\qquad 2\sqrt2\,\pi/N\le t\le1 .
 \tag{1}
$$
The count is at the original antiperiodic seam. The [energy-dependent count](two_sided_low_mode_count.md) also gives an upper bound on its stated range. Equation (1) removes the energy restriction from the lower bound.

## Concentrating the same projection class on a short spectral arc

Use the distributed boundary phases from the [full-field Chern calculation](boundary_phase_chern_and_thermal_quartet.md). In that proof the Hermitian Wilson kernel $H(\theta)$ is uniformly gapped, its positive projection has degree-four Chern character number of absolute value three, and $\|\partial_{\theta_\mu}\operatorname{sign}H\|\le C/N$. The unitary $V_{\rm pol}(\theta)=\mathrm{chir}\,\operatorname{sign}H(\theta)$ satisfies $\mathrm{chir}\,V_{\rm pol}\,\mathrm{chir}=V_{\rm pol}^*$ and $D(\theta)=(1+V_{\rm pol})/2$.

Choose a smooth nondecreasing real function $h$ equal to zero on $(-\infty,-1]$, one on $[1,\infty)$, and satisfying $h(-u)=1-h(u)$. It is the normalized integral of an even nonnegative smooth function supported in $[-1,1]$. For $0<a\le 1$ define a degree-one map of the unit circle by
$$
 f_a(e^{i\phi})=\exp\{2\pi i h((\phi-\pi)/a)\},\qquad 0\le\phi\le2\pi .
$$
It equals one off $|\phi-\pi|\le a$, where the distance here is measured using the displayed period. It obeys $f_a(\bar z)=\overline{f_a(z)}$. Interpolating its real angle linearly with $\phi$ gives a smooth degree-one homotopy from the identity with the same symmetry. Then
$$
 P_a=(1+\mathrm{chir}\, f_a(V_{\rm pol}))/2
$$
is an orthogonal projection: the product of chirality and the unitary is a Hermitian involution. The whole homotopy respects the constant site transitions on the parameter cube. Thus $P_a$ has the original signed Chern number.

Two independent estimates control each derivative. For the norm, the nonconstant Fourier coefficients of $f_a$ are those of a rescaled smooth bump: for $k\ne0$ they obey $|\widehat f_a(k)|\le C a\min(1,|ka|^{-3})$ by direct integration or three integrations by parts. Consequently $\sum_{k\in\mathbb Z}|k\widehat f_a(k)|\le C/a$ (sum over Fourier modes). Differentiating each unitary power by the product rule, including inverse powers, gives
$$
 \|\partial_{\theta_\mu}P_a\|\le C/(Na).
 \tag{2}
$$
For the rank, work at a single phase in an orthonormal eigenbasis of $V_{\rm pol}$. In the derivative of $f_a(V_{\rm pol})$ the block from eigenvalue $z'$ to $z$ is the corresponding block of $\partial_{\theta_\mu} V_{\rm pol}$ multiplied by $(f_a(z)-f_a(z'))/(z-z')$ for distinct endpoints. At a repeated endpoint the multiplier is the derivative along the circle divided by the derivative of its coordinate $e^{i\phi}$. These formulas follow first for every Laurent monomial by telescoping, then by the absolutely convergent differentiated Fourier series. The high-to-high block vanishes since $f_a=1$ there with zero derivative. If $k_a$ is the number of eigenvalues of $V_{\rm pol}$ on the closed arc $|\phi-\pi|\le a$, a matrix with this vanishing complementary block has rank at most $2k_a$. Multiplication by chirality preserves rank. Each arc eigenvalue contributes a singular value $|\sin((\phi-\pi)/2)|\le a/2$ of $D(\theta)$. Therefore
$$
 \operatorname{rank}(\partial_{\theta_\mu}P_a)\le 2K_{a/2}(D(\theta)).
 \tag{3}
$$

The unnormalized trace of each of the $4!$ ordered products in $\operatorname{Tr}P_a(dP_a)^4$ is bounded by its rank times its operator norm. Equations (2)–(3) bound its absolute value by $C K_{a/2}(D(\theta))/(Na)^4$. Integrate against the original Chern prefactor $-1/(8\pi^2)$. The resulting absolute characteristic number is exactly three, so some phase satisfies $K_{a/2}(D(\theta))\ge c(Na)^4$. At phases represented in $[-\pi,\pi]^4$, the [thermal comparison](boundary_phase_chern_and_thermal_quartet.md) gives $\|D(\theta)-D(0)\|\le2\sqrt2\,\pi/N$. By the singular-value min–max inequality,
$$
 K_{a/2+2\sqrt2\,\pi/N}(D(0))\ge c(Na)^4 .
 \tag{4}
$$
For $4\sqrt2\,\pi/N\le t\le1$ take $a=t$. Between $2\sqrt2\,\pi/N$ and $4\sqrt2\,\pi/N$ use $K_t\ge4$ from the quartet theorem and decrease $c$. This proves (1).

## Consequences for the massless spectrum and the original massive law

For a physical cap $2\sqrt2\,\pi/N$ the normalized trace of the capped inverse fourth power of $|D|$ is at least $c'\log N$ for sufficiently large $N$. Indeed its exact layer integral above the cap is $4/(12V)$ times the integral of $K_t t^{-5}$ up to one, in addition to its constant term one. Thus (1) forces logarithmic growth even at gauge fields whose total plaquette energy exceeds the range of the earlier two-sided result. It also gives the same lower bound after integration against the original normalized massless law.

In the exact positive low-mode remainder $R_N$ of [the integrated mass derivative](spatial_twist_and_mass_remainder.md) take $0\le M_1<M_2$ fixed, $x_i=M_i^2/N^2$ and the original running cap $\eta=\beta^{-1/18}$. Since $N\eta\to\infty$, (1) supplies at least $cV\eta^4$ modes below $\eta/2$ at each field. For every $0<x\le x_2$ and sufficiently large $N$, $x\le\eta^2/4$. On each retained mode with squared singular value $u\le\eta^2/4$ the cap-subtracted derivative is
$$
 \frac{\eta^2-u}{[x+(1-x)u]\,[x+(1-x)\eta^2]}
 \ge \frac{6}{5\eta^2}.
$$
The inequality uses the bounds $\eta^2/2$ and $5\eta^2/4$ on the denominators and $3\eta^2/4$ on the numerator. Integration over the normalized measure at each mass, then over $[x_1,x_2]$, gives
$$
 R_N(x_1,x_2)\ge c (M_2^2-M_1^2)N^2\beta^{-1/9}.
 \tag{5}
$$
The positive improper integral covers $M_1=0$. This is an unscaled remainder relative to the exact interacting capped derivative and includes modes between lattice and physical scales. The terminal physical source additionally tests the projected eigenvectors, and its integral still requires an upper bound in original massless vacuum units.

Signed by OpenAI Codex.
