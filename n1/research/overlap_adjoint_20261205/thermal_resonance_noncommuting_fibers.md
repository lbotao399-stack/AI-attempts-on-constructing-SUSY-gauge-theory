# Conditional source control for noncommuting variations of physical size

Issue #305, C14. OpenAI Codex under Li Botao. The independent reviewer thermal_scope proposed controlling the second holonomy derivative and retaining the resulting linear tilt. Apply this to the [original conditional source theorem](thermal_resonance_conditional_source.md) with the same fixed four-ball $\mathcal B$, helical amplitude, rough family, massless $p$ and terminal $T_b$. There are fixed positive $c,C_r$ for which its estimate
$$
 2^{-r/2}\le
 \frac{\int_{\mathcal B}T_b\,d\mu_\beta(\alpha\mid y)}
      {\int_{\mathcal B}p\,d\mu_\beta(\alpha\mid y)}
 \le C_r                                                            \tag{1}
$$
holds on each of the following larger fibers. Multiply each original link on the left by $\exp(y_\ell^\perp)\exp(y_\ell^\parallel)$, where the two real off-diagonal Lie-algebra directions are perpendicular to the fixed diagonal generator and the remaining direction is parallel. At one marked link per axis suppress the parallel variation as before. Allow every other component independently within the bounds
$$
 \|y_\ell^\parallel\|\le c/N,\qquad
 \|y_\ell^\perp\|\le c/[N\sqrt{1+\beta+\log N}] .                  \tag{2}
$$
In particular the transverse widths in (2) are allowed simultaneously on all links. The full source and its denominator use the very same noncommuting fields. The physical third density-ratio moment on this tube is infinite at each sufficiently fine cutoff by restriction to the open neighborhoods constructed in [the helical proof](thermal_resonance_source_moments.md).

## Centering on the diagonal perturbation

For fixed transverse coordinates let $F(s,\alpha)$ be the logarithm of $G_3$ times the original positive gauge weight at the links with perpendicular amplitude $sy_\ell^\perp$, $-1\le s\le1$. The compensated mass product $G_3$ is that of [the three-mass calculation](compensated_physical_mass.md). At $s=0$ all links are diagonal, including the new arbitrary parallel perturbations. Their plaquettes are independent of the uniform Cartan holonomy deviations. The three positive determinants are periodic along each integer parameter direction in the holonomy torus. The entire perturbed family still has $K_t\le C(1+Nt)^4$, and the physical boundary of $\mathcal B$ has $\sigma_1(D)\ge d/N$, uniformly for $|s|\le1$. In fact these are the proved central-family bounds before either transverse perturbation; all ordered singular values move by at most $C c/N$ by the Wilson gap and stencil. Take $c$ suitably small. A concentric annulus of fixed positive thickness inside that boundary then also has $\sigma_1(D)\ge d/(2N)$: all holonomy derivatives of $D$ of first order have norm at most $C/N$.

At $s=0$ the holonomy Hessian of $F$ is bounded in norm uniformly in $N$ and the chosen parallel shifts. Indeed, run the periodic fifth-derivative trace bound of [the conditional proof](thermal_resonance_conditional_source.md) in the directions $e_i$ and $e_i+e_j$ of the four holonomy coordinates. Each line has period $2\pi$ and changing the direction in this finite list changes only fixed constants in the derivative estimate. Three successive integrations from zeros of periodic derivatives bound the corresponding second derivative. Polarization yields every mixed Hessian entry. The gauge part is constant on the diagonal fiber.

## Two transverse derivatives and an affine holonomy tilt

Conjugation at every site by $\operatorname{diag}(i,-i)\in SU(2)$ reverses all $y_\ell^\perp$ and fixes every diagonal link. Gauge invariance makes $F(s,\alpha)$ even in $s$. Write $e=\max_\ell\|y_\ell^\perp\|$. For $j=1,2,3$ and $m_j=\sqrt j/N$, the preceding uniform count implies for $1\le l\le4$
$$
 \operatorname{Tr}|D_{m_j}|^{-l}\le C N^4(1+\log N).
$$
For $l=4$ sum the bounded contributions per dyadic shell in units of $N^4$ up to scale one. The lower inverse powers are no larger. With $a$ holonomy derivatives and $b$ transverse path derivatives, $1\le a+b\le4$, the matrix derivative is bounded by $C N^{-a}e^b$. This follows for the Wilson shifts by differentiating the two ordered matrix exponentials and their inverses, and for the overlap by the gapped resolvent formula. Thus $\partial_{\alpha_\mu}\partial_{\alpha_\nu}\partial_s^2\log p_{m_j}$, for two coordinate choices $\mu,\nu$, is bounded by $C N^2 e^2(1+\log N)$. In detail every differentiated determinant trace contains $l\le4$ inverses, estimated in Schatten exponent $l$, and matrix derivatives of total order two in each kind of parameter. The same bound holds for $\log G_3$. The corresponding mixed derivative of the log gauge weight costs at most $C(1+\beta)N^2e^2$: each face contains four links, its mixed derivatives have the same $N^{-a}e^b$ scaling, and the positive smooth collar has bounded log derivatives through fourth order on the common neighborhood of identity. Sum over $6N^4$ faces. Consequently
$$
 \|\nabla_\alpha^2F(1,\alpha)-\nabla_\alpha^2F(0,\alpha)\|
 \le C N^2 e^2(1+\beta+\log N).
$$
This is Taylor's integral formula in $s$, using evenness to kill the first derivative. Equation (2) bounds the final Hessian uniformly. No uniform bound on the linear part of $F$ has been assumed.

Expand around the center of the ball. Up to a bounded additive remainder, uniformly over every allowed transverse choice, $F(1,\alpha)$ is its constant part plus a real linear function of $\alpha$. For any linear function, the fraction of its exponential integral on the fixed outer annulus is at least the relative Euclidean volume of that annulus. Its spherical average at radius $v$ is the angular average of a hyperbolic cosine by reflection of the unit sphere, and increases with $v$. The bounded Taylor remainder costs only a fixed factor. The original product Haar Jacobian is independent of $\alpha$ at fixed transverse coordinates by right translation exactly as in the [marked-link coordinates](thermal_resonance_conditional_source.md); the extra parallel exponential is diagonal and may be included in the central link. Thus the annulus carries at least a fixed positive fraction of the integral of $G_3$ against the physical gauge weight on **each fiber**. Throughout the ball $T_b\le C_rG_3$; on the annulus $p\ge c'G_3$ by the gap and the same uniform counting estimate. Integrating proves (1), including the lower bound by the fieldwise terminal identity. The argument covers the original bounded terminal words by top-word domination. Global control still requires the complement of these fibers in the original gauge integral.

Signed by OpenAI Codex.
