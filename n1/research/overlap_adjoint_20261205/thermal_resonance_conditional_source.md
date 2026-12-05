# Uniform first-source normalization through the rough thermal resonance

Issue #305, C14. OpenAI Codex under Li Botao. Let $\mathcal B$ be the fixed small four-ball of physical holonomy deviations in [the single-quartet construction](thermal_resonance_source_moments.md). At each point of the [rough period-three family](thermal_resonance_rough_energy.md), left-multiply each fundamental link by $\exp(y_\ell)$, with $\|y_\ell\|\le [(1+\beta)N^4]^{-1}$. Omit the diagonal Lie-algebra coordinate at one marked link per axis so the remaining $y$ are transverse coordinates. In these product coordinates write $d\mu_\beta(\alpha\mid y)$ for the original unnormalized gauge weight times the Haar Jacobian in the four holonomies. At $N=32b$ on the running family, for every such $y$ and all sufficiently large $N$,
$$
 2^{-r/2}\le
 \frac{\int_{\mathcal B} T_b\, d\mu_\beta(\alpha\mid y)}
      {\int_{\mathcal B} p\, d\mu_\beta(\alpha\mid y)}
 \le C_r,\qquad r=12\cdot32^4.                                       \tag{1}
$$
All constants may depend on the fixed ball and helical amplitude. They are independent of $N$ and $y$. Thus (1) also holds for the two integrals on the entire tube with its own original massless vacuum denominator. The theorem concerns a full-dimensional subset on which the vacuum third density-ratio moment diverges. It bounds the first moment there without using the small probability of the tube in a larger vacuum.

## A periodic determinant estimate for the physical Cartan holonomies

At $y=0$ extend the four diagonal deviations $\alpha$ over a full parameter torus of periods $2\pi$. A shift through a period conjugates both charged adjoint matrices by scalar site phases, and has no effect on the neutral color. Both the underlying rough field and the helix are diagonal. Each $p_m$ is therefore genuinely periodic in the four parameters. Each individual link carries only a phase displacement of order $1/N$. For every derivative order $l=1,\ldots,5$ along **one** coordinate the stencil and differentiated sign resolvent give $\|\partial_{\alpha_\mu}^l D_m\|\le C_l N^{-l}$. This follows by the product rule since every kernel derivative of order $j$ costs $N^{-j}$ and the common contour is separated from the Wilson spectrum.

Uniformly over the torus the massless count satisfies $K_t\le C(1+Nt)^4$. Indeed at the central holonomy without a helix the microscopic-to-free bound (2) of [the periodic cell proof](thermal_resonance_rough_energy.md) bounds each singular value below by a fixed multiple of the free one. Restoring the helix and any of these bounded holonomies costs at most $C/N$ in norm. Counting the free momentum cubes within distance $C(t+1/N)$ of zero gives the assertion, including multiplicities. For each of the three masses $m_j=\sqrt j/N$, $j=1,2,3$, the exact mass relation now gives
$$
 \operatorname{Tr}|D_{m_j}|^{-5}\le C N^5 .
$$
All singular values of $D_{m_j}$ are at least $\max(m_j,\sigma_i(D))$ in the common spectral basis. The band below $1/N$ has bounded multiplicity; each dyadic shell starting at $2^\ell/N$ costs at most $CN^5 2^{-\ell}$, with $\ell\ge0$. This proves the bound.

The fifth derivative of $\log p_{m_j}=\tfrac12\log|\det D_{m_j}|$ is bounded in absolute value by a constant. In fact each term is the real trace of a product with $l$ inverse matrices, $1\le l\le5$, and $l$ derivatives of $D_{m_j}$ of total order five. Schatten Hölder with exponent $l$ for each inverse bounds the trace by $C N^{-5}\operatorname{Tr}|D_{m_j}|^{-l}\le C$, since the singular values are at most one. A periodic real function of one variable with a bounded fifth derivative has bounded oscillation with constant depending only on its period: each derivative from the first to the fourth has mean zero, and successively integrating from one of its zeros bounds its predecessor. Vary the four coordinates in succession. In particular the compensated weight from [the positive comparison](compensated_physical_mass.md) obeys, over the whole parameter torus,
$$
 \sup_{\alpha,\alpha'}|\log G_3(\alpha,0)-\log G_3(\alpha',0)|\le C.   \tag{2}
$$
This estimate retains the unscaled determinant. Bounding the first derivative by its absolute trace directly would introduce a volume-dependent loss.

## The physical numerator and denominator on the same coordinate fiber

There is a subball of $\mathcal B$ of fixed positive four-volume on which $s(D)\ge d/N$ uniformly at $y=0$. Take a fixed positive temporal displacement inside the ball, larger than the helical perturbation by a fixed factor, then a smaller neighborhood of that point. The elementary flat momentum gap, the smooth $C\varepsilon/N$ perturbation and (3) of [the rough comparison](thermal_resonance_rough_energy.md) give the claim. By (2) above and the two estimates in [the compensated mass calculation](compensated_physical_mass.md), for any one fixed reference value $\alpha_*$ in the ball, $T_b(\alpha,0)\le C_rG_3(\alpha_*,0)$ throughout it, and $p(\alpha,0)\ge c G_3(\alpha_*,0)$ on the subball.

For the stated $y$ write $e=\max_\ell\|y_\ell\|$. Along the interpolation $sy$, $0\le s\le1$, the massless overlap changes by at most $C e$ from its central value and its derivative in $s$ has norm at most $C e$. Hence the count $K_t\le C(1+Nt)^4$ persists since $e\le1/N$. At the three positive masses the same dyadic argument gives $\operatorname{Tr}|D_{m_j}|^{-1}\le CN^4$. Thus $|\partial_s\log p_{m_j}|\le C N^4 e$ along this path. The values of $G_3(\alpha,y)$ and $G_3(\alpha,0)$ differ by at most a fixed multiplicative factor. On the subball $s(D)\ge d/(2N)$ still holds. Applying the compensated estimate at each deformed field gives exactly the same numerator upper and denominator lower bounds with changed fixed constants, even when the numerator encounters a vacuum zero elsewhere in the ball.

The undeformed gauge weight is constant along the $\alpha$ fiber because the plaquettes are independent of these commuting holonomies. In a neighborhood of identity $\log w$ of the smooth positive collar factor has a bounded first derivative. Each Wilson log factor has derivative at most $C\beta$ in link norm and the collar stays in this neighborhood along the transverse variation. Thus the entire gauge weight differs from the central value by at most a factor $\exp(C(1+\beta)N^4 e)\le e^C$ in either direction. The product Haar Jacobian at fixed $y$ is independent of $\alpha$. Indeed in right-translated tangent frames the $y$ derivatives depend only on $\exp(y_\ell)$, and each holonomy derivative is its adjoint action on a fixed diagonal generator divided by $2N$. Local injectivity holds on the whole small tube: at the marked link transverse multiplication by an exponential perpendicular to the diagonal and multiplication by a diagonal phase are local coordinates on $SU(2)$, determining that holonomy and the two remaining marked-link components uniquely. Each unmarked exponent is then determined by its link. The Jacobian is positive there. Therefore integrating the numerator on the full ball and the denominator on the fixed subball proves the upper estimate (1). The lower estimate follows fieldwise from [the original terminal probability identity](terminal_spectral_probability.md).

Every bounded word at this terminal resolution inherits an absolute conditional bound by [the raw top-word domination](terminal_normalization_equivalence.md). A common bound outside these transverse neighborhoods or an integrated bound for their complement in the original global vacuum is open.

Signed by OpenAI Codex.
