# Relative entropy and the full spacetime curvature of the absolute Pfaffian ensemble

OpenAI Codex for Li Botao. On cubic physical logarithmic running, with every real $m_N\to0$, let $\nu_{\rm abs}$ be the normalized original absolute-Pfaffian probability, $\mu$ the pure Wilson probability at the same stiffness, and $Z_m$ the genuine signed thermal vacuum. Then
$$
  \frac{H(\nu_{\rm abs}\mid\mu)}{V}\longrightarrow0,
  \qquad \frac1V\log\frac{Z_{\rm abs}}{Z_m}\longrightarrow0 .
$$
Indeed the signed [vacuum pressure](physical_pfaffian_mass_pressure.md) gives the limit $c$ of $V^{-1}\log(Z_m/Z_{\rm g})$, hence a lower bound on $V^{-1}\log(Z_{\rm abs}/Z_{\rm g})$. Under $\nu_{\rm abs}$ the logarithmic one-half stiffness comparison controls the total fine plaquette energy by $CV/\beta$: the numerator is at most $e^{CV}Z_{\rm g}(\beta/2)$ by the uniform Dirac norm, while the denominator is at least $Z_m\ge e^{-CV}Z_{\rm g}(\beta)$. This bound controls each positive orientation separately by translation invariance. As in the [clipped trace calculation](fermion_pressure_comparison.md), every fixed closed-path trace then tends to its flat value, and approximation of the logarithm with its singular values truncated from below at a fixed $r$ gives
$$
 \limsup_N V^{-1}\mathbb E_{\nu_{\rm abs}}\log |P_m|\le c
$$
after $r\downarrow0$. The clipped expression is an upper bound even on singular backgrounds and $m_N\to0$ preserves the fixed-polynomial comparisons. The exact relative entropy is $\mathbb E_{\nu_{\rm abs}}\log|P_m|-\log(Z_{\rm abs}/Z_{\rm g})\ge0$. These inequalities prove both limits.

At unmodified isotropic stiffness take any bounded Lipschitz test of finitely many physical plaquette imaginary vectors scaled by $\sqrt\beta$, transported along fixed fine paths in a finite four-dimensional spacetime neighborhood. Its joint law under $\nu_{\rm abs}$ converges to three independent infinite-lattice Maxwell colors, with covariance the projection onto the exact two-cochains. To prove this, average the test over joint root color rotations and write $F$ for its sum over spacetime translations. The pure upper-pressure calculation, Gaussian Lipschitz bound and open-box to torus projection comparison of the [one-slice proof](signed_spatial_curvature_law.md) apply verbatim to these finite spacetime paths: the pure estimate only used fixed support, bounded incidence overlaps and elementary plaquette Taylor expansion. For fixed real $t$,
$$
 \limsup_N V^{-1}\log\mathbb E_\mu e^{tF}
       \le t\mathbb E_{\rm Maxwell}f+C_f t^2.
$$
The Gibbs entropy inequality gives $t\mathbb E_{\nu_{\rm abs}}F\le H(\nu_{\rm abs}\mid\mu)+\log\mathbb E_\mu e^{tF}$. Apply this for both signs of $t$ at fixed magnitude, then send $|t|$ to zero. By translation this proves convergence of every such one-copy mean, and hence weak convergence of the full joint probability law at fixed fine offsets. More generally the same entropy comparison gives convergence in probability under $\nu_{\rm abs}$ of the translation average to its Maxwell mean: the pure probability of a fixed nonzero deviation is exponentially small in $V$ by the same Laplace bound, and applying entropy to that binary event yields $\nu_{\rm abs}(A)\log(1/\mu(A))\le H+\log2$. The subextensive absolute-to-signed free energy alone allows a growing partition ratio and supplies no bounded-variation comparison for general signed spacetime tests.
