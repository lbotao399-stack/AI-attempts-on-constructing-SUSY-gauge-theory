# Resampling selected links under the original Majorana law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · D01.2, U1.U04/U08/U09 · operator Li Botao · AI author OpenAI Codex GPT-6 /root · 30 December 2026 UTC. Input main [5487f5b](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5487f5b6b15cb891b6a3b983a93ee83fa88f0295).

How much does the fermion vacuum change the law of a group of links after the other links have been observed? Keep the equal-sided adjoint SU(2) regulator, all four antiperiodic spin seams, product Haar, Wilson factor, smooth cutoff and the same old mass in the numerator and denominator. Let $\pi_a$ be this interacting gauge marginal. Choose $k$ links in advance, with at most one per plaquette. Given all the other links $y$, write $G_y$ for their pure gauge conditional law. It is a product, even on thin intersections of the original cutoff balls.

**Finite result.** Let $p_a$ be the modulus of the ordered vacuum. Increase the dimensionless masses by $a'_i-a_i=(1-a_i)h_i$ with $h_i=b e^{-c_0 d(i,I)}$ on all slots, $0<b\le1$. Two admitted fields $U,V$ agreeing away from $I$ satisfy
$$
 p_a(U)\le p_{a'}(V)\exp\!\left(Ckb^2+
                  C b^{-2}\sum_{e\in I}\|U_e-V_e\|_{\rm op}^2\right).
$$
This estimate also holds for overlapping incident plaquette sets. It costs no inverse of the starting vacuum. Write $M=\log(Z_{a'}/Z_a)$ and $\kappa=(\beta+57600)\cos(4\arcsin(1/480))$. For the selected links with disjoint incident plaquettes and $\kappa b^2\ge C$, put
$$
 A=C'\left(kb^2+\frac{k+M}{\kappa b^2}\right).
$$
The exterior is drawn from the original interacting law. With total variation defined by the supremum over events,
$$
 \begin{aligned}
 \mathbb E_{\pi_a(dy)}\|\pi_a(\cdot\mid y)-G_y\|_{\rm TV}
   &\le A+e^M-1,\\
 \mathbb E_{\pi_a(dy)}D_{\rm KL}(\pi_a(\cdot\mid y)\Vert G_y)
   &\le A+M.
 \end{aligned}
$$
There are also exponential upper bounds for displacements from the gauge mode and for events that are rare under the gauge conditional. The finite statements keep the actual price $M$ and allow zero starting masses.

**Conditional specialization.** On the original fixed-period, fixed-ratio trajectory with the [specified marked-step and terminal inputs](pressure.md), take the physical vanishing positive sea, zero mass or a real two-sign baseline in the stated disk. For $k\le C\beta^\gamma$ with any fixed $\gamma<1/2$, $b=\beta^{-1/4}$ makes both displayed errors tend to zero. For $\gamma<2/(1+\epsilon)$ an appropriate $b$ still gives vanishing entropy per selected link and preserves a uniform conditional exponential rarity bound up to $o(k)$ and a relative $o(1)$ in the exponent. The cutoff limit is taken before varying the physical period.

| Read | What is proved |
|---|---|
| [Determinant](determinant.md) | Ordered contact convention, exact signed trace, two-sided mass monotonicity bounds, decaying endpoint kernel, fixed translations |
| [Resampling](resampling.md) | Improved full-collar curvature, polar change of variables, conditional total variation and entropy, rare events |
| [Pressure](pressure.md) | A second mass factor in every extra scalar, uniform sum at changing comparison radii, cancellation of the old scalar |
| [Replay](replay.md) | 47 Lean modules, input revisions, test cases and the boundary between formal and analytic steps |

The main difference from [source 68](../post100_actual_physical_source68_20261230/README.md) and [source 69](../post100_actual_physical_source69_20261230/README.md) is the quadratic cost, both for the finite displacement and for the extra site masses. The conditional estimate leaves the actual generated-step and terminal suppliers open. It does not control a field-dependent choice of many masks for free, prove a lower probability for a particular index, construct the continuum sector or change either score.
