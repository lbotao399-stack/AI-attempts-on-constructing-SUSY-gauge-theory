# Exact averaged two-scale physical norm slope of κ and κ/r_A

26 December 2026 UTC. Same-family independent theorem, conditional on the selected old fixed-ratio all-axis AP hierarchy, nonzero exact local q action and anomaly coefficient in np-physical-curvature-leading-conditional-theorem-dec27.md, actual mesoscopic slopes np-physical-mesoscopic-anomalous-slopes-dec27.md, and the genuinely supported first-order comparison including normalized transports in np-literal-short-reader-and-weak-even-leading-audit-dec27.md. This is a normalization effect for exactly defined operators, not a beyond-all-orders statement or absolute MOM coefficient. No grade or GitHub write.

## Theorem

Let O be the fixed physical neutral weight-four curvature-square field of the exact relation q_-O=κ∂J, and let barφ be the fixed weight-three charged anomaly bilinear with nonzero r_A (physical current and charge normalization held fixed). Use fixed nonzero smooth positive-time test f and its OS reflection; if different fixed tests per field, keep them unchanged under dilation. Define positive actual separated norms at reference a_q=a_0 L^-q:
\[
 U_i(q)=\omega_\infty(i(f^{(q)})\,i^R(f^{(q)})),\quad
 U_i^0(q)=c_i a_q^{8-2w_i},\quad
 G_i(q)=U_i(q)/U_i^0(q),\qquad i=O,\bar\phi,
\]
where w_O=4, w_barφ=3, c_i>0. Fix integer l>0. Single-norm prescription S calibrates the field by sqrt(U_i^0(q)/U_i(q)); two-norm prescription M uses sqrt((U_i^0(q)+U_i^0(q+l))/(U_i(q)+U_i(q+l))). This is the sum of two independently positive OS norms (direct-sum measurement), not the norm of a sum of profiles.

Write x_q=x+qℓ, g_q²=1/x_q, β_q∼b_0 q, b_0=3 log L/π². Assume the actual mesoscopic slope theorem for n_q=ceil(x_q^{1−δ/2}), 0<δ≤1/4:
\[
 \frac{\beta_q}{n_q\log L}
 \log\frac{G_i(q+n_q)}{G_i(q)}
 \longrightarrow s_i\frac6{\pi^2},
 \qquad s_O=+1,\ s_{\bar\phi}=-1.
\]
Use its same finite-interval proof at q+h with n_q fixed, for each fixed h=0,…,l−1. Assume the weak same-q profile comparison just established:
\[
 |\Delta_i(q)|\le C_l g_q^2 p_q^C,\qquad
 \Delta_i(q)=\log[G_i(q+l)/G_i(q)],\quad p_q=x_q^{o(1)},
\]
uniformly for both i and all sufficiently large q (as is required for an actual two-norm statement). Put
\[
 \Omega_i=\frac{U_i^0(q+l)}{U_i^0(q)+U_i^0(q+l)}
          =\frac{L^{-l(8-2w_i)}}{1+L^{-l(8-2w_i)}}.
\]
Then Ω_O=1/2 and Ω_barφ=L^-2l/(1+L^-2l)<1/2. For the two calibrated actual κ coefficients and anomaly coefficients put K_X=κ_X/r_{A,X}. The relative ratios are positive real, regardless of their common complex phase, and
\[
 \boxed{\lim_{q\to\infty}\frac{\beta_q}{n_q\log L}
       \sum_{j=q}^{q+n_q-1}\log\frac{K_M(j)}{K_S(j)}
      =-\frac{3l}{\pi^2}(\Omega_O-\Omega_{\bar\phi})<0.}
\]
Keeping barφ normalization fixed on both sides gives the direct result
\[
 \boxed{\lim_{q\to\infty}\frac{\beta_q}{n_q\log L}
       \sum_{j=q}^{q+n_q-1}\log\frac{\kappa_M(j)}{\kappa_S(j)}
      =-\frac{3l}{2\pi^2}<0.}
\]
The same direct result holds for the actual κ divided on both sides by any one common physical charge factor (its relative ratio cancels that charge). Pure fixed dilation without the norm sum gives direct averaged −3l/π² from exactly −Δ_O/2, with no Jensen error.

## Proof

1. **Both profile errors.** The aligned first-order marked comparison covers O in the full neutral V4+derivative V3 suite, and barφ in the w=3 charged bilinear suite. Per old Local blob 4eaabd8fabdb19f3d377fe7701b94e11e091efe7 §1, even mark labels may have charge zero or two modulo four. The charged bilinear has gauge-even flat XX term; first curved end/transport and occupied response are odd gauge-degree times spin pair. The first-order P3 reading at gauge identity vanishes, and isolated charged singleton has no scalar. The reflected opposite-charge pair is even and neutral, with the same complete centered Gaussian parity, same bounded short masks and two-label estimates. Its normalized column is the very lower V3 construction already needed by O's V4 Step(7) compensation, with no additional marginal affine reader. Thus the weak first-order cancellation is valid also for barφ and its reflection. At the same reference q, compare both f^(q) and f^(q+l) with the *same physical coefficient read at q*, not separately normalized physical amplitudes. Pure engineering free scaling gives U_i^0(q+l)/U_i^0(q)=L^{-l(8-2w_i)}. The error is relative to positive fixed free norm by null-complement argument for O and nondegenerate V3 for barφ. Actual same-history β drift over the logarithmic support window is an order-two p g² error. Therefore
\[
 G_i(q+l)/G_i(q)=1+O(g_q^2p_q^C)
\]
for each i, and logs give the assumed Δ bounds. Uniformity over j=q,…,q+n_q follows since n_q=o(x_q), x_j/x_q→1 and β_j/β_q→1 uniformly; all fixed subpower p_j satisfy p_j≤x_q^{o(1)} there. O-only cancellation would not be sufficient to prove the first boxed exact limit.

2. **Exact finite normalization algebra.** In the exact action q_-O=κ∂J, rescale O by a positive factor c_O, leaving the physical q,J fixed: κ is multiplied by c_O. In Algebra Theorem 3 anomaly relation (native r_A multiplying the scalar descendant), rescale barφ by c_barφ: r_A is divided by c_barφ. Thus K is multiplied by c_O c_barφ. The ratio of M and S field normalization factors is exactly
\[
 c_{i,M}/c_{i,S}=[(1-\Omega_i)+\Omega_i e^{\Delta_i(q)}]^{-1/2}.
\]
Multiplication gives log(K_M/K_S)=−½Σ_i F_{\Omega_i}(Δ_i), F_Ω(u)=log(1−Ω+Ωe^u). Holding barφ fixed leaves only O term. The ratio is positive; there is no logarithm branch uncertainty, even if κ or r_A is complex.

3. **Convex remainder bound.** For 0<Ω<1, F(0)=0, F'(0)=Ω, and
\[
 0\le F''_\Omega(u)=\frac{\Omega(1-\Omega)e^u}{(1-\Omega+\Omega e^u)^2}\le\frac14.
\]
Consequently, for all real u, 0≤F_Ω(u)−Ωu≤u²/8. Hence
\[
 \left|\log(K_M/K_S)+\tfrac12\sum_i\Omega_i\Delta_i\right|
 \le\tfrac1{16}\sum_i\Delta_i^2.
\]
In the direct κ case the sum has one term. After summing at most n_q terms and multiplying by β_q/(n_q log L), the error is ≤C β_q sup_{j,i} Δ_i(j)^2≤x_q^{-1+o(1)}→0. This explicitly upgrades the earlier one-sided Jensen inequality; it does not assume pointwise existence of Δ_i/g².

4. **Exact telescope and signs.** For fixed integer l,
\[
 \sum_{j=q}^{q+n_q-1}\Delta_i(j)
 =\sum_{h=0}^{l-1}\bigl[\log G_i(q+n_q+h)-\log G_i(q+h)\bigr].
\]
The Running finite-interval proof (not an asymptotic derivative assertion) applies with q+h and same n_q, since h bounded, β_{q+h}/β_q→1 and x_{q+h}/x_q→1. It gives the scaled limit s_i 6l/π². Substitution in step 3 yields the negative full-ratio coefficient −3l(Ω_O−Ω_barφ)/π² and direct coefficient −3lΩ_O/π²=−3l/(2π²). If weighting each sample by β_j instead of a common β_q to express running-coupling units, the difference is ≤C sup|β_j/β_q−1|·β_q sup|log ratio|=x_q^{−δ/2+o(1)}→0 using n_q/x_q and weak rate. One may replace logarithm by ratio minus one with the same vanishing β-weighted quadratic error.

## What is fixed and what is not

This is an exact nonzero *averaged relative finite-norm slope* on the actual nonperturbative-definition selected representation. It quantitatively excludes profile-independent flat equality of the two declared normalized coefficients. For every sufficiently large q, at least one j in the mesoscopic interval has log(K_M/K_S)≤−c/β_q for any c<3l log L(Ω_O−Ω_barφ)/π², hence a sequence with |K_M/K_S−1|≥c'/β_j. Direct κ gives its corresponding positive magnitude lower threshold. This does not determine the slope at each q, the absolute value of κ/g² in a fixed MOM scheme, the next diagram coefficient, or a nonperturbative transseries effect such as exp(−const/g²). An exact local q action and a controllable relative algebraic norm change do not by themselves distinguish genuine nonperturbative operator mixing from finite normalization. All running variables here use the actual β; converting to a perturbative coupling requires a declared common calibration. No local operator-domain construction or score claim.
