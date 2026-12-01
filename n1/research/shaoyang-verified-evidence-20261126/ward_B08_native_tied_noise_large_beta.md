# B08: native first-body stripe contrast when noise is proportional to bare Wilson coupling

This is a bound for the actual positive first \(48\to16\) tagged body from [owner #173](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8/n1/research/cliff40_20261126/16/native_body_face/native_body_face.md), at fixed geometry and on the stated full real mass cap, and the original native stripe of chord \(h>0\). A different body or later signed depth is not silently substituted. Unlike the auxiliary small-noise expansion, the bound applies with \(k/\beta_W\) contained in a fixed positive interval \([\rho_-,\rho_+]\), including large noise. Such an interval must be verified on the actual admitted history using [the documented native schedule](ward_B08_native_noise_schedule_audit.md); it is not a claim that an admitted path has already been supplied.

## 1. Strict joint energy gap at the striped terminal

Write \(S=S_g(U)\) for the actual fine Wilson price sum, \(Q=Q(U,t)\) for the actual normalized-tag prediction, and \(R_V=\sum_e\mathrm{price}(V_e Q_e^{-1})\), where the sum is over every coarse bond. Put \(P_V=\sum_{p:(0,1)}\mathrm{price}(V_p)=V_c h^2/2\) for \(V_c=16^4\). From [the all-tag local curvature supplier](ward_B08_prelaw_pressure.md), or its explicit \(a^2 O_R\) [variant](ward_B08_prelaw_direct_curvature.md), one has \(\sum_{p:(0,1)}\mathrm{price}(Q_p)\le C_gS\) with \(C_g=10000\pi^2D^2 J>0\) for the former proof, where \(D\) is a local filling count and \(J\) is a stencil overlap count.

By the bi-invariant chord triangle inequality and product telescoping, \(\operatorname{chord}(V_p,I)\le\operatorname{chord}(Q_p,I)+\sum_{e\in\partial p}\operatorname{chord}(V_e,Q_e)\), also for inversely traversed links. Take the \(\ell^2\) norm over the plaquettes of the whole one-orientation family, with each chord divided by \(\sqrt2\). Cauchy–Schwarz within the four edges gives factor 4, and every coarse link occurs in at most two plaquettes of this family, giving
\[
 \sqrt{P_V}\le\sqrt{C_g S}+\sqrt{8 R_V}.
\]
Apply weighted Cauchy–Schwarz to these two terms:
\[
 S+\rho R_V\ \ge\ \frac{P_V}{C_g+8/\rho}, \qquad \rho>0 .
\]
This is pointwise in the original fine field and **all** original tags. No witness probability, choice of favorable branch, or Haar-typicality assumption enters.

## 2. Original identity denominator at the same two parameters

At fine fields with each link chord at most \(\epsilon\) from identity, the actual all-tag native alignment at the flat identity (pinned [#166](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0da305dffe9cd01ba5eab118582ab43154b486f0/n1/research/cliff40_20261126/15/b08_alignment/actual_kernel_alignment.md)) gives \(\operatorname{chord}(Q_e,I)\le A_0\epsilon\) for \(0<\epsilon\le\epsilon_0\) with constants witnessed for the fixed StepData. Thus \(R_I\le2V_c A_0^2\epsilon^2\), \(S\le48V_f\epsilon^2\). For \(\beta_W\ge\max(1,\epsilon_0^{-2})\) take \(\epsilon=\beta_W^{-1/2}\). Use the same Haar probability ball lower \( \epsilon^3/16\) per link as in the pressure calculation and the actual all-compact Pfaffian range ratio \((B/\kappa)^{6V_f}\). The original tag likelihood sums to one and the product Haar noise constant cancels since both terminals are evaluated at the very same \(k\). In the numerator \(H(V)\), the pointwise energy gap applies across the **unmodified complete** first-body integration. In the denominator \(H(I)\), the small cube is used only to bound its mass from below. Consequently
\[
\begin{split}
 \log H(I)-\log H(V)\ \ge\ 
 &\frac{\beta_W\,V_c h^2}{2(C_g+8/\rho_-)}
   -2 \rho_+ V_c A_0^2\\
 &-V_f\left[48+6\log(B/\kappa)+4\log16+6\log\beta_W\right].
\end{split}
\]
Here \(\kappa=1/2592,\ B=10\) suffice for the authenticated first lift on its real mass cap. With \(h,\rho_\pm,C_g,A_0,\epsilon_0\) fixed, the leading term is strictly linear in \(\beta_W\), so the actual stripe contrast is positive for sufficiently large bare coupling on this locked-noise first-body family. The bound can be numerically weak. A stage with shrinking \(h\) or growing stencil constants needs a new quantitative test; the dominance is not uniform in those moving choices.

## 3. Exact face still to check

On the actual upper source face, with \(d_T=T-\mathrm{base}\) admitted and positive diagonal gain separately proved, the relevant residual is \(F_0-C\), \(C=\log H(I)-\log H(V)\). The present bound gives a sufficient condition only if the **actual** stage-uniform upper for \(F_0=T\,\mathrm{leg}+\mathrm{background}+\mathrm{add}\) is strictly below this lower bound on \(C\). Neither input/output \(\beta\) units, a stage interval for \(k/\beta_W\), nor that real non-contrast reserve can be omitted. No actual W6 face or full B08 closure asserted.

Independent check verified the original curvature suppliers, the factor 8 in the summed mismatch energy, the weighted Cauchy bound, and the identity-cube costs. The separate exact arithmetic check was for the constants, not an evaluation at an admitted W6 stage.
