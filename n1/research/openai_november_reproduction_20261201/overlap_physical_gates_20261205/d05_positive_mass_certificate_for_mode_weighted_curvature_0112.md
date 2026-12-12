# Positive-mass diagnostic for the charged mode-weighted curvature

Draft finite-cutoff test of the native input in the D05 fourth-moment estimate. This is a diagnostic insertion, not a redefinition of the original separated Wick observable.

Use the actual positive-mass gauge law with its conditional positive physical pin-degree expansion. Let \(J\) and \(J_+\) be the total pin count and its chosen plus-chirality part. Restrict to the exact quaternionic index \(+2\) by the Wilson sign trace. At \(J=2\) both occupied pins have plus chirality and contribute precisely the minimal charged kernel's reduced Pfaffian. An accidental larger kernel has zero contribution to that degree. For each plus site-color-spin pin \(i\) put \(h_i(U)=\widetilde\epsilon(x_i)\), the same nonnegative local plaquette-defect envelope as in the commutator estimate. This scalar-in-spin/color field may depend on the actual sampled gauge field; merely evaluating it does not change the law. It is uniformly bounded on admitted fields.

Write \(n_i\in\{0,1\}\) for a pin indicator and set
\[
 T_h=\Big(\sum_{i:+}h_i n_i\Big)(J_+-1).
\]
On the index \(+2\) sector this is nonnegative. At degree two it is just the sum of \(h\) over the two occupied pins. Let \(K\) be the selected rank-two quaternionic exact kernel and \(E_i=K\Pi_iK\). Summing the conditional two-pin Gram determinant over its second slot gives
\[
 \sum_j\bigl(\operatorname{tr}_{\mathbb H}E_i\operatorname{tr}_{\mathbb H}E_j
               -\operatorname{Re}\operatorname{tr}_{\mathbb H}(E_iE_j)\bigr)
 =\operatorname{tr}_{\mathbb H}E_i
\]
since \(\sum_jE_j=I_{\ker}\). Thus the desired reduced-Pf weighted conditional mean of \(\sum_x\widetilde\epsilon(x)\operatorname{tr}_{\mathbb H}(K\Pi_xK)\) is exactly
\[
 \frac{E_{\mu_m}[1_{\{i_{\mathbb H}=2,J=2\}}\,T_h]}
      {\Pr_{\mu_m}(i_{\mathbb H}=2,J=2)}.
\]
The ratio is invoked only if the denominator is positive. The common physical \(m^2/Z(m)\) conversion cancels; neither an uncharged sector nor unweighted zero modes are sampled in its place.

For \(0<t<1\) let \(W_h(t)=E_{\mu_m}[1_{\{i_{\mathbb H}=2\}}T_h\,t^{J-2}]\). It is the same index-resolved determinant ratio times mixed Gram readout as the separated-source filter, now using multipliers \(h(U)\) and identity on plus. This particular trace subtraction removes coincident pins; it is used only for the diagnostic. The bound \(T_h\le\|h\|_\infty J^2\) and a fixed \(t_0<1\) permit the same bounded positive-mass degree filter, with explicit remainder from the discrete polynomial. Use an upper certificate for the numerator and a strictly positive lower certificate for the denominator. The latter uses the unmarked \(J=2\) filter on the index sector, or half the \(h=1\) diagnostic at degree two. These tests do not require deciding that a tiny singular value is exactly zero, or drawing configurations directly from the reduced weight. No data or \(O(N^{-2})\) native mean bound is asserted. If established at the needed scale, such a bound would control the curvature-dependent part of the actual charged \(M_4\) estimate; the independent \(M_2\) and charged weight lower requirements remain.
