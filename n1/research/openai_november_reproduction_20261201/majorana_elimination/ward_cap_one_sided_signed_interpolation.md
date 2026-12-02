# One-sided cap tilt with a fractional signed remainder

Keep the original complete one- or two-history Pfaffian/source mark and apply the scalar tilt \(e^{-sW}\) for \(s\ge0\), with \(W=Y\) or \(Y(U)+Y(V)\) at the true corresponding faces and \(Y=[2\beta(1-q_p^2)]^{-1}\). This is a common-law diagnostic on the same fixed histories. The [original marked tail](ward_cap_spin_order_and_tail.md) bounds \(\Pr_{|F|}(W>L)\le C_d L^{-3/2}\) by the union bound, with no independence assumption on each marked pair.

For \(0<s\le1\), \(0\le e^{-sW}-1+sW\le\min(s^2W^2/2,sW)\). Split at \(W=1/s\) and use the tail bound on the truncated second moment and on the excess first moment; this gives
\[
\left|\int(e^{-sW}-1+sW)F\right|\le C_d s^{3/2}\int|F|.
\]
Thus the native response has a one-sided derivative and controlled remainder despite a potentially divergent square moment. A positive exponential tilt \(e^{+sY}\) need not be integrable when the smooth absolute marked density is nonzero at a central plaquette. This constraint does not affect polynomial or bounded capped insertions.

Apply the bound to the contrast before taking absolute values. For the undivided two-history reader polynomials \(p,d\) including their true gauge weights, let \(P_s=\int e^{-sW}p,\ D_s=\int e^{-sW}d,\ r_0=P_0/D_0\) with \(D_0\ne0\). Exactly
\[
r_s-r_0=D_s^{-1}\int(e^{-sW}-1)(p-r_0d)
=-sD_s^{-1}\int W(p-r_0d)+O(s^{3/2}M_C/|D_s|),
\quad M_C=\int|p-r_0d|.
\]
Use the marked envelope for the complete contrast if available, or \(M_P+|r_0|M_D\) as its absolute bound. The sign and all mixed terms are retained in the first contrast moment. Ensure \(|D_s-D_0|\le s\int W|d|\) is smaller than the original denominator margin before division. If the objective is normalized by the original squared vacuum instead, its vacuum response must be taken separately in the corresponding quotient; bounding this diagnostic does not imply the vacuum ratio. Nothing here estimates the signed first moment relative to the actual determinant or constructs a tuned trajectory.

The derivative can also be measured through signed tails. With \(C=p-r_0d\) and \(H_C(L)=\int\mathbf1_{\{W>L\}}C\), the identity
\[
D_s(r_s-r_0)=-s\int_0^\infty e^{-sL} H_C(L)\,dL
\]
follows by layer cake without averaging away the two histories. A bound \(|H_C(L)|\le \rho_N |D_0| L^{-\alpha}\) for \(L\ge1,\alpha>1\), on the **signed contrast**, would give a large-tail remainder at scale \(|D_0|\rho_N O(s^\alpha)\) for \(1<\alpha<2\), \(O(s^2\log(1/s))\) at \(\alpha=2\), or \(O(s^2)\) for \(\alpha>2\), plus \(O(M_Cs^2)\) at bounded \(L\). This is a determinant-relative measurement target. In a finite-scale calibration family it must be combined with the actual signed Jacobian: if \(J_F\) for the fitted rows is invertible, the response of an independent held-out diagnostic \(H\) along the constrained first-order calibration is \(\partial_sH-J_HJ_F^{-1}\partial_sF\). Retain explicit mark derivatives and original contacts in both Jacobians, with the same fixed clocks and bare masses. No such nonsingular physical Jacobian has been verified here.
