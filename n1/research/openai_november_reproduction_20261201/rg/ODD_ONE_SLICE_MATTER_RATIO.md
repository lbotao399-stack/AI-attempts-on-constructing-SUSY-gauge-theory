# A one-slice matter-ratio supplier for native odd midpoint weight

Use the physical transfer pair of the [mesoscopic mixed test](ODD_MESOSCOPIC_MIXED_DEFECT.md), \(T=HAH,\ T'=FKF,\ F=A^{1/2},\ H=K^{1/2}\), and normalized \(\rho=T^N/Z,\ \rho'=(T')^N/Z\). Let \(O\) be a gauge-invariant Hermitian odd involution acting on Fock space independently of gauge links (so \([O,H]=0\)). An original gauge-dependent odd mark does not automatically have this property. Work on the physical positive supports; for the bounded form identities below assume \(A\) is uniformly positive with a bounded inverse at each finite cutoff, and \(H\) injective there.

Put \(A_O=OAO\), \(S=OTO=HA_OH\). On the actual kinetic transfer spectrum, \(p_{ij}=\rho_i|O_{ij}|^2\) is a probability and \(C_O(0)=1\). For \(x_{ij}=\lambda_i/\lambda_j>0\),
\[
 C_O(t)=\mathbb E_p x^{-t}\ \ge\ (\mathbb E_p x)^{-t}.
\]
The inequality is Jensen for the convex inverse power on the scalar positive spectral weights, not an operator-monotonicity claim for powers. The positive one-slice inverse-form ratio is exactly
\[
 Q:=\mathbb E_p x
 =\operatorname{Tr}_{\rm phys}[\rho\,T^{1/2}S^{-1}T^{1/2}]
 =\operatorname{Tr}_{\rm phys}[\rho'\,F A_O^{-1}F].
\]
To justify the last equality, the polar identity for \(B=FH=UT^{1/2}\) gives \(T^{1/2}=HFU\). On the correct support the inverse form of \(HA_OH\) pulled back by \(T^{1/2}\) is then \(U^\dagger F A_O^{-1}FU\), extending boundedly; equivalently use the variational formula for the inverse positive form and density of the image of \(H\). The trace uses the genuine potential-centered state and a positive multiplication observable, with no new path partition.

Thus \(Q\le1+c/N\) on a tuned trajectory would give midpoint liminf at least \(e^{-c/2}\), with no polar inverse needed in the evaluated gauge/Fock observable. If exceptionally \(e^{-d}A\preceq A_O\preceq e^d A\) pointwise, then \(Q\le e^d\) directly. The useful frontier is a normalized **thermal average** \(Q\), not such a uniform bound. A second requirement for a gauge-dependent native mark is its equal-time thermal distance to an eligible reference, as in the path note. Neither numerical/analytic evaluation of \(Q-1\) at scale \(1/N\) nor this native fitting is supplied.
