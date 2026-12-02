# Spatial-Fock supplier for the odd one-clock test

Use the actual gauge-projected AP kinetic-centered transfer \(T=K^{1/2} A K^{1/2}\), \(A=vF\), with positive gauge kinetic operator \(K\), positive multiplication by the magnetic scalar \(v\), and positive Fock multiplication \(F\). On the physical support let \(A^{1/2}K^{1/2}=U T^{1/2}\) be the polar decomposition. The following trace identity can first be used on a common finite-energy domain with finite indicated trace norms, or on finite transfer matrices; no uniformly bounded \(T^{-1/2}\) is presumed.

Let \(X\) be a Hermitian canonical odd trial commuting with \(K,v\) and preserving the Gauss space, with
\[
 Y=F^{1/2}XF^{-1/2}-F^{-1/2}XF^{1/2}.
\]
Assume the corresponding products extend as forms on the same support. Then \([T,X]=T^{1/2}U^*YU T^{1/2}\), by inserting the two factors in the polar product. Consequently the [one-clock defect](ODD_ONE_CLOCK_VARIATIONAL_TEST.md) is
\[
 D(X,X)=\frac1{2Z}\sum_{r=0}^{N-2}
  \left\|T^{(r+1)/2}U^*YU\,T^{(N-1-r)/2}\right\|_{\mathrm{HS}}^2,
 \qquad Z=\operatorname{Tr}T^N.
\]
For \(\rho=T^N/Z\), the scalar weighted AM–GM inequality in the eigenbasis of \(T\) bounds every divided summand by \(\|Y\|_{U\rho U^*}^2\), where \(\|Y\|_\omega^2=\operatorname{Tr}[\omega(Y^*Y+YY^*)]/2\); the row and column sums coincide since \(Y\) is skew. Thus a sufficient bound for the physical small defect is
\[
 \|Y\|_{U\rho U^*}\ \le\ C \|X\|_\rho/N.
\]
This tests a relative Fock commutator in the actual polar thermal state, not an operator norm in the bare-reference field law. An onsite odd Clifford triplet volume element is gauge invariant and commutes with the bosonic factors, so the cancellation of the kinetic and magnetic commutators is literal for that trial. The small spatial-Fock defect for a trial with an actual overlap and a target equal-time floor is not shown; a purely onsite trial should not be assumed to have these properties.

When \(X\) instead varies with the gauge, one can keep the additional kinetic term explicitly. On a common core put \(C=A^{1/2}[K^{1/2},X]T^{-1/2}\). The relative commutator is \(U^*YU+U^*C-C^*U\), whenever these forms and products extend; this follows by the product rule for \([T,X]\). A slow approximate charge must pay the full sum, not discard the kinetic commutator by gauge covariance.
