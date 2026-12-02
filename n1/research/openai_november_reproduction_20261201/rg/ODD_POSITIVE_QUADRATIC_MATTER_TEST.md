# Positive quadratic one-slice test for odd midpoint weight

Keep the hypotheses and transfers of [the one-slice matter ratio note](ODD_ONE_SLICE_MATTER_RATIO.md), in particular \([O,H]=0\) for the gauge-independent odd Hermitian involution and the actual thermal \(\rho,\rho'\). Write \(A_O=OAO,\ S=OTO\), and \(D=F^{-1}(A_O-A)F^{-1}\). Positive relative forms and \(T^{1/2}=HFU\) give \(U^\dagger(I+D)U=T^{-1/2}ST^{-1/2}\) on the positive support, as well as the inverse relative form. Consequently the positive one-slice quantity
\[
 R=\operatorname{Tr}_{\rm phys}\rho' D^2(I+D)^{-1}
   = C_O(-1)+C_O(1)-2
\]
is exact, where the first-clock negative argument is understood by the finite inverse form. Indeed \(D^2/(1+D)=(1+D)+(1+D)^{-1}-2I\). These expectations stay finite under the finite-cutoff bounded positive matter hypotheses. Equivalently
\[
 R=\|F^{-1}[A,O]F^{-1}(\rho')^{1/2}\|_{\rm HS}^2,
\]
because \(D^2/(1+D)=F^{-1}(A_O-A)A_O^{-1}(A_O-A)F^{-1}\) and \(A_O-A=[O,A]O=O[A,O]\). Scalar positive pure-gauge factors in \(A\) cancel out of the multiplication observable, though they remain in the true thermal state. If \(A\) is proportional pointwise to \(e^{-V}\), the commutator inside is \(e^{-V/2}Oe^{V/2}-e^{V/2}Oe^{-V/2}\).

For the original zero-clock spectral law of \(g=|\log\lambda_i-\log\lambda_j|\), the identity is \(R=\mathbb E[2(\cosh g-1)]\); symmetrizing indices gives the same law for this scalar gap. Convexity of \(x\mapsto2(\cosh\sqrt x-1)\) follows from its nonnegative power series, so \(\mathbb E g^2\le[\operatorname{arcosh}(1+R/2)]^2\). The decreasing function \(x\mapsto\operatorname{sech}(c\sqrt x)\) is convex on \(x\ge0\): at \(y=c\sqrt x\) its second derivative sign reduces to \(\tanh y-y\operatorname{sech}^2 y+y\tanh^2 y\ge0\), since the difference of the first two terms has nonnegative derivative and starts at zero. The actual midpoint multiplier is \(\operatorname{sech}(Ng/2)\), so Jensen yields
\[
 C_O(\lfloor N/2\rfloor)\ \ge\
 \operatorname{sech}\!\left[\tfrac N2\operatorname{arcosh}(1+R/2)\right].
\]
The nearest integer can only increase the exact kernel. Thus \(R\le c^2/N^2\) supplies a midpoint liminf at least \(\operatorname{sech}(c/2)\), via a positive thermal quadratic rather than a first-order signed cancellation. The needed source fitting and thermal estimate of the matter commutator remain open; the observable may have nonlocal Fock structure.


A conditional supplier avoids a full Fock norm estimate. If the actual \(F\) is verified to act by a complex-linear Bogoliubov matrix \(S_1\), \(F c(u)F^{-1}=c(S_1u)\) on Majoranas, take \(O=i c(u_1)c(u_2)c(u_3)\) for orthonormal real onsite vectors forming a gauge-invariant color triple. With \(d(U)=\max_{j,\pm}\|(S_1^{\pm1}-I)u_j\|_2\), the norm bound \(\|c(w)\|\le\sqrt2\|w\|_2\) and three-factor telescoping bound the difference of each conjugate from \(O\) by \((1+\sqrt2d)^3-1\) (write it as the sum of the one-, two- and three-error terms). Therefore \(R\le4\int[(1+\sqrt2d)^3-1]^2\,d\nu_{\rho'}\) under the actual positive thermal gauge marginal. This identifies a local row-moment supplier, not its estimate or the requisite Gaussian-form verification for the native matter factor.
