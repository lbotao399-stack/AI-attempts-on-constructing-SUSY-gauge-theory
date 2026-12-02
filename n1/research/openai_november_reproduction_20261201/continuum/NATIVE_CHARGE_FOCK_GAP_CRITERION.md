# Spatial Fock mixing and the charge-contact spectral tail

Let \(Q\) be the onsite nonzero color-charge projection on the original AP physical space, with kinetic-centered \(X=K^{1/2}AK^{1/2}\), \(A=vF_m\), and \(\omega_X=\operatorname{Tr}(X^N\,\cdot)/Z\). It commutes with the gauge-link convolution \(K\). With \(A^{1/2}K^{1/2}=U X^{1/2}\) the physical polar unitary,
\[
 D=X^{-1/2}[Q,X]X^{-1/2}
   =U^\dagger A^{-1/2}[Q,A]A^{-1/2}U
\]
as a native relative matrix form. At fixed finite \(N\) the right side is bounded by the finite-volume invertible multiplier bounds, regardless of the inverse of the compact transfer. The plaquette multiplier \(v\) cancels in the expression on the right. This isolates the actual spatial Fock mixing rather than the scalar kinetic matrix element.

In the physical eigenbasis with \(p_i=\lambda_i^N/Z\), let \(\mu_Q\) be the positive measure on \(s=|\log\lambda_i-\log\lambda_j|\) with pair weights \(\tfrac12(p_i+p_j)|Q_{ij}|^2\). Its total mass is exactly \(\omega_X(Q)\). The normalized mixing strength satisfies
\[
 \omega_X(D^\dagger D)=\int 4\sinh^2(s/2)\,d\mu_Q(s).
\]
If this number is at least \(\kappa\) and a separate same-state bound
\(M\ge \int e^{(1+\epsilon)s}\,d\mu_Q(s)\) holds for \(\epsilon>0\), then Hölder and \(4\sinh^2(s/2)\le e^s\) give
\[
 \omega_X(Q)\ge \kappa^{(1+\epsilon)/\epsilon} M^{-1/\epsilon}.
\]
Alternatively, if the contribution above \(L\) to the mixing strength is at most \(\kappa/2\), then \(\omega_X(Q)\ge\kappa/[8\sinh^2(L/2)]\). For example if \(B\) bounds the first gap moment of the \(D\)-weighted measure \(4\sinh^2(s/2)\,d\mu_Q\), Markov gives the tail requirement at \(L=2B/\kappa\) when \(B>0\). Since \(\rho_x^2\ge 2Q\), these would bound the actual charge contact. Neither premise is proved uniformly by this identity.

The need for tail control is genuine even at fixed smooth positive \(A\). Take
\[
 Q=\operatorname{diag}(0,1),\quad K=\operatorname{diag}(1,\eta),\quad
 A=\begin{pmatrix}1&a\\a&1\end{pmatrix},\quad 0<a<1,\quad \eta\downarrow0 .
\]
The high and low eigenvalues of \(X\) are \(1+O(\eta)\) and \((1-a^2)\eta+O(\eta^2)\); the high eigenvector has second coordinate \(a\sqrt\eta+O(\eta^{3/2})\), so for \(N\ge2\) the original matrix-model thermal charge is \(O(\eta)\). In contrast,
\[
 D^\dagger D=\frac{a^2}{1-a^2} I .
\]
For the last identity use \(A^{-1/2}J A^{-1/2}=(\det A)^{-1/2}J\) for the real two-by-two antisymmetric unit \(J\), and unitary transport. Thus uniformly bounded and nonzero relative spatial mixing need not give a polynomial charge floor when the gap scale is not controlled. This structural fixture is not the Wilson dynamics. Even a proved same-slice charge estimate would remain distinct from separated odd propagation.

## Remove the need for a higher exponential moment by targeting logarithmic mixing

The nonzero charge projection is the fixed local polynomial
\(Q=\tfrac23\rho_x^2-\tfrac1{12}(\rho_x^2)^2\), from the charge Casimir eigenvalues \(0,2,6\).
If its relative form \(D\) is bounded by \(C\), the logarithmic mixing
\([-\log X,Q]\) extends to a bounded operator of norm at most \(C\).
In a true transfer energy basis its matrix elements are those of
\(D\), times \(\pm s/(2\sinh(s/2))\) with a single overall sign
depending on the commutator convention. The even scalar multiplier is
the Fourier transform of the probability density
\((\pi/2)\operatorname{sech}^2(\pi t)\) in the convention \(e^{its}\).
Conjugation by the modular unitaries and integration therefore give
the norm bound from finite spectral compressions.

Suppose one can prove the actual logarithmic thermal lower bound
\(\omega_X(|[-\log X,Q]|^2)\ge\kappa>0\). Since this is the \(s^2\)
moment of \(\mu_Q\), for \(L\ge4\) one has
\[
 \kappa \le L^2\omega_X(Q)+
 C^2\sup_{s>L}\frac{s^2}{4\sinh^2(s/2)} .
\]
Thus \(L\) a sufficiently large constant times
\(1+\log(C^2/\kappa)\) absorbs the tail and gives
\(\omega_X(Q)\ge\kappa/(2L^2)\).
In particular uniform relative form upper and polynomial actual
logarithmic mixing lower would imply polynomial contact with a
logarithmic loss, without a higher exponential moment. The exact
two-state example has vanishing logarithmic mixing in the limit,
so it does not contradict this implication.

For this fixed onsite \(Q\), the relative form upper is in fact uniform
on the stated mass cap. Use the native [half-conjugated CAR bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage25_20261124/source_transfer_theorem.md#3-a-volume-independent-bound-for-half-conjugated-fermions).
In its equations (13)–(16), the positive single-particle spatial factor
has spectrum in \([1+m,7+m]\) for \(\kappa=1/[2(4+m)]\). This follows
from the canonical factor \(b=(4+m)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger)\).
Both half conjugations by \(F_m\) have uniformly bounded action on
each fixed canonical CAR generator. The fixed onsite polynomial for
\(Q\) and multiplicativity give uniformly bounded
\(F_m^{\pm1/2}QF_m^{\mp1/2}\); \(v\) cancels. Their difference
is \(A^{-1/2}[Q,A]A^{-1/2}\), hence \(\|D\|\le C\) in the actual
native theory. The physical transfer-log commutator is bounded
uniformly by the preceding argument, not just at finite-volume
constants. The [full signed charge calculation](../majorana_elimination/local_gauss_charge_spectrum.md) proves a strictly positive thermal lower bound for both logarithmic mixing and contact throughout this cap.
