# Exact Gauss reduction of a dressed odd electric cross term

For a gauge-invariant odd multiplier \(W\) in the native physical
Hilbert space, bounded electric derivative squares alone do not
control its conjugation of the differential electric energy.
The longitudinal part of the missing first-order term is, however,
exactly a matter-charge insertion. This separates a genuinely
transverse estimate from a charge term, without dropping the
fermionic Gauss generator.

Orient each edge \(e=(x,y)\), use left-invariant derivatives
\(\nabla_e\), and let
\(d_U\phi(e)=\phi_x-\operatorname{Ad}_{U_e}\phi_y\) in real
adjoint color coordinates. Let \(\rho_x^a\) be the
anti-self-adjoint onsite generator in the canonical fermion
space with the convention that a physical section obeys
\(\psi(U^g)=\mathcal U(g)\psi(U)\). Hence
\[
 (d_U^*\nabla\psi)_x^a=\rho_x^a\psi.
 \tag{1}
\]
Here \(d_U^*\) contracts coefficients pointwise, not the formal
adjoint of a gauge-field differential operator. The corresponding
multiplier covariance is
\(W(U^g)=\mathcal U(g)W(U)\mathcal U(g)^*\).
For a smooth self-adjoint unitary \(W\), put
\[
 A_e^a=W\nabla_e^a W,\quad L_U=d_U^*d_U,\quad
 q_x^a=W[\rho_x^a,W].
\]
The \(A_e^a\) are anti-self-adjoint, and differentiation of the
same covariance gives the exact divergence identity
\[
 d_U^*A=q .
 \tag{2}
\]
For \(\mu>0\), set \(R_U=(\mu^2+L_U)^{-1}\) and
\(A_{\rm rem}=A-d_UR_Uq\). Its exact remaining divergence is
\(d_U^*A_{\rm rem}=\mu^2R_Uq\). At positive covariant gap one can
instead use \(L_U^{-1}\) and make the remainder transverse.

For the standard electric differential quadratic form
\(\mathfrak e(\psi)=\sum_{e,a}\|\nabla_e^a\psi\|^2\), on a smooth
physical section,
\[
\begin{split}
 \mathfrak e(W\psi)-\mathfrak e(\psi)
 &=\sum_{e,a}\|(\nabla_e^aW)\psi\|^2\\
 &\quad+2\operatorname{Re}\sum_{e,a}
             \langle\nabla_e^a\psi,A_{{\rm rem},e}^a\psi\rangle\\
 &\quad+2\operatorname{Re}\sum_{x,a}
             \langle \rho_x^a\psi,(R_Uq)_x^a\psi\rangle .
\end{split}\tag{3}
\]
All inner products include the native Haar variables and the
fermion Hilbert space. The last line uses (1) by a pointwise
coefficient contraction; **no integration by parts** or differentiation
of \(R_U\), the charge insertion, or an event cutoff is involved.
Consequently the same splitting holds with an arbitrary bounded
gauge-invariant real multiplier inserted in each of the quadratic
form integrals. It can also be summed against native positive
canonical \(T^N/Z\) once the corresponding energy forms are finite.
This is not a substitution of a positive fieldwise Pfaffian.
The local part is not automatically zero: it is a charge term,
not an application of the Gauss law with the matter omitted.

For the screened polar cubic, let \(Q:\mathbb R^3\to\mathbb R^{3V}\)
be the orthonormal color columns at its chosen root (with a fixed
Majorana spin row), and take \(W=i\prod_{a=1}^3\gamma(Q_a)\).
Onsite charges act linearly on that CAR row:
\([\rho_x^a,\gamma(v)]=\gamma(J_x^a v)\) with uniformly bounded
three-color matrix \(J_x^a\) supported there.
The CAR norm \(\|\gamma(v)\|=\|v\|_2\), product derivative and finite
axis sum imply
\[
 \sum_{x,a}\|q_x^a\|^2\le C\sum_{x,a,b}\|J_x^aQ_b\|_2^2\le C .
 \tag{4}
\]
A bound sensitive to the rough-slice collapse is obtained by
replacing \(Q\) by \(E_r\), the root inclusion. The undressed
root cubic \(W(E_r)\) commutes with every onsite \(\rho_x^a\), by
the determinant-one local color rotation. Telescoping the
difference of the two cubic products and commuting \(\rho_x^a\)
through each term bounds the summed squared source by
\(C\|Q-E_r\|_{\mathrm{HS}}^2\).
Indeed, if the commutator hits the changed column, sum
\(\|J_x^a(Q_b-E_{r,b})\|^2\); if it hits an unchanged column,
sum \(\|J_x^a Q_b\|^2\) or \(\|J_x^a E_{r,b}\|^2\) and retain
the changed-column norm as a common factor. The estimate is
pointwise in the gauge field throughout.

For a unit state at a fixed field, the vector of local charge
sources applied to it therefore has squared norm at most the
right side of (4), and the longitudinal coefficient acting
on the same vector has squared norm at most
\[
 \|d_UR_Uq\,\psi\|_{\ell^2(e,a)}^2
 \le {1\over4\mu^2}\|q\,\psi\|_{\ell^2(x,a)}^2 .
\]
This follows from \(\sup_{\lambda\ge0}\lambda/(\mu^2+\lambda)^2
=1/(4\mu^2)\). On fields with \(L_U\ge\lambda_*>0\),
the constant is at most \(1/\lambda_*\). If the full rough-slice
tags hold, the previously derived higher-power
\(Q-E_r\) bound supplies the corresponding deterministic
suppression of this particular longitudinal term. It does
not improve the probability of the complementary event or
bind the transverse first-order part in (3).

The distinction between the differential \(\mathfrak e\) and
the actual one-step Wilson convolution is essential. Equation
(3) does not justify replacing \(-\log K_\beta\) by a multiple
of its quadratic Casimir on all angular momenta. A successful
use in a physical one-step deficit would need a thermal
comparison to the actual kinetic log or convolution, the
remaining transverse term, and native electric/fermionic
response control. No odd low-band lower or X3 closure follows.
