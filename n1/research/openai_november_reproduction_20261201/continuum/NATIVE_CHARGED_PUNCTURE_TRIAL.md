# A charged-link variational trial for the native AP contact

Work in the kinetic-centred canonical representation of the original
Wilson–Majorana regulator, \(X=K^{1/2}AK^{1/2}\), \(A=vF\), on
the Gauss-invariant physical Hilbert space. The kinetic scalar is
normalized to \(k_0=1\). Its adjoint (spin-one) multiplier is
\(k_{\rm adj}=I_3(\beta)/I_1(\beta)>0\). Let
\(\omega(B)=\operatorname{Tr}_{\rm phys}(X^N B)/Z\),
\(Z=\operatorname{Tr}_{\rm phys}X^N\). This is the original AP
normalization.

For one oriented spatial link \(e=(x,y)\), fix one canonical spin
row at each endpoint, and use the normalized vector
\[
 \Phi_e(U)=\frac{1}{\sqrt3}\sum_{a,b}
    (\operatorname{Ad} U_e)_{ab}
       c_{x,a}^\dagger c_{y,b}^\dagger|0\rangle .
\]
The adjoint matrix transforms by \(R_x(\operatorname{Ad}U_e)R_y^t\),
exactly the equivariance of the two adjacent creation rows for
sections transforming by \(\Phi(U^g)=\Gamma(g)\Phi(U)\).
Its pointwise norm is one by orthogonality of the nine two-particle
configurations and the Frobenius norm-squared three of an adjoint
matrix. Each coefficient is a pure spin-one matrix element on
\(e\) and constant on other links. Thus
\[
 K\Phi_e=k_{\rm adj}\Phi_e,\qquad
 \rho_x^2\Phi_e=2\Phi_e,\qquad
 \rho_y^2\Phi_e=2\Phi_e .
\]
The projective inequality \(\rho_x^2\ge 2|\Phi_e\rangle\langle\Phi_e|\)
and Jensen for the scalar spectral measure of \(X\) at the unit
vector give the explicit bound
\[
 \omega(\rho_x^2)\ \ge\
 \frac{2}{Z}
 \left[k_{\rm adj}\int
 v(U)\langle\Phi_e(U),F(U)\Phi_e(U)\rangle\,dU\right]^N>0 .
\]
This argument does not require \(X\) to preserve either the trial
or the local charge. It supplies strict positive same-slice contact
\(3\omega(\rho_x^2)\) for the local gauge-invariant charge spinor.

Using only \(e^{-C(1+\beta)V}I\le vF\le e^{CV}I\) and bounding \(Z\)
by the unrestricted kinetic partition yields merely
\(\omega(\rho_x^2)\ge \exp[-C N(1+\beta)V]\) at \(\beta=4\log N\),
up to adjusting \(C\). The adjoint multiplier is uniformly positive
for \(\beta\ge4\) by continuity, strict positivity and concentration
of the Wilson convolution at the identity as \(\beta\to\infty\).
The [canonical charge calculation](../majorana_elimination/local_gauss_charge_spectrum.md) now gives a constant relative lower bound against the original \(Z\) and its exact mass-dependent refinement limit.

A limitation of extending the one-site gauge-independent CAR
comparison is explicit already for the single-link multiplier
\(D(U)=(\operatorname{Ad}U)_{33}\). For the circle coordinate
\(z=U_{11}\), the highest weight vector \(z^\ell\) is a pure
degree-\(\ell\) harmonic and \(D(U)=2|z|^2-1\). The product
\(D(U)z^\ell\) has a nonzero degree-\(\ell+2\) component
\[
 H_\ell(U)=2 z^\ell\left(|z|^2-\frac{\ell+1}{\ell+2}\right).
\]
Indeed the polynomial extension obtained by replacing the constant
inside parentheses by \((\ell+1)\|U\|^2/(\ell+2)\) is harmonic
in \(\mathbb R^4\), and the complementary component is proportional
to \(z^\ell\). The Haar variable \(|z|^2\) is uniform on \([0,1]\);
therefore the squared norm ratio is
\[
 \frac{\|H_\ell\|_2^2}{\|z^\ell\|_2^2}
    = \frac{4(\ell+1)}{(\ell+2)^2(\ell+3)}.
\]
A single such highest weight test thus does not prove divergence
of the conjugated multiplier: this ratio decays like
\(\ell^{-2}\), exactly offsetting the \(\ell^2\) kinetic ratio
for the adjacent degree shift. A more decisive test uses the
normalized zonal characters \(\chi_\ell\). On each conjugacy
class the conjugation average of \(D\) is \(\chi_2/3\), so
\(\langle\chi_{\ell+2},D\chi_\ell\rangle=1/3\) by the
Clebsch–Gordan product. Since the normalized Wilson multipliers
are \(k_\ell=I_{\ell+1}(\beta)/I_1(\beta)\), at each fixed \(\beta\)
\[
 \|K^{-1/2} D K^{1/2}\chi_\ell\|
 \ \ge \tfrac13\sqrt{k_\ell/k_{\ell+2}}\ \longrightarrow\infty .
\]
Here \(I_{\ell+1}(\beta)\sim(\beta/2)^{\ell+1}/(\ell+1)!\).
This is an ambient single-link obstruction; it does not decide a
Fock-completed projected operator or an equilibrium estimate using
spin tails. No separated odd norm or score/gate change follows.

## A Gauss-constrained comparison that really suppresses the contact

One spatial link, with the same six canonical fermion modes at each
endpoint, already limits what follows from the original kinetic
operator and bounded local Fock factors by themselves. In this
comparison set \(vF=I\), so there is **no** interacting spatial
Wilson–Majorana hopping. The left and right Peter–Weyl actions
require the matter color spins at the two endpoints to match the
same link spin. Each endpoint contraction to the singlet occurs
once. With total local multiplicities \(8,12,4\) for \(j=0,1,2\),
the exact physical AP trace and local contact readout are
\[
 Z_{\text{1 link}}=64+144 k_{\rm adj}^N+16 k_{j=2}^N,\qquad
 \omega_{\text{1 link}}(\rho_x^2)
 =\frac{288 k_{\rm adj}^N+96 k_{j=2}^N}{Z_{\text{1 link}}}.
\]
This is the ordinary AP trace including both fermion parities.
For fixed \(j\), expansion of the Wilson class integral at its
quadratic maximum gives \(k_j=1-2j(j+1)/\beta+O(\beta^{-2})\).
Equivalently use \(I_{2j+1}(\beta)/I_1(\beta)\) and the first
fixed-order Bessel expansion. At \(\beta=4\log N\) the displayed
contact is \(\exp[-(1+o(1))N/\log N]\). In particular the
pure Wilson kinetic spin cost, the exact Gauss constraint
and the local multiplet count do not by themselves ensure a
polynomial contact: some effect of the actual spatial hopping
or original \(F\) must provide the missing relative weight.
This finite one-link comparison is not a counterexample to a
lower bound in the full interacting ensemble.
