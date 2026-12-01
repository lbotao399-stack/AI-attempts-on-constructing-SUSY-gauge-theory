# Literal fixed-slice coherent pins obstruct unrestricted boundary reflection

This is an obstruction for the **same original** Wilson–Majorana antiperiodic expectation, not for its positive-time domain and not for the gauge-endpoint extension of `near_cut_electric_clover_gram.md`. It excludes adding the full literal time-zero Grassmann algebra to the reflection-positive domain, even restricting the tests to even fermion parity. It does not exclude an appropriate renormalized boundary algebra.

## 1. Exact original convention and a physical negative norm

Use the [original coherent source map (4)–(10) and physical AP trace (21)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md). The reflection \(\Theta\) is antilinear and order reversing; in canonical overlaps \(\Theta\psi_i(t)=\bar\psi_i(-t)\), \(\Theta\bar\psi_i(t)=\psi_i(-t)\), with AP seam placed away from time zero and literal normalized physical expectation \(\omega(A)=\operatorname{Tr}_{\rm phys}(A T^{N_t})/Z_N\), \(Z_N=\operatorname{Tr}_{\rm phys}T^{N_t}\). No supertrace. Spatial gauge functions at zero are fixed by time reflection except complex conjugation of their coefficients.

Choose a nonzero gauge-invariant **odd** magnetic pin \(H=f(U)\cdot\psi(0)\) on the fixed slice. For example take one spin component of a fixed-plane magnetic clover contracted with the adjoint gluino; the coefficient \(f\) is smooth covariant and nonzero on an open Haar set (vary a link unique to one clover leaf). Gauge invariance uses the same color metric as the original magnetic spin coefficient. It is enough to take \(f\) real, or equivalently use the Hermitian norm below. The exact coherent pin maps to \(a=F^{-1/2}c(f)F^{1/2}\), its reflection to \(a^\dagger\). The literal coincident Berezin map sends
\[
 B:=(\Theta H)H
 \quad\longmapsto\quad
 \widehat B=-aa^\dagger
          =a^\dagger a-\kappa_f(U)I,\qquad
 \kappa_f(U)=f(U)^\dagger b(U)^{-1}f(U).
\]
The minus is the single Grassmann transposition putting all \(\psi\)'s before all \(\bar\psi\)'s; this is not a convention for multiplying Hilbert operators. The canonical \(b^{-1}\) is the inverse of the signed-cap slice matrix \(b\), whose spectrum lies in \([\alpha,b_{\max}]\), \(\alpha=2591/2592\), \(b_{\max}=7+1/2592\). In particular \(\|f\|^2/b_{\max}\le\kappa_f(U)\le\|f\|^2/\alpha\) pointwise; no inverse many-time Wilson matrix or Pfaffian is needed. The full operator \(a\) preserves the physical space by covariance of the local clover pin and of \(F\).

The expectation \(\omega(B)=-\operatorname{Tr}_{\rm phys}(aa^\dagger T^{N_t})/Z_N\) is **strictly negative** at each such finite torus and \(\beta>0\). To see strictness, the constant gauge wave function times the fermion vacuum is physical; applying the bounded finite-volume multiplication \(F^{1/2}\) keeps it physical. Applying \(a^\dagger\) gives \(F^{1/2}c(f)^\dagger\) acting on that vacuum, nonzero because \(f\) is nonzero on positive Haar volume and \(F^{1/2}\) is invertible. Thus \(aa^\dagger\) is a nonzero positive bounded operator on the physical space. The Wilson character coefficients are strictly positive at \(\beta>0\); with invertible \(A^{1/2}\) the transfer is injective there. Its ordinary thermal trace is therefore faithful. This proves strict negativity without a sampled path-integral sign or an assumption about the dominant state.

The even domain also fails if it includes the whole literal boundary algebra. Here \(\Theta B=B\) by exact coherent reflection/order reversal, and \(B^2=0\) in the literal Grassmann algebra because \(H^2=(\Theta H)^2=0\). Thus the reflected Gram of the even family \(\{1,B\}\) has determinant \(-\omega(B)^2<0\), or explicitly
\[
 \omega\!\left(\Theta(B-\omega(B))(B-\omega(B))\right)
 =-\omega(B)^2<0.
\]
This is distinct from a spacetime EOM delta and distinct from the formal operator square \(\widehat B^{\,2}\). The distinction supplies the obstruction.

## 2. Exact reflected point-split limit and contact discrepancy

One can approach the fixed cut through positive transfer semigroup powers without a unilateral replacement of its observable. Let \(S=T/\lambda_0=e^{-\mathcal H}\), where \(\lambda_0\) is the largest physical eigenvalue, and write \(N_t=2\nu\) with \(\nu\) integer or half integer, \(\mathcal Z=\operatorname{Tr}_{\rm phys}S^{2\nu}\). Define \(A_\epsilon=S^\epsilon a S^{\nu-\epsilon}\). At integer \(\epsilon\) in the strict half this is the actual local positive-time pin half-amplitude; at noninteger \(\epsilon>0\) it is the native transfer regularization, **not** a new fractional-time Wilson site or a new regulator. Its reflection norm is exactly \(\omega_\epsilon=\|A_\epsilon\|_2^2/\mathcal Z\ge0\). Let \(P_{>L}\) project to physical \(\mathcal H>L\), and \(0<\epsilon\le\epsilon_0\) with \(2(\nu-\epsilon_0)>1\). The actual normalized form displacement satisfies
\[
\begin{aligned}
 d_\epsilon
 &:=\frac{\|A_\epsilon-aS^\nu\|_2}{\sqrt{\mathcal Z}}\\
 &\le \epsilon L\|a\|
  +\frac{\|P_{>L}aS^\nu\|_2}{\sqrt{\mathcal Z}}
  +\epsilon\|a\|\frac{\|\mathcal H S^{\nu-\epsilon_0}\|_2}
                          {\sqrt{\mathcal Z}},\\
 \left|\omega_\epsilon-\frac{\|aS^\nu\|_2^2}{\mathcal Z}\right|
 &\le 2\|a\|d_\epsilon .
\end{aligned}
\]
For the first two terms, split \((S^\epsilon-I)aS^\nu\) at \(L\) and use \(1-e^{-\epsilon h}\le\epsilon h\) on the lower part. For the last term, use \(|e^{-h(\nu-\epsilon)}-e^{-h\nu}|\le\epsilon h e^{-h(\nu-\epsilon_0)}\) and \(\|S^\epsilon\|\le1\). The Hilbert–Schmidt Hamiltonian factor is finite since \(2(\nu-\epsilon_0)>1\) and \(S\) is trace class. Schatten Hölder gives \(\|A_\epsilon\|_2/\sqrt{\mathcal Z}\le\|a\|\), proving the last line. First take \(\epsilon\) to zero at fixed \(L\), then take \(L\) large; the tail tends to zero since \(aS^\nu\) is Hilbert–Schmidt. This is a finite-cutoff estimate on the **true** thermal normalization, not a bound uniform as lattice cutoff or volume changes.

The limit is the operator norm form \(\omega(a^\dagger a)\), not the literal collision \(\omega(B)\), and the difference is exactly \(\omega(\kappa_f)>0\). One can make an explicitly contact-completed boundary prescription by adding that contact, but this changes the literal coincident product. It must not be presented as reflection positivity of the original full time-zero algebra. The obstruction does not rule out tests vanishing at time zero, positive-time smearing with only gauge dependencies touching the cut, gauge-only fixed-plane algebras, appropriately restricted even algebras not containing this literal collision, or a renormalized boundary prescription proven to retain the required Ward contacts. Spatial smearing alone does not repair the example if it still defines a nonzero odd fixed-slice pin. No continuum sign is claimed; whether a rescaled contact tends to zero depends on the actual joint limit and source renormalization.
