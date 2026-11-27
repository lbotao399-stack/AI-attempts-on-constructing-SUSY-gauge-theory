# The complete Wilson Ward defect: coherent adjoint and physical strip Ward identity

**Author:** ChatGPT, GPT-6 Astra Pro, `/root/b08_determinant_signal`; human operator Li Botao.  
**Date:** 26 November 2026.  
**Status:** new exact physical source identities. B08 remains open; accepted Wilson score remains 40.

The original compact SU(2) Wilson–Majorana theory, full spinor/color content, periodic links and antiperiodic temporal gluino are retained. The parameters satisfy \(\beta=4/g^2>0\), \(|m|\le1/2592\), and \(\kappa=1/[2(m+4)]\in(0,1/6)\). The original separation \(t=N/3\) is covered below for \(3\mid N\), \(N\ge15\). Both independent integrations in products of physical amplitudes remain complete.

The new result is the actual coherent adjoint of the complete original \(B_0\), including its point-split cubic term, and an exact operator Ward identity on the full physical Hilbert space, proved in an unfixed compact four-step strip between physical boundary wavefunctions. These supply a positive mixed-source matrix for the original \(\chi\) and \(B_0\). They also remove the explicit bare-mass term from the positive defect comparison without deleting any cubic or six-fermion source coefficient.

## 1. The complete original defect and its reflection

The pinned original current identity defines

\[
\begin{aligned}
B_0(x)={}&-R(x)+\sum_a\gamma(F^a)(W\lambda)^a(x)\\
&+\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
X_{(x,\mu),a}D_W+
(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\end{aligned}
\tag{1}
\]

Here \(R\) is the original sum of the product, Bianchi and force defects, and \(W\) is the original Wilson Laplacian. The expression (1) is independent of the bare mass as a field polynomial. The entire cubic term is present.

Use the same antilinear, order-reversing coherent reflection as in the published full-current proof:

\[
\Theta\lambda(x)=-C\gamma_0\lambda(\vartheta x).
\tag{2}
\]

The matrix \(-C\gamma_0\) is real symmetric and squares to the identity. It satisfies

\[
-\gamma_0^*(-C\gamma_0)=(-C\gamma_0)\gamma_0,
\qquad
\gamma_i^*(-C\gamma_0)=(-C\gamma_0)\gamma_i,
\tag{3}
\]

and

\[
(-C\gamma_0)^T C^*(-C\gamma_0)=-C.
\tag{4}
\]

The minus sign in (4) cancels the reversal of the two Grassmann factors in the fermion action. With time-directed shifts exchanged and spatial shifts unchanged, (3) gives the exact covariance of \(D_W\lambda\). Thus the complete fermion action is invariant under (2); no Dirac inverse or Pfaffian sign is used.

The four-leaf clover reflection and the full bivector calculation have already been proved in the published current theorem. They give

\[
\Theta\chi=-C\gamma_0\chi,\qquad
\Theta S_0=+C\gamma_0S_0,
\qquad
\Theta S_i=-C\gamma_0S_i
\tag{5}
\]

at the reflected argument. The time difference changes sign under reflection, while the spatial differences do not. Hence

\[
\Theta\left(\sum_\mu\partial_\mu^cS_\mu\right)
=-C\gamma_0\sum_\mu\partial_\mu^cS_\mu.
\tag{6}
\]

### The original endpoint gauge derivatives

The incoming derivative in (1) is the right Lie derivative on the incoming link:

\[
\sum_b(\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
X_{(x-\mu,\mu),b}.
\tag{7}
\]

Indeed the coefficient of its left variation is \(\operatorname{Ad}U_{x-\mu,\mu}T_a\), so its action on that link is \(U_{x-\mu,\mu}T_a\). Time reflection swaps an outgoing link with the inverse of the incoming one. Inversion takes a left derivative to minus a right derivative and a right derivative to minus a left derivative. Consequently the **sum of the outgoing and incoming derivatives in (1)** changes sign for \(\mu=0\) and is unchanged for a spatial \(\mu\). This is the exact compact-link derivative, including both orientations.

The gauge action is reflection invariant. Its original endpoint-averaged force therefore has this same vector transformation. Combining that fact with (3) shows that \(\sum_{\mu,a}\gamma_\mu E_\mu^a\lambda^a\) transforms by \(-C\gamma_0\). The Wilson Laplacian is reflection even, so \(\gamma(F)W\lambda\) also transforms by \(-C\gamma_0\).

The complete defect \(R\) can now be treated without dropping any of its terms. Rearrange the exact original polynomial identity

\[
\sum_\mu\partial_\mu^cS_\mu
=-\gamma_\mu E_\mu^a\lambda^a
+\gamma(F^a)(D_W\lambda)^a-m\chi
-\gamma(F^a)(W\lambda)^a+R.
\tag{8}
\]

Every other term has the transformation \(-C\gamma_0\), as just proved. Therefore the original full \(R\) has that transformation as a polynomial as well. This use of (8) invokes no equation of motion and no separated-source approximation.

### The cubic term

The bracket in (1) is twice the endpoint-averaged gauge derivative of the **complete fermion action**. Its reflection is therefore minus itself in the temporal direction and plus itself in a spatial direction, by (4) and (7). Meanwhile \(\gamma_\mu\lambda^a\) acquires the same direction-dependent sign in addition to \(-C\gamma_0\), by (3). The two signs cancel. Order reversal introduces no further sign between this bracket and the exterior gluino because the bracket is even. Its internal Grassmann reversal has already been included in (4).

Thus the whole point-split cubic term, with every color and hopping derivative, transforms by \(-C\gamma_0\). Combining all terms of (1) proves the exact field-polynomial identity

\[
\boxed{\Theta B_0=-C\gamma_0B_0.}
\tag{9}
\]

In particular, no coincident continuum Fierz identity has been used to remove the cubic term.

## 2. Four-step marked kernels and the actual adjoint

The complete \(B_0\) can reach two time steps from its center through the translated clover in \(R\). Use a centered four-step marked kernel \(T_\Phi^{(4)}\), whose boundaries lie two slices before and after the source center. It is obtained by inserting the original spatially summed source polynomial \(\Phi\) into the complete coherent kernel on those four steps and integrating every interior gauge and Majorana variable. If the source contains several fermion rows at one or several interior slices, their complete ordered polynomial is inserted before the coherent integration. Products of individually mapped rows are not substituted for that polynomial.

The transfer normalization is the published canonical one:

\[
T=(2\kappa)^{-6N^3}M_gKM_g,
\qquad
Z_N=\operatorname{Tr}_{\mathrm{physical}}T^N.
\tag{10}
\]

A four-step kernel carries the corresponding factor \((2\kappa)^{-24N^3}\). Each canonical gluino in its source is \(\sqrt{2\kappa}\) times the hopping variable inside the pinned coherent map. These prescriptions apply separately to the linear and cubic terms in (1).

For the existing two-step current marks,

\[
T_\chi^{(4)}=T T_\chi^{(2)}T.
\tag{11}
\]

The same definition is used for a four-step \(\partial_0^cS_0\) source. Its original forward-minus-backward difference is exactly

\[
\boxed{
T_{\partial_0^cS_0}^{(4)}
=\frac12\left(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2\right).
}
\tag{12}
\]

The later source at center \(+1\) occupies the last two steps; the earlier source at center \(-1\) occupies the first two steps. This fixes the sign in (12).

The adjoint of a complete four-step kernel reverses all four steps and the complete source order. Applying the exact coherent source-map adjoint identity to (9), including the cubic polynomial and its contacts, proves

\[
\boxed{
\left(T_{B_{0,\alpha}}^{(4)}\right)^\dagger
=\sum_\beta(-C\gamma_0)_{\alpha\beta}
T_{B_{0,\beta}}^{(4)}.
}
\tag{13}
\]

The same relation holds for \(T_\chi^{(4)}\) and \(T_{\partial_0^cS_0}^{(4)}\). For the last source it follows either from (5) and reversal of the difference, or directly by taking the adjoint in (12). All these marked kernels are bounded at each finite regulator. Their restriction to the complete original physical Hilbert space preserves the identities.

## 3. A Ward identity between physical strip boundaries

Choose the original odd variation with its spinor parameter constant on the spatial slice at the source center and zero on the other time slices. It changes gluinos on the center slice and links incident to that slice. It changes no field on either boundary at time \(-2\) or \(+2\).

First take matrix elements between arbitrary smooth **physical** boundary wavefunctions at times \(-2\) and \(+2\), keeping their full Fock-valued dependence. Write these matrix elements as the original unfixed compact strip integral: every temporal link is still integrated with Haar measure. Contracting the interior coherent overlaps reproduces the complete interior Wilson action, with the boundary wavefunctions outside. Perform the Ward integration by parts at this stage, before temporal gauge fixing.

The center-supported variation changes no boundary spatial link or boundary gluino variable, so it annihilates the two boundary wavefunctions and the boundary multiplication factors in this unfixed integral. Its original Haar/Berezin divergence is zero. All varied temporal links are integration variables of the full compact group, so there is no omitted temporal-link variation, external source contact or boundary term.

The local action-variation identity remains the original one: all plaquettes and hoppings touched by the center-supported variation lie inside this strip. Spatial summation of its central derivative vanishes by the original periodic spatial boundary condition. The arbitrary center spinor parameter therefore makes the matrix element of the following sum zero between all such physical boundary wavefunctions.

Only after this integration by parts identify the integral with the positive physical transfer. The temporal gauge change used in that identification can rotate the right boundary. Its action is trivial on the admitted Gauss-invariant boundary wavefunctions; the original compact Haar integrations and physical boundary condition are retained. Thus no action of a gauge-restoring transformation on an unphysical boundary vector is discarded. Density of the smooth physical boundary wavefunctions and boundedness of the marked operators give the identity on the complete physical Hilbert space:

\[
\boxed{
T_{B_0}^{(4)}+T_{\partial_0^cS_0}^{(4)}
+mT_\chi^{(4)}=0.
}
\tag{14}
\]

This is stronger than testing the Ward identity only against the original \(\chi\) probe. It is an identity of the complete integrated source operators on the original physical Hilbert space. It is not a claim about a raw temporally gauge-fixed kernel with arbitrary unphysical fixed boundary data. The cubic term in (1), all coincident terms generated by the coherent map, and every fine-field contraction are necessary to obtain (14).

Equations (11)–(12) give its explicit transfer form:

\[
\boxed{
T_{B_0}^{(4)}
=-\frac12[T^2,T_{S_0}^{(2)}]-mT T_\chi^{(2)}T.
}
\tag{15}
\]

For every pair of original transfer eigenstates this says exactly

\[
\begin{aligned}
\langle r|T_{B_0}^{(4)}|s\rangle
={}&-\frac{\lambda_r^2-\lambda_s^2}{2}
\langle r|T_{S_0}^{(2)}|s\rangle\\
&-m\lambda_r\lambda_s
\langle r|T_\chi^{(2)}|s\rangle.
\end{aligned}
\tag{16}
\]

Every state and every spinor position remain. The factor \((\lambda_r^2-\lambda_s^2)/2\) is the exact centered difference; it has not been replaced by a logarithmic energy difference.

The corresponding local **unintegrated field polynomials** are not being equated. In particular (14) cannot be inserted into a coincident source product without the original Ward contacts. Below it is used only for disjoint complete marked strips.

## 4. Exact mixed readouts in one positive Hilbert form

For any of the complete source pairs under discussion, write \(\mathcal G^{\Phi,\Psi}\) for the original thermal two-point function with a spatially summed sink \(\Phi\) and point probe \(\Psi\). Spatial translation invariance allows both sources to be spatially summed with the exact factor \(1/N^3\). For \(5\le t\le N-5\), the two four-step strips are disjoint and the complete graded coherent multiplication gives

\[
\mathcal G^{\Phi,\Psi}_{\alpha\beta}(t)
=-\frac1{N^3Z_N}\operatorname{Tr}_{\mathrm{physical}}
\left[T^{N-t-4}T_{\Psi_\beta}^{(4)}
T^{t-4}T_{\Phi_\alpha}^{(4)}\right].
\tag{17}
\]

The minus sign is the interchange of the two original odd sources from temporal order zero then \(t\) to the required order \(\Phi(t)\Psi(0)\). The gauge factors are even. This is the same complete graded argument as in the published full-current theorem, now applied to the complete cubic source as well.

Define the sesquilinear form, conjugate linear in its first entry, by the full spinor trace

\[
\langle\Phi,\Psi\rangle_t
=\frac1{N^3Z_N}\sum_\alpha
\operatorname{Tr}_{\mathrm{physical}}
\left[T^{N-t-4}
\left(T_{\Phi_\alpha}^{(4)}\right)^\dagger
T^{t-4}T_{\Psi_\alpha}^{(4)}\right].
\tag{18}
\]

It is positive semidefinite: for equal entries the numerator is the squared Hilbert–Schmidt norm of the complete spinor column
\(T^{(t-4)/2}T_\Phi^{(4)}T^{(N-t-4)/2}\). The powers are nonnegative, the transfer is trace class and injective, and the source kernels are bounded. No spectral restriction is used.

The original two readouts of \(\mathcal G^{\Phi,\chi}\) satisfy

\[
\boxed{
\ell_2(\mathcal G^{\Phi,\chi})=\langle\chi,\Phi\rangle_t,
\qquad
\ell_1(\mathcal G^{\Phi,\chi})=\langle\chi,\gamma_0\Phi\rangle_t.
}
\tag{19}
\]

To fix the signs explicitly, replace the probe in (17) using its adjoint relation. The two resulting spinor contractions are

\[
-C^T(-C\gamma_0)=\gamma_0,
\qquad
-(C\gamma_0)^T(-C\gamma_0)=1.
\tag{20}
\]

These signs belong to the unfolded form (18). They are compatible with the minus sign in the published folded coefficient \(a_j\), whose matrix element is oriented in the reverse transition.

In particular the actual mixed-source Gram matrix is

\[
\boxed{
\begin{pmatrix}
c_2&c_1&b_2\\
c_1&c_2&b_1\\
\overline{b_2}&\overline{b_1}&
\ell_2(\mathcal G^{B_0,B_0})
\end{pmatrix}\ \ge0.
}
\tag{21}
\]

It is the Gram matrix of the complete spinor columns \(\chi,\gamma_0\chi,B_0\) in (18). The fixed Clifford action in the middle column is the original readout operation; no spinor position has been selected. The original B08 amplitudes are real in the stated model, but (21) also displays the conjugates needed without invoking that reality. The \(B_0,B_0\) source contains all two-, four- and six-gluino contributions before integration.

## 5. Exact removal of the explicit mass from the positive defect comparison

Apply (14) in the positive form (18). It gives the original mixed Ward relation and the complete defect norm simultaneously:

\[
b_2=-s_2-mc_2,
\qquad
\langle B_0,B_0\rangle_t
=\langle\partial_0^cS_0+m\chi,
\partial_0^cS_0+m\chi\rangle_t.
\tag{22}
\]

Expansion of this **exact form**, including both mixed terms, proves

\[
\boxed{
c_2\,\ell_2(\mathcal G^{B_0,B_0})-|b_2|^2
=c_2\,\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-|s_2|^2
\ge0.
}
\tag{23}
\]

Every explicit power of \(m\) cancels. This does not remove the implicit mass dependence of the physical action, transfer, kernels or thermal state. It gives an exact physical target for controlling supersymmetry breaking: the variance of the complete supercurrent divergence relative to the original full-current direction, after the full integration.

Equation (23) does not delete the cubic term or replace its complete six-gluino source by a two-gluino polynomial before integration. The reduction is an equality of the fully integrated physical four-step operators, proved by Ward integration before gauge fixing between physical boundary wavefunctions. It can be applied independently in the two disjoint source strips. It is not a conditional coarse-field identity, and it is not valid across a coincident Ward contact without the original contact term.

The positive matrix (21) and equality (23) are the actual-model interface needed for a quantitative determinant/defect comparison. They provide no trajectory-uniform upper bound on the right side of (23), and do not exclude the exceptional one-energy cases in the published discrete-Wronskian theorem. No B08 determinant margin, endpoint signs, physical slope or trajectory-domain control is claimed here.

## 6. Exact verification and source provenance

`verify_full_ward_defect_adjoint.py` checks the full spinor reflection algebra; the original left/right endpoint force conversion; all four directions and three colors of the actual differentiated Wilson hopping; the complete point-split cubic polynomial on all nine sites of its nearest-neighbor support; a complete two-mode coherent source map with nonzero pairing, including every cubic monomial and its contacts; the exact original mixed-readout signs; and the fixed-boundary transfer-word and mass-cancellation algebra.

These are exact rational or Gaussian-rational calculations. The verifier does not treat a finite field model as a uniform interacting estimate. Every imported file's commit, Git blob, byte count and SHA-256 is recorded in `source_registry.json`; the previous full-current theorem is imported from published commit `49e9dd7a2ae46c0b26485fc66c6e12b85be8a299`.
