# Native approximate supercharge: exact defect, time-width gain, and a nonlinear spatial gain

This uses one original signed Wilson–Majorana thermal transfer throughout. It pays two pieces of the native low-gap derivative test, but not its required nonzero overlap or its complete critical leakage. The complete mark is not replaced by an auxiliary gauge probability, a free propagator, or a fixed-cut contact norm.

## 1. Exact complete marked Ward-defect representative

On the actual \(\mathrm{SU}(2)\) AP torus take the spatial sums of the native clover operators \(\chi=\chi^E+\chi^B\), \(T_0=\gamma_0\chi^E\), \(S_0=\gamma_0\chi-2T_0\). All terms keep their original spatial Clifford order. Use
\[
 D O(x_0)=\tfrac12[O(x_0+1)-O(x_0-1)],\qquad
 C O(x_0)=\tfrac12[O(x_0+1)+O(x_0-1)] .
\]
The frozen [inside-clover identity (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_signed_overlap_20261201/source/complete_inside_clover_source_identity.md) gives its exact remainder \(\Phi\): it is the entire temporal transported-curvature difference with forward and backward Wilson projectors and shifted gluino, plus the entire spatial reindexed transport term with its opposite sign and original order. Define the zero-momentum Wilson field-equation insertion
\[
 \mathcal E(x_0)=\sum_{\boldsymbol x,a}\gamma(F^a(x))(D_W\lambda)^a(x).
\]
Then \(\mathcal E=(1+m)\chi-C\chi+DS_0+\Phi\) exactly; the temporal antiperiodic continuation of \(\lambda\) is retained in every term.

The equation \(\mathcal E=0\) holds as an identity of **disjoint native marked transfer operators**, not of literal coincident Grassmann source polynomials. Indeed its original finite Berezin insertion is a gauge-coefficient contraction of \((CD_W\lambda)_i\). At fixed gauge field, Gaussian integration by parts against any Grassmann polynomial with gluino support outside its equation row vanishes; this is a polynomial identity even when the oriented vacuum Pfaffian is zero. In particular one may use its own coherently reflected test at a disjoint slice/slab of the original thermal torus. Construct its common-width bounded marked operator \(M_{\mathcal E}\) by the same ordered outer-product coherent map: the three possible gluino slots (past/current/future) and the finitely many scalar clover/transport coefficients are within a fixed time slab, with no mark on the remote seam. Adjoints are given by reversing the slice order and taking the conjugate local coefficient kernels, as for the [native complete source trace](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/endpoint/complete_source_plane_transfer_defect.md). The reflected pairing is the positive norm \(\|T^r M_{\mathcal E}T^s\|_2^2/(N^3Z_N)\), for positive unmarked powers, by the original AP coherent trace. It is zero by the disjoint field-equation identity. The true physical \(T\) is injective with dense range at \(\beta>0\) on the signed mass interval, so \(M_{\mathcal E}=0\) on the physical space. This proves the common-cut equality of all marked amplitudes, not only of two projected Ward rows. Coincident EOM contact and other literal same-slice products remain governed by the original Berezin identities.

Let \(Q_A=S_0+A T_0\) with the proposed real mixing coefficient, without assuming that a fitted \(A\) yields a supercharge on an interacting continuum domain. The disjoint exact identity is
\[
 \boxed{D Q_A=
 (1-A/2)\{(C-1)\chi -\mathcal R\}
 +(A/2)\gamma_0 D\chi,\qquad \mathcal R=m\chi+\Phi .}
\]
Equivalently the propagating representative of the cutoff operator in \(DS_0=-m\chi-\mathcal B_0\) is \(\mathcal B_0=\Phi-(C-1)\chi\). This is a representative in the native marked separated algebra; it does not delete the microscopic cubic terms or source variations in a local identity with coincident contacts. An \(A,m\) fit making two linear projections of \(DQ_A\) vanish gives **no** estimate of the full reflected square of \(\mathcal R\).

The early mixed-angle supplier is also explicit. With the spin rotation chosen in the **source**, not inferred by multiplying a signed readout, take \(V=\gamma_0 Q_A=B+(A-1)E\), \(X=B+E=\chi\), in any original positive spin/parity-projected thermal amplitude space. Let \(e=\|E\|^2,\ b=\|B\|^2,\ c=(E,B)\) there. Then
\[
 (V,X)=b+(A-1)e+A\operatorname{Re}c+i(A-2)\operatorname{Im}c .
\]
At tree \(A=0\), the real overlap is exactly \(b-e\), not the positive sum \(b+e\). Lower bounds on separated E/B covariance in the actual signed ensemble, or another actual odd trial, are needed. A microscopic equal-time Maxwell variance alone cannot pay this angle.

## 2. A genuine \(1/N\) width gain for the centered lattice term

Write \(a_0\) for the early separation, and let \(U_B(a_0)\) be any actual normalized amplitude of the native mark, including arbitrary fixed positive spin and parity projection from the true \(N^3 Z_N\) trace. With \(E=\log(\lambda_r/\lambda_s)\), its two time shifts multiply the amplitude by \(e^{\mp E/2}\); the derivative of a mark at the same center has multiplier \(\pm\sinh E\) and \(C-1\) has multiplier \(\cosh E-1\). The sign depends on the stated orientation but its norm does not. One can use extended-width marks and exact positive powers as in `native_critical_odd_projector_test.md`.

For integer \(h\ge1\), the wider difference \(D_h O=[O(\cdot+h)-O(\cdot-h)]/2\) is the telescoping sum of \(D O\) at shifts \(h-1,h-3,\dots,1-h\). Its amplitude relative to \(D\) is the positive even spectral multiplier
\[
 W_h(E)=\frac{\sinh(hE)}{\sinh E}
       =\sum_{j=0}^{h-1} e^{(h-1-2j)E},\qquad W_h(0)=h .
\]
This is not an inverse derivative on the zero-energy subspace. It uses the true amplified remainder as \(W_h(E)U_{\mathcal R}(a_0)\). In particular each mass term costs an \(h\)-sum unless it is canceled by the actual transported-curvature term.

Let integer \(H>2h\) with \(a_0\pm H\) admitted and before the proposed target \(t=N/3\). For \(E>0\) compare the positive original spectral weights at \(a_0\) to \(a_0-H\), and for \(E<0\) compare to \(a_0+H\). In each case the ratio is \(e^{-H|E|}\), and the same complete kinetic factors and actual \(Z_N\) are present. Put \(G_B(u)=\|U_B(u)\|^2\). Since \(|W_h|\le h e^{(h-1)|E|}\) and \(\cosh E-1\le E^2e^{|E|}/2\), optimization of \(x^k e^{-(H-2h)x}\) gives the three exact thermal estimates
\[
\begin{aligned}
 \|W_h(E)U_{(C-1)\chi}(a_0)\|
 &\le \frac{8h}{e_{\rm nat}^{\,2}(H-2h)^2}
          \sqrt{G_\chi(a_0-H)+G_\chi(a_0+H)},\\
 \|W_h(E)U_{\gamma_0D\chi}(a_0)\|
 &\le \frac{2h}{e_{\rm nat}(H-2h)}
          \sqrt{G_\chi(a_0-H)+G_\chi(a_0+H)},\\
 \|W_h(E)U_{\mathcal R}(a_0)\|
 &\le h \sqrt{G_{\mathcal R}(a_0-H)+G_{\mathcal R}(a_0+H)} .
\end{aligned}
\]
Here \(e_{\rm nat}\) is the base of natural logarithms, to distinguish it from the electric norm. The Gamma matrix is unitary and commutes with the output spin projection, so no signed scalar row or relative spin sign has been introduced.

For example \(a_0=\lfloor N/6\rfloor,\ H=\lfloor N/12\rfloor,\ h=\lfloor N/48\rfloor\) gives \(O(N^{-1})\) for the first coefficient, \(O(1)\) for the second and \(O(N)\) for the unresolved complete mass/transport residual. This is a strict cutoff-scale gain on the same original early-time source norm, without assuming beforehand that \(\chi\) lies in the low-energy band. For the projector test, one still needs a genuine normalized bound on the \(\mathcal R=m\chi+\Phi\) square at these two earlier times (at least order \(N^{-2}\) at the trial norm scale with a sufficiently small constant), as well as control of the \(A\)-weighted first derivative and a mixed-current lower. If only \(m=O(1/\beta)\) is known, the unresolved uncanceled contribution is not an \(O(1/N)\) quantity.

There is also an exact reduction of the positive leakage square to **one** complete defect insertion against the same native trial, at two shifted times. In the orientation where \(D_h\) has amplitude multiplier \(d_h(E)=\sinh(hE)\), define \(J_h(u)=\operatorname{Re}(Q_A,D_hQ_A)_u\), keeping its original spin/parity and \(N^3Z_N\). Then
\[
 \|U_{D_hQ_A}(a_0)\|^2
 =\tfrac12[J_h(a_0-h)-J_h(a_0+h)] .
\]
Indeed the difference inserts \((e^{hE}-e^{-hE})/2=d_h(E)\) into the same positive \(\chi\)-independent \(Q_A\) spectral measure. For the opposite orientation reverse the signed difference. Both marks fit inside the earlier disjoint windows when \(a_0\pm2h\) do. Thus a rigorous Ward bound may use these two **single** defect-vs-\(Q_A\) histories, avoiding a new double cubic-field insertion; it must not replace \(Q_A\) by the original two signed \(\chi\)-only fit rows.

## 3. The wholly spatial cubic Clifford part has a real extra logarithmic-scale gain

There is one piece of \(\Phi\) whose natural-size estimate can be strictly improved in the actual signed regulator. In the spatial reindexed part of (2), split it into
\[
 -\tfrac12\sum_i\gamma[(T_i+T_i^\dagger-2)F]\lambda
 -\sum_i\gamma[\nabla_i^cF]\gamma_i\lambda,\qquad
 \nabla_i^c=(T_i-T_i^\dagger)/2 .
\]
The part of the second term involving three distinct **spatial** Clifford indices is exactly
\[
 -\gamma_1\gamma_2\gamma_3\,\mathcal B_{\rm sp}^a\lambda^a,\qquad
 \mathcal B_{\rm sp}=\nabla_1^c F_{23}+\nabla_2^c F_{31}+\nabla_3^c F_{12}.
\]
There are also Clifford-vector, temporal triple and Wilson-second-difference components; this split does not discard them or assert that their reflected norms are orthogonal.

On a fixed contractible spatial patch containing every path above, let
\(d_{\max}(U)=\max_{p\text{ in patch}}\|I-U_p\|\) in the fundamental norm. Then there is a **pointwise all-field** bound
\[
 \|\mathcal B_{\rm sp}(U)\| \le C\,d_{\max}(U)^2 .
\]
To see why there is no linear term, differentiate the full four-leaf clover at the identity. For each arbitrary infinitesimal midpoint component of the gauge field, the linearization of \(F_{ij}\) has Fourier multiplier
\(\cos(p_i/2)\cos(p_j/2)\,i(\hat p_i A_j-\hat p_j A_i)\), with \(\hat p_i=2\sin(p_i/2)\); the cosines average all four face centers. The centered derivative multiplier is \(i\sin p_k=i\hat p_k\cos(p_k/2)\). In every cyclic term all three cosines are therefore common. The remaining multilinear curl identity \(\sum_{\rm cyc}\hat p_i(\hat p_j A_k-\hat p_k A_j)=0\) is exact at **all** lattice momenta, not merely low momentum. Products differentiating the transports at the identity vanish because the flat clover is zero. To extend the order estimate to every field, gauge away a spanning tree of this finite cubical patch. Each remaining link chord is bounded by \(C d_{\max}\), since its based tree loop can be filled by a fixed finite sequence of conjugated elementary faces and these telescope in the unitary operator norm. Smooth Taylor in a fixed identity chart of those links and the exact cancellation above prove the bound for sufficiently small \(d_{\max}\). Compactness and the bounded clover polynomial extend it to the other fields by enlarging \(C\). The patch is fixed, contractible at sufficiently large original spatial periods, and no smooth fundamental background constraint is made on the signed integration.

Apply the same two physical inputs as in `scale_relevant_original_boundary_contact.md`, the [spatial one-slice Maxwell law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md) and [separate physical mean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_plaquette_coefficient.md) on the isotropic cubic \(N^4\) thermal sequence, \(K>0\) fixed, \(\beta=4\log N/K\), real \(m_N\to0\). They give uniform integrability of \(\beta d_{\max}^2\) under the genuine positive **spatial single-slice marginal** of the original signed AP trace, since \(\|I-U_p\|^2=2(1-q_p)\) and the number of faces is fixed. Also \(d_{\max}\to0\) in probability and \(d_{\max}\le2\). Consequently
\(\beta\,\omega_{\rm AP}(\|\mathcal B_{\rm sp}\|^2)=o(1)\); more explicitly split \(\beta\omega(d_{\max}^4)\) at \(d_{\max}\le\delta\) to bound it by
\(\delta^2\omega(\beta d_{\max}^2)+4\,\omega(\beta d_{\max}^2 \mathbf1_{d_{\max}>\delta})\).
This uses only quadratic uniform integrability, not a conjectural fourth moment or a replacement of the physical thermal partition by the all-AP one.

This coefficient gain passes to the actual odd coherent source norm with no spatial-volume loss. Set \(J=N^{-3/2}\sum_x\mathcal B_{\rm sp}^a(x)G_{123}\lambda^a(x)\) on the spatial slice, \(G_{123}=\gamma_1\gamma_2\gamma_3\). For either canonical component (and then their finite spinor sum), the pinned bounded-coherent estimates give
\[
 \widehat J^\dagger \widehat J,\ \widehat J \widehat J^\dagger
 \ \preceq C M_{N^{-3}\sum_x|\mathcal B_{\rm sp}(x)|^2}.
\]
In each gauge fiber the exact CAR norm of the full linear coefficient is its spatial and color \(\ell^2\) norm, and the half-conjugation bound is uniform in that norm; no triangle inequality losing \(N^{3/2}\) is used. Tensor spinor projections cost a fixed finite factor. Under the original signed AP physical transfer, for a disjoint separation \(u\), termwise weighted Young \(\lambda_r^{N-u}\lambda_s^u\le(1-u/N)\lambda_r^N+(u/N)\lambda_s^N\) gives
\[
 \frac{\|T^{(N-u)/2}\widehat J T^{u/2}\|_2^2}{Z_N}
 \ \le\ C\,\omega_{\rm AP}(|\mathcal B_{\rm sp}(0)|^2)
 =o(1/\beta).
\]
A narrower mark can equivalently be padded by unmarked powers. The estimate also bounds any spin/parity piece of this positive Gram, since it is a restriction of the full sum. This is a real little-o gain over the nominal **bare curvature** scale, not a statement relative to the much smaller actual long-time current \(G_\chi(u)\). The other pieces of \(\Phi\), especially temporal and Clifford-vector transport and their Ward contacts, are still unknown at the required \(N^{-2}\) trial-square scale. This proof does not supply the X3 nonzero low-band margin or any score increase.
