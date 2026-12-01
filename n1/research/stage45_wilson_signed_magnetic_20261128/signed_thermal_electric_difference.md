# Exact signed thermal bound for the temporal electric difference

Use compact thermal Wilson gauge theory with one adjoint Wilson–Majorana field, periodic gauge time, antiperiodic fermion time, spatial sides at least two, and temporal period \(N_t\ge2\). Let \(\beta=4/g^2\ge1\) and \(m\) belong to a fixed compact interval \(J\subset(-1,\infty)\). The coefficients of all original source insertions below are normalized by the same physical signed partition \(Z_m\).

For a spatial bond \(\ell=(x,x+\hat i)\) on slice \(t\), take the two oriented time-space plaquettes immediately above and below the bond, both based at \((t,x)\) and oriented in the same \((0,i)\) order. Write their fundamental quaternions as \(Q_\pm=q_{\pm,0}I+2q_\pm^a T_a\), with \(T_a=-i\sigma_a/2\), and put \(\delta q^a=q_+^a-q_-^a\). For a spatial spinor coefficient row \(r(x)\in\mathbb C^{1\times4}\), define the full original dimensionless source
\[
 \Psi_r(t)=\sum_{x,a}\delta q^a(t,x)\,r(x)\lambda^a(t,x).
\]
In words where the other marks are independent of the shared-slice spatial bonds, it has an exact gauge-invariant slice operator \(R_r\) with
\[
 \frac{\operatorname{Tr}_{\rm phys}(T^{N_t}R_r R_r^\dagger)}{Z_m},\quad
 \frac{\operatorname{Tr}_{\rm phys}(T^{N_t}R_r^\dagger R_r)}{Z_m}
 \le \frac{C_J}{\beta}\sum_x \|r(x)\|_2^2. \tag{1}
\]
Here \(T\) is the original positive thermal transfer. If \(t,t'\) have cyclic time separation at least two, the exact ordered two-source coefficient therefore satisfies
\[
 \big|\langle\Psi_r(t)\Psi_s(t')\rangle_m\big|
 \le \frac{C_J}{\beta}\|r\|_{\ell^2}\|s\|_{\ell^2}. \tag{2}
\]
For a physical spatial smear use \(r(x)=a^{3/2}f(x)\), so its row norm is \(a^3\sum_x\|f(x)\|^2\) after squaring. These estimates use the complete canonical source row and all its coherent components. They involve the difference of the two electric plaquette vectors rather than their sum. The final section uses the difference to reduce the complete electric-clover source to midpoint angular momentum plus controlled local terms.

## Haar differentiation in the original gauge variables

Denote the link at the common bond by \(U\) and set \(X_\ell^a f=\left.\partial_\theta f(e^{\theta T_a}U)\right|_{\theta=0}\), with other links fixed. In the original compact gauge variables the two loops can be written \(Q_+=L_+U^{-1}\) and \(Q_-=U L_-\), where \(L_\pm\) are independent of \(U\). In particular they already include the temporal links and their transports at the spatial endpoints. The derivatives of their scalar parts are \(X_\ell^a q_{+,0}=q_+^a/2\) and \(X_\ell^a q_{-,0}=-q_-^a/2\). Let \(W_\pm=\exp[-\beta(1-q_{\pm,0})]\). It follows exactly that
\[
 \delta q^a W_+W_-=\frac2\beta X_\ell^a(W_+W_-). \tag{3}
\]
Haar integration by parts holds also for the original complete Grassmann polynomial coefficient. The temporal gluino hopping uses temporal links only, so the derivative sets the local coefficient on the shared slice to
\[
 -\frac2\beta\sum_a X_\ell^a\big(vF[r(x)\lambda^a(x)]\big),\qquad
 v=e^{-\beta S_{\rm sp}}, \tag{4}
\]
with the canonical coherent densities \(F=F_m^{\rm can}\) and \(F[\cdot]\) of the [thermal source map][source]. This restores the unmarked electric gauge weights and leaves all other slice factors unchanged. Equation (3) is applied before temporal gauge fixing, so it also applies to a plaquette traversing the thermal seam. For a two-source word at cyclic separation at least two, the derivative of one selected shared spatial bond does not hit the other source's gauge coefficient. Thus (4) applies to each factor separately. For adjacent sources an extra derivative of the other source would give a contact term, which is outside (2).

Write the coherent source as \(F[r(x)\lambda^a]=C_{x,a,-}F+FC_{x,a,+}\), where each \(C_-\) is linear in bare annihilators and \(C_+\) linear in bare creators, with row coefficients fixed by the canonical normalization. This identity is the coherent source map before the square-root conjugation. The source \(R_r\) in (1) is multiplication by the sum of (4) normalized on both sides by \((vF)^{-1/2}\). The contraction of gauge adjoint indices makes that map invariant. It is useful to separate the spatial gauge derivative from the Fock derivative.

## Uniform locality of the derivative of the canonical density

Write
\[
 F=L N L^\dagger,\quad L=e^{Q},\quad Q=-c^T A c/2,\quad
 N=\det B\,\Gamma(B^{-1}),\quad 1+m\le B\le7+m .
\]
Here \(A,B\) are the canonical nearest-neighbor pairing and one-particle Wilson matrices. A dot denotes one single-bond left derivative. Both \(\dot A\) and \(\dot B\) have uniformly bounded entries and support on the two bond endpoints with fixed spin and color multiplicity. Even pure annihilation polynomials commute, so \(\dot L=\dot Q L\). Thus
\[
 \dot F=\dot Q F+F\dot Q^\dagger+L\dot N L^\dagger,
 \qquad
 N^{-1/2}\dot N N^{-1/2}=(\operatorname{Tr}H)I-d\Gamma(H),
 \quad H=B^{-1/2}\dot B B^{-1/2}. \tag{5}
\]
The last equality follows by differentiating the determinant and each exterior power after congruence by \(\Gamma(B^{1/2})\). The operator \(d\Gamma(H)\) is the sum of \(H\) on occupied modes and has norm at most \(\|H\|_{S_1}\). That trace norm is uniformly bounded because \(\dot B\) has bounded rank and \(B\) has a common positive gap. The transformation \(F^{-1/2}L N^{1/2}\) is unitary by its product with its adjoint. The first two terms of \(F^{-1/2}\dot F F^{-1/2}\) are quadratic half-conjugations of \(\dot Q\) and its adjoint. The established uniform norm of the linear half-conjugation, applied to finitely many canonical entries, proves the uniform bound on the normalized derivative in (5).

For smearing, this normalized derivative is a uniformly bounded scalar plus a finite sum of products of two linear canonical operators whose coefficient rows are exponentially localized at the bond endpoints. To verify this for the exterior-power term, expand \(H\) over the finite endpoint block of \(\dot B\); its row vectors are \(B^{-1/2}e_j\) based at those endpoints. The inverse square root has exponential weighted bounds from the resolvent integral for the positive gapped nearest-neighbor \(B\). Conjugation by \(F^{-1/2}L N^{1/2}\) preserves exponential localization of these rows. Its linear coefficient matrix is a product of the established [exponentially localized half-conjugation][locality], a nearest-neighbor shear for \(L\), and the two gapped powers \(B^{\pm1/2}\) for \(N^{1/2}\). For the latter positive power use \(B B^{-1/2}\). Products have uniform exponential bounds, by multiplying their diagonal spatial weights or using the summable exponential kernels with a smaller rate. The first two terms of (5) are localized by the same half-conjugation and the endpoint support of \(\dot A\). All bounds hold pointwise in the compact spatial links, uniformly in the torus sizes and in \(m\in J\).

Multiplying a normalized derivative by a normalized \(C_{x,a,\pm}\) on the appropriate side, as dictated by the exact coherent source, produces an odd operator of degree at most three with the same localization. For example,
\[
 F^{-1/2} C_{x,a,-}\dot F F^{-1/2}
 =(F^{-1/2} C_{x,a,-}F^{1/2})(F^{-1/2}\dot F F^{-1/2}).
\]
Denote by \(G_x\) the sum of these fermion derivative factors for a unit spin row at \(x\), without the overall \(2/\beta\). Truncating its linear rows to radius \(R\) about \(x\) approximates it in operator norm by an odd operator on that region with error \(Ce^{-cR}\). For separated supports two odd fermion operators anticommute; taking \(R<d(x,y)/2\) and bounding the errors gives
\[
 \|\{G_x,G_y^\dagger\}\|\le C e^{-c' d(x,y)}.
\]
The same constants apply to all choices of unit spin rows. Schur summation on the cubic graph and the inequality \(\|A\|^2\le\|AA^\dagger+A^\dagger A\|\) show that the fermion derivative term of \(R_r\) has pointwise operator norm at most \(C_J\|r\|_{\ell^2}/\beta\). This uses only locality in the fermion operators at each fixed gauge field.

## Spatial force term and exact thermal bound

The derivative of \(v\) contributes the normalized linear coherent map with row coefficients \(2(X_\ell^a S_{\rm sp})r(x)\). Its pointwise squared norm is at most
\[
 C_J \sum_x\|r(x)\|_2^2 \sum_a |X_{\ell(x)}^a S_{\rm sp}|^2,
\]
by the full CAR row norm and half-conjugation. Each bond lies in finitely many spatial plaquettes. Differentiation of each plaquette price is one half of a rotated quaternion-vector component. Cauchy–Schwarz and \(|q|^2\le2(1-q_0)\) bound the last sum over \(a\) by a constant times the sum of the plaquette prices incident on that bond. The positive spatial slice marginal in the signed thermal state has each plaquette mean at most \(C_J/\beta\), by the [one-plane signed magnetic bound][magnetic]. Its trace against scalar multiplication agrees with this marginal. The force term of \(R_r\) thus has thermal squared norm \(C_J\|r\|_{\ell^2}^2/\beta\) for either adjoint order. Combining that with the pointwise fermion derivative bound proves (1). The exact source map gives the two-slice trace with transfer powers and the two local marks. Matrix-entry Cauchy–Schwarz followed by Hölder gives (2) from the two thermal norms in (1).

## Reduction of both uncut coherent halves to midpoint generators

A single electric plaquette vector attached to a coherent half is in the aligned position when the initial endpoint uses creation or the final endpoint uses annihilation. These are the two bare midpoint electric marks of the [positive irrep construction][spectrum]. At a slice, swapping the forward and backward electric face changes its source by precisely the local operator just bounded, with the appropriate sign. Applying this separately to the two coherent halves moves both unmatched choices to aligned endpoints. This is also seen directly with \(T'=K^{1/2}vF K^{1/2}\), for example
\[
 C_- T'X=(C_-X)T' -K^{1/2}C_-(X(vF))K^{1/2},\qquad
 X T' C_+ =T'(X C_+)+K^{1/2}(X(vF))C_+K^{1/2}.
\]
Here \(X\) commutes with the unmarked gauge convolution and the bare canonical operators. The identities are well defined in the transfer trace, since the finite-cutoff Wilson convolution is smoothing and the local coefficients are smooth. For a leaf based at the other spatial endpoint use the right gauge generator with the corresponding orientation. It has the same Casimir. Thus the full electric clover at a slice, including both coherent halves, is an exact finite sum of aligned one-gap midpoint terms and controlled local slice terms. For clovers with cyclic time separation at least two, their marked gap intervals are disjoint and neither Haar derivative acts on the other clover coefficient.

For an aligned orientation the smeared midpoint term is \(J_r=(2/\beta)\sum_{x,a}C_{x,a}X_{\ell(x)}^a\). Across distinct \(x,y\), the gauge derivatives act on distinct bonds and commute, while the bare fermions anticommute. Therefore the cross-site anticommutators vanish exactly. The on-site norm estimate gives the form bound
\[
 J_rJ_r^\dagger+J_r^\dagger J_r
 \preceq\frac{C}{\beta^2}\sum_x\|r(x)\|_2^2(\nu_{\ell(x)}^2-1). \tag{6}
\]
It also holds with a bond-irrep cutoff in each term. The existing cutoff moment from the positive boundary irrep law supplies \(O(\|r\|_{\ell^2}^2/\beta)\) on the right for \(\nu\le L\beta\). Consequently, replacing only the aligned angular momentum terms of this exact decomposition by their cutoff versions gives an explicit full-spin, all-leaf modified source with both local corrections retained and a separated two-source bound as in (2). For combining midpoint and slice terms, if \(A=K^{1/2}(vF)^{1/2}\), the slice mark in the midpoint representation is \(A R_r A^\dagger=(T')^{1/2} U R_r U^\dagger(T')^{1/2}\) with \(U\) the polar unitary on the common physical space. Thus the extra half powers of \(T'\) belong to the positive time gaps, and the same matrix-entry estimate applies. Relative to the unmodified clover, the remaining estimate is the unrestricted second moment of each angular momentum in (6), on the original signed-state irrep law. The first-moment bound of that law does not give the required volume-independent second moment.

The one-boundary entropy does give a weaker uncut estimate. Put \(Y=\sum_\ell\phi_\beta(\nu_\ell)\). The moment bound \(\mathbb E e^{cY}\le e^{C_J V_s}\) and its exponential tail imply \(\mathbb E Y^2\le C_J V_s^2\). Since \(\nu^2=2\beta\phi_\beta(\nu)+\phi_\beta(\nu)^2\), translation invariance within each orientation and \(\sum_\ell\phi_\beta(\nu_\ell)^2\le Y^2\) yield
\[
 \mathbb E_\beta\nu_\ell^2\le C_J(\beta+V_s).
\]
Thus the uncut full-clover separated two-source bound from (6) is \(C_J(\beta^{-1}+V_s\beta^{-2})\|r\|_{\ell^2}\|s\|_{\ell^2}\). It pays the desired factors on boxes with \(V_s=O(\beta)\). On cubic logarithmic sequences \(V_s\gg\beta\), it leaves the volume-independent second moment open.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage25_20261124/source_transfer_theorem.md
[locality]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage25_20261124/wilson_source_locality.md
[magnetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c409b8fa5bf52ef2bbd29daca1b1a30074f4010b/n1/research/wilson_signed_magnetic_contact/README.md
[spectrum]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/202
