# Centered clover covariance and a separated gluino–glue polarization

Use Hermitian Euclidean Clifford generators, ordered planes \(p=(i,j)\), \(i<j\), and the displacement \(z=X-Y=ab\), \(b\in\mathbb Z^4\). The clover components \(F_p^c\) are dimensionless and based at their site anchors. The canonical dimensionless gluino is \(\lambda\). This note treats the Maxwell and free-gluino kernels supplied by [the original signed two-clover comparison](signed_clover_transfer.md) on its stated Ward sequence.

## The site-anchored multiplier

Set \(k_i(q)=2\sin(q_i/2)\), \(v_{ij}(q)=\cos(q_i/2)\cos(q_j/2)\). For \(u\ne0\) define
\[
 P_{ij,kl}(u)=
 [u_i u_k\delta_{jl}-u_i u_l\delta_{jk}
       -u_j u_k\delta_{il}+u_j u_l\delta_{ik}]/|u|^2 .
\]
This is the orthogonal projection \((u\wedge)(u\wedge)^*/|u|^2\) onto the image of the curl. Link-center Fourier phases turn the forward curl into \(i k\wedge\) in face-center coordinates. A centered clover averages the four faces with center offsets \((\pm e_i\pm e_j)/2\) from the site. Their phase average is \(v_{ij}\). The per-color reference covariance of \(F/g\) has site-to-site multiplier
\[
 D_{pp'}(q)=v_p(q)P_{pp'}(k(q))v_{p'}(q)\quad(q\ne0),\qquad
 D(0)=I_6/3. \tag{C1}
\]
The harmonic mode contributes \(I_6/(3N^4)\) at every displacement. Under a \(2\pi\) shift in one coordinate the signs of \(k\) conjugate \(P\) by its diagonal reflection on two-forms, canceled by the signs in the two corner factors. Thus \(D\) is periodic across the Brillouin faces. [Curvature normalization, including the harmonic term](../team_20261124/c14/canonical_source_metric_20261125/continuation/refining_original_ward/inputs/thermal_curvature_covariance.md), [clover phases and barred spin convention, equation (4)](../team_20261124/c14/canonical_source_metric_20261125/continuation/refining_original_ward/inputs/separated_point_split_ward_mass.md).

Write \(D_N(b)=N^{-4}\sum_{q\in(2\pi/N)\mathbb Z_N^4}e^{iq\cdot b}D(q)\) and \(D_\infty(b)=\int_{[-\pi,\pi]^4}e^{iq\cdot b}D(q)\,d^4q/(2\pi)^4\). Uniformly in integer \(b\) and \(N\ge3\),
\[
 \|D_N(b)-D_\infty(b)\|\le C(1+|b|)/N . \tag{C2}
\]
Use periodic cells of side \(h=2\pi/N\) centered at the samples. The bounded multiplier costs \(O(h^4)\) on the \(O(1)\) cells within \(4h\) of the origin. Elsewhere the integrand derivative is bounded by \(C(|b|+1/\mathrm{dist}(q,0))\), since \(P\) is homogeneous of degree zero and \(|k(q)|\ge 2|q|/\pi\) on principal representatives. Shells of radii in \([th,(t+1)h)\) contain \(O((1+t)^3)\) cells. Integrating the cell oscillations costs \(Ch|b|+Ch^4\sum_{t=1}^{O(1/h)}(1+t)^3/t=O(h(1+|b|))\).

## Massless off-diagonal estimate

Let \(G(z)=1/(4\pi^2|z|^2)\), \(H_{ik}=-\partial_i\partial_kG\). Off the origin,
\[
 H_{ik}(z)=\frac{\delta_{ik}-4z_i z_k/|z|^2}{2\pi^2|z|^4},\qquad
 B_{ij,kl}=\delta_{jl}H_{ik}-\delta_{jk}H_{il}
               -\delta_{il}H_{jk}+\delta_{ik}H_{jl}. \tag{C3}
\]
This is the inverse transform of \(P(\xi)\) on \(\mathbb R^4\), restricted away from its contact. The centered lattice stencil satisfies
\[
 \boxed{\|a^{-4}D_\infty(b)-B(ab)\|\le C a^2/|ab|^6,\qquad b\ne0.} \tag{C4}
\]
First take \(a=1\). Cut off near \(q=0\) with a smooth function supported in \(|q|<1\) and equal to one on \(|q|\le1/2\). On a fixed annulus \(1/2\le|u|\le2\), \(k(su)/s=u+O_{C^7}(s^2)\) and \(v_p(su)=1+O_{C^7}(s^2)\). The denominator of \(P(k(su)/s)\) stays uniformly away from zero for \(0<s\le1\). Thus the low symbol difference \(D-P\), restricted to a smooth dyadic annulus of radius \(s=2^{-l}\), has Fourier coefficient bounded by \(C s^6(1+s|b|)^{-7}\). Take either the elementary \(L^1\) bound or integrate by parts seven times along a component with \(|b_i|\ge |b|/2\). The sum for \(s\le |b|^{-1}\) costs \(O(|b|^{-6})\). The larger shells cost \(O(|b|^{-7}\sum_{s>|b|^{-1}}s^{-1})=O(|b|^{-6})\). The high lattice symbol is smooth and periodic and costs \(O(|b|^{-7})\). The high continuum symbol has seventh derivatives \(O(|q|^{-7})\) at infinity, integrable in four dimensions. Cut off at radius \(A\) before integration by parts. All terms differentiated on that cutoff annulus cost \(O(A^{4-7})\) in \(L^1\), giving the same high bound distributionally away from zero. The off-diagonal homogeneity of (C3) restores the powers of \(a\). All constants in (C2)–(C4) are independent of infrared mass and volume.

## Physically normalized mixed pair

For definiteness divide out the color sum by choosing
\[
 \mathcal Q(X)=\frac{a^{-7/2}}{\sqrt3}\sum_{p,c}
          \Gamma_p [F^c_p(x)/g]\lambda^c(x),\qquad
 \Gamma_{ij}=\gamma_i\gamma_j,\quad \overline{\mathcal Q}=\mathcal Q^T C .
\]
This local color singlet is a spinor. The lift acts on \(\lambda\) and the orthogonal two-form representation acts on the curvature indices. Clifford contraction intertwines the two actions. The barred matrix is \(C^{-1}\Gamma_p^TC=-\Gamma_p\). In the separated reference pair the three diagonal color contractions cancel the \(1/3\) from the two sources. For \(S_0(z)=\gamma(z)/(2\pi^2|z|^4)\) the continuum spin kernel is
\[
 K(z)=\sum_{p,p'} B_{pp'}(z)\Gamma_p S_0(z)(-\Gamma_{p'})
       =\frac{3\gamma(z)}{\pi^4|z|^8},\qquad z\ne0. \tag{C5}
\]
Indeed at \(z=r e_0,\ r>0\), \(B\) is diagonal with three electric entries \(-1/(\pi^2r^4)\) and three magnetic entries \(+1/(\pi^2r^4)\). Each \(\Gamma_p\) is unitary with inverse \(-\Gamma_p\). Its conjugation on \(\gamma_0\) gives sign minus on electric planes and plus on magnetic planes. All six terms give a positive coefficient of \(\gamma_0\). Covariance under simultaneous spin and two-form rotation yields (C5) in every direction. Omitting both \(1/\sqrt3\) factors multiplies (C5) by three. A unit \(+1\) eigenvector of \(\gamma_0\) in both slots and nonnegative nonzero endpoint bumps with displacements close to \(r e_0\) give a strictly positive continuum test on disjoint fixed physical supports.

For \(a=1/n,\ N=24n^8,\ d\le|ab|\le H\) with \(d>0\), the physical error in (C2) is \(O_H(n^{-3})\) after multiplication by \(a^{-4}\). Equations (C3)–(C4) give \(O_{d,H}(a^2)\) total error for the clover factor. The physical finite-volume gluino factor differs from \(S_0\) by \(O_{d,H}(a^2)\) at the stated Ward masses by [the free negative-mass bounds](signed_tensor_mass_window.md) and [the off-diagonal Wilson comparison](free_wilson_separated.md). Both factors are bounded on this separated set, so the product error is \(O_{d,H}(a^2)\). To pass from this comparator to the original law, use the [two-clover signed estimate](signed_clover_transfer.md) on each tree-frame spin and color component and multiply its dimensionless error by \(a^{-7}\). On that theorem's sequence this contribution is \(o(a^2)\). Centered-cell quadrature of a smooth compact test against (C5) costs \(O_F(a^2)\) on the separated collar, by Taylor's formula. Rotation preserves the support radius and separation, giving the same rate on the entire physical rotation orbit. The limiting distribution here is a free Maxwell–gluino mixed pair. The critically running interacting hierarchy and same-point source counterterms remain open.

The [exact matrix check](verify_clover_angular_kernel.py) verifies the rank-three curl projection, all four Brillouin face sign conjugations and the full Clifford contraction on the axis and the unit vector \((1,2,2,4)/5\). Its output reports the contraction in units \(1/(4\pi^4r^7)\).
