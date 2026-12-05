# Exact radial moment sufficiency for a genuine nonflat heavy exterior link

Keep N=36, m=-1/2, β=4 log 36, the original four-link bond/clock Haar conditional with source clocks 0,11 and coupled spectator clocks 5,6, and the original signed cofactors. Let one further *exterior* adjoint Wilson link fluctuate on the same spatial bond at clock 3, with other exterior links frozen to the identity. This is not a simultaneous gauge conjugate of the flat fixture: a plaquette attached to clock 3 with all its other links identity sees its nonflat fundamental trace.

The new link shares no plaquette with any of these four links, so their pure-Wilson conditional measure is exactly unchanged including the 5,6 shared plaquette. The extra link has six identity staples. The physical light dictionary is not involved: retain the same heavy read clock and the source origins for lags 11–13. A magnetic clover can see the link only at its clock and an electric clover at clock ±1. Clock 3 is cyclic distances 3,8,2,3 from the other four clocks, so the two sources cannot use clock 3 at any of the prescribed lags; the maximum separation even after both clover shifts is 10. The staggered AP sources, spin and Pfaffian still see the full change in the inverse.

Write \(u=(b,\mathbf v)\) for the clock-3 quaternion and \(z=b^2\). Fill one new two-orientation spin-column block in the original 24-dimensional compressed AP matrix, giving dimension 30. For the fixed other four links any raw cofactor component has degree at most 4 in this added link since it never directly carries a mark. The two rank-one spin projectors produce two column groups using \(R^\pm-I\); each group uses only degree-two first and second minors, and all third minors vanish. The bottom reader of the cofactor remains in the same factorization. The native 12-node Gaussian cubature for the 0/11 source angle and radii alone cannot be assumed exact at **fixed nonflat** \(u\): joint rotations of just those four integrated links no longer preserve the marks against the fixed new color axis.

There is an exact remedy: before fixing the 0/11 relative-angle representative, rotate the new link uniformly over its own \(S^2\) axis at its fixed \(b^2\). This changes neither the full angle-integrated raw vector nor the new link's pure-Wilson weight, by simultaneous conjugacy and the flat exterior elsewhere. Now the original relative-angle degree and radial-degree proofs apply to the four other links. Integrating the new axis eliminates odd transverse powers, and center parity gives a vector \(I(z)=C_0+C_1z+C_2z^2\) after the true inner four-link integration. This proof concerns the *undivided* raw signed coefficients, not the nonpolynomial absolute normalizer.

Let \(\pi\) be the actual pure-Wilson probability for \(z\), namely the Beta(1/2,3/2) tilt by \(\cosh(6\beta\sqrt z)\). Define \(a(z)=E_W[A\mid z]\), \(a=\int a(z)\,d\pi\), and \(R=F/A\). The actual exterior law under the joint absolute reference is \(d\nu_z=a(z)d\pi/a\), where \(E_\nu[R\mid z]=I(z)/a(z)\) when \(a(z)>0\). The original signed quadratic reader is \(q_B=\bar I^T B\bar I/a^2\), \(\bar I=C_0+C_1m_1+C_2m_2\), \(m_j=\int z^j d\pi\). No replacement of \(a(z)\) is required for this identity: the signed numerator follows by exact cancellation. In particular the exact two-point Gaussian rule for this z law eliminates the fifth link too, even though its discrete measure is singular with respect to the original Haar marginal. This is an exact integration rule for signed rows and must not be called an exact sampler of the absolute law.

## Signed mixing criterion without a bound on full marginal TV

Let an approximation \(\widetilde\pi\) to the exterior *pure-Wilson* measure supply certified \(\varepsilon_j\ge|\widetilde m_j-m_j|\) for \(j=1,2\). With actual measured coefficient bounds, for any fixed row metric \(\|\cdot\|\) (use its compatible dual norm on the original signed reader), put \(e=\|C_1\|\varepsilon_1+\|C_2\|\varepsilon_2\). This gives
\[
 |\widetilde{\bar I}^{T}B\widetilde{\bar I}-\bar I^TB\bar I|
 \le 2\|B\bar I\|_*\, e+\|B\|e^2.
\]
A sharper bound keeps direction outright:
\[
 2|\bar I^T BC_1|\varepsilon_1+
 2|\bar I^T BC_2|\varepsilon_2+
 \sum_{i,j=1}^2 |C_i^T BC_j|\varepsilon_i\varepsilon_j.
\]
These are relative certificates exactly when the bound is smaller than \(|\bar I^TB\bar I|\). The denominator used to set this target must be the post-four-link integrated signal, not the aligned signal. To use it for signs of normalized readers one needs only positivity of both absolute normalizers, e.g. a lower bound on the physical vacuum absolute mean. A statement about *magnitudes* of normalized readers needs their actual normalization ratio. There is no appeal to fast mixing of all observables or a TV closeness between the exact continuous and two-point Gaussian laws.

For the signed-direction noise take \(p(z)=\bar I^TBI(z)\), a polynomial of degree at most two, \(\bar p=\int p\,d\pi\); \(c=2B\bar I/a\). On the original joint absolute law the exact exterior projected relative variance, if \(\bar p\ne0\), is
\[
 \frac{\operatorname{Var}_{\nu_z}(E_\nu[c^TR\mid z])}{(2q_B)^2}
 = \frac{a\int p(z)^2/a(z)\,d\pi}{\bar p^2}-1
 \ \ge\ \left(\frac{\int |p(z)|d\pi}{|\bar p|}\right)^2-1 .
\]
The lower bound is Cauchy–Schwarz, applies also when \(a(z)=0\) by omitting that null stratum, and is sharp over abstract absolute laws admitting \(a(z)\propto |p(z)|\). It is an obstruction from sign-changing original exterior conditional means even if the inner cofactor variance is tiny. An upper certificate requires measured true positive bounds on \(a(z)\), for example \(a(z)\ge |\mathbb E_W F_{\rm vac}\mid z|\). It cannot be inferred from neglecting the \(a(z)\) tilt. Coupling this formula with direct coefficient replay requires the additional axis cubature, below; until then neither its physical numerical margin nor an unrestricted sign is asserted.

## Exact small extra-axis cubature

Every polynomial of the fixed-axis vector \(\mathbf v\) of total degree ≤4 is integrated exactly by the equal-weight 12 vertices of a regular icosahedron of radius \(\sqrt{1-z}\). A direct sphere moment check suffices: the points are the cyclic arrangements of \((0,\pm1,\pm\varphi)\) with independent signs and \(\varphi=(1+\sqrt5)/2\), scaled by \(\sqrt{1+\varphi^2}\). Odd component powers vanish by independent sign flips, and the second and fourth moments are \(\mathbb E n_i^2=1/3,\ \mathbb E n_i^4=1/5,\ \mathbb E n_i^2n_j^2=1/15\). Thus the apparent degree-2 radial rule is exact only after this extra-axis (or an equivalent analytic) average; simply putting the nonflat fifth axis parallel to the other fixed source and running the old 12 cases is not a certificate of the nonflat exterior mean. In fact one can use a rational weighted axis rule: the 6 coordinate points \(\pm e_i\) with each weight \(1/15\), and the 8 cube corners \((\pm1,\pm1,\pm1)/\sqrt3\) with each weight \(3/40\). The total weights are \(2/5\) and \(3/5\); by the same sign/moment check these also match every monomial of degree ≤4 exactly. No score gate closes on the basis of this lemma.
## Practical low-rank cubature without twelve full solves

At fixed spectator coordinates and source Gauss parameters write \(G=\operatorname{diag}(R-I,R^{-1}-I)\) for the external link's two \(3\times3\) color factors. The oriented spin columns of the original native matrix then have the block form
\[
 M=\begin{pmatrix}A&CG\\ D&I+EG\end{pmatrix}.
\]
Here \(A\) is the established four-link 24-dimensional matrix; \(C,E\) contain its original AP free kernels read at the two added endpoints and their oriented spin projections, and \(D\) describes the full response of original four-link column groups to the added endpoint rows. Neither \(A,C,D,E\) depends on the new axis. For one of the original unscaled reader contractions write its border as
\[
 \begin{pmatrix}
 A&CG&r_A\\ D&I+EG&r_E\\ t_A&t_EG&f_0
 \end{pmatrix}.
\]
The original source right-hand side is \(r=(r_A,r_E)\); the unchanged free source term is \(f_0\). The left reader depends on the new link only via \(G\), because the clock-3 link does not enter a source origin. Exactly,
\[
 \det\begin{pmatrix}A&CG&r_A\\ D&I+EG&r_E\\ t_A&t_EG&f_0\end{pmatrix}
 =
 \det A\det\begin{pmatrix}I+XG&y\\ HG&\gamma\end{pmatrix}
\]
with \(X=E-DA^{-1}C,\ y=r_E-DA^{-1}r_A,\ H=t_E-t_AA^{-1}C,\ \gamma=f_0-t_AA^{-1}r_A\). The vacuum equivalently uses \(\det A\det(I+XG)\). After checking the same baseline pivots as the four-link proof, a single 24-dimensional factorization and six extra right-hand sides \(C\) suffice for all axis nodes. The 7-dimensional bordered and 6-dimensional vacuum determinants must be evaluated without division by \(\det(I+XG)\); this handles singular small Schur blocks exactly. Attach the original external clover factors and row signs to these undivided determinants, then integrate spectators by the same exact polynomial table. This computes the proposed axis average with all genuine AP kernels and no orientation-dependent fake normalization.

An additional reduction is optional: expand the \(7\)-dimensional determinant just in the six \(G\)-carrying columns. Cauchy–Binet puts full minors of \(G\) into every term, so each orientation consumes either zero, one, or two color minor degrees. Each selected determinant term is thus averaged exactly by replacing its \(G\) minors with the contractions of
\[
 E[v_i v_j]=(1-z)\delta_{ij}/3,\quad
 E[v_iv_jv_kv_l]=(1-z)^2(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/15
\]
and using the odd-moment zeros; no extra solve per angle at all. In particular, immediately replacing \(G\) by \(E G\) would discard both the mixed product and all second minors. The factored interface identity is analytic; the finite check uses 442 exact modular comparisons for Schur complements (including 7 explicitly singular tested fifth-link Schur blocks), the complete degree-four sphere moment table, and same-degree radial invariance. No native numeric five-link combined result was run. A directional pilot source is separately saved and **not** a four-link Haar certificate at fixed nonflat axis; its batching remains useful only for evaluating individual unaveraged axis nodes.
