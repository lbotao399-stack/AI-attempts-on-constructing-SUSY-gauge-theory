# B02 strict actual finite-profile Gram at the running coupling

Use the canonical spatial \(2^3\), even AP time \(T\ge4\), the actual unnormalized crossing weights and exact positive half-only factors of B02_SYMMETRIC_SPATIAL_ONLY_LOCALIZATION_POSITIVE.md. At the two nominated cuts use the literal ordered dual-top insertion and arbitrary linear omitted two-seam color tensors in this same fixed spin sector. Vary one positive-half cut endpoint along \(a_i B\), \(i=1,\dots,m\), where the \(a_i>0\) are distinct fixed bounded amplitudes and \(B\) is the transverse projection of the two closing winding chords with independent color directions from that calculation. The opposite endpoint uses one common nonzero multiple of the same cochain. Real spatial links are exponentials at scale \(\varepsilon=\beta^{-1/2}\); any internal profiles can vary in uniformly bounded sets. Reflection supplies the negative-half profiles. The distinct amplitudes change actual spatial plaquettes (and loop holonomies). Their normalization is not an artificial gauge fixing of an off-diagonal cut partition.

## Strict leading gap

At the variable cut, the leading literal Gaussian-Haar kernel retains its true unnormalized crossing factor. The feature of degree \(n\) for a cut color row \(x\) of profile \(a_iB\) is
\[
 \frac{e^{-a_i^2\|B\|^2/2}}{\sqrt{n!}}\,P_n(x\otimes (a_iB)^{\otimes n}),
\]
where \(P_n\) is the orthogonal projector onto invariants for simultaneous color rotation. Its positive common Gaussian determinant is unchanged. At the other cut use the same feature with its own actual orientation (transpose acts consistently as in the prior unnormalized Gram theorem).

Select two **edge linear functionals** on the cochain that produce independent color vectors \(u,v\) when evaluated on \(B\). They exist because its true transverse color rank is two. The homogeneous polynomials in a general cochain \(Y\) and cut vector \(x\)
\[
 (x\cdot u(Y)) |u(Y)|^{2k},\qquad
 (x\cdot v(Y)) |u(Y)|^{2k},\qquad
 x\cdot(u(Y)\times v(Y))\,|u(Y)|^{2k}
 \quad (k=0,\ldots,m-1)
\]
are invariant under the actual \(SO(3)\) action, where \(u(Y),v(Y)\) are those edge linear functionals. They are linear in \(x\); polarization of the other factors therefore gives actual dual vectors in the corresponding feature spaces of degree \(2k+1,2k+1,2k+2\). Testing a linear combination of features against these vectors ignores the projection \(P_n\) exactly. At the fixed cut the \(k=0\) versions span all three color duals because \(u,v,u\times v\) are independent, so its full color feature is injective.

Use the two-cut tensor of these dual tests. If a sum of the features associated with arbitrary two-seam color tensors \(X_i\) is zero, testing with any of the three fixed-cut duals gives a vector \(x_i\) in the variable-cut color slot. The above variable-cut tests produce, for \(w=u,v,u\times v\), equations
\[
 \sum_{i=1}^m (a_i^2)^k e^{-a_i^2\|B\|^2/2}a_i^{d_w}(w\cdot x_i)=0,
 \qquad d_u=d_v=1,\quad d_{u\times v}=2.
\]
The common positive factors \(|u|^{2k}/\sqrt{n!}\) cancel in each row. The actual Vandermonde in distinct \(a_i^2\) is invertible; the positive column factors never vanish. Thus each \(x_i=0\) for each fixed-cut dual, hence each \(X_i=0\). This proves strict positivity of the leading Gram on the full \(9m\)-dimensional block. It also gives a constructive lower singular bound in terms of the inverse finite Vandermonde, the three color bases and the finite norms of the selected invariant tensors; no sign claim is made for colliding or zero amplitudes. Any common positive half-only scalars multiply features separately, never dividing by a pair-dependent cut mass.

## Uniform transfer to actual finite coupling in this fixed profile block

Retain the true finite-temperature internal and unnormalized cut sheet factors and the complete ordered four-slot Pfaffian; in particular no nonprimitive product is dropped before the comparison. The exact half-only division used in the native null expansion preserves inertia by positive congruence. Uniformly on the fixed bounded profiles the rooted temporal shapes satisfy \(\Pr(\max_x|\xi_{t,x}|>R)\le Ce^{-cR^2}\) per normalized internal sheet and per common-saddle-scaled cut sheet, by the true rooted graph and collar argument in B02_NATIVE_UNIFORM_NULL_EXPANSION_AND_SIGN_CERTIFICATE_0742.md. The scaled cut total masses are uniformly bounded and their actual leading laws differ by \(O(\varepsilon\operatorname{polylog}(1/\varepsilon))\): keep their unnormalized densities, clip only the tails and expand the genuine scaled Wilson action and smooth collar/Haar density on the rooted chart. This comparison does not require agreement of the endpoint amplitudes between different half profiles.

Choose seam neighborhoods of temporal radius \(L=A\log(1/\varepsilon)\) (or all sheets when they cover the torus). Compare the native donor only with the history that clips remote shapes to zero, keeping their actual root transports. Both histories are genuinely admitted: remote anchor-constant shapes with original spatial links of size \(O(\varepsilon)\) keep every touched plaquette in the collar. Exact overlap-sign contour resolvents with weighted exponential locality then compare all four actual source entries by \(O(e^{-cL})\), uniformly in \(T\), since the source rows live on the cuts and the fixed spatial volume is eight. This clips the **reader only**, not the original distribution. Inside these neighborhoods the original shape sizes are at most \(R=A'\sqrt{\log(1/\varepsilon)}\) except on mass \(O(L e^{-cR^2})\). Flatten all remaining shapes and spatial profiles in the reader while keeping their actual roots. This changes its finite-range Wilson donor by \(O(\varepsilon(1+R))\) in operator norm (bounded stencil degree, no volume factor), and so changes the overlap entries by the same order via the gapped contour. The source color rows in these nominated frames are the exact fixed orthonormal rows, with only finite cutoff source scales removed by positive factors. The ordered Pfaffian has fixed degree in uniformly bounded entries. Its limit is therefore the primitive ordered pair of actual cut anchor matrices; both nonprimitive products are \(O(\varepsilon(1+R)+e^{-cL})\) before averaging, rather than assumed identically zero. Outside the shape event the original bounded polynomial incurs at most its stated small probability.

The flat shape ordered reader depends only on the two actual crossing roots; every normalized internal sheet integrates to one. Apply the cut-law comparison above to these two factors. For this fixed number of amplitudes the resulting Gram entry error is \(O(\varepsilon\operatorname{polylog}(1/\varepsilon))\), with a constant independent of even \(T\) and internal bounded profiles. Thus the original entire reflected Gram is strictly positive for sufficiently large **finite** \(\beta\) on this chosen finite block; after the fixed common positive factors its gap is at least half its leading strict gap. This applies in particular along growing even \(T\) and the original running coupling. Sufficiently concentrated ordinary nonnegative spatial-only half bumps preserve positivity at every such finite cutoff by continuity: divide each integrated Gram entry by its positive bump masses to recover the nominated matrix limit, a positive congruence. No uniform radius for this continuity assertion is used.

This settles actual finite-coupling sign for a fixed finite family with different boundary invariants, not for all bounded-profile mixtures: coalescing amplitudes, many probes, identical endpoint features and more general positive-half insertions require other control. No comparison to the full original partition changes the finite matrix sign, but no unrestricted normalized physical RP defect bound or score follows.


## Quantitative limitation of using this gap as an unrestricted stability bound

There is no positive leading gap uniform in the number of probes even when their endpoint amplitudes lie in a fixed compact interval \(0<a_{\min}\le a_i\le A\). Fix one unit cut tensor in the same two-cut color space, and choose a unit coefficient vector \(c\in\mathbb C^m\) orthogonal to the \(m-1\) columns
\(\big(e^{-a_i^2\|B\|^2/2}a_i^n\big)_{i=1}^m\), \(n=0,\ldots,m-2\). In this one fixed tensor direction, these exact scalar cancellations kill all variable-cut invariant features through degree \(m-2\), irrespective of the degree-\(n\) color projection. By Bessel's bound \(\|P_n\|\le1\), Cauchy–Schwarz over \(i\), and the fixed other-cut feature norm, the leading Rayleigh quotient is at most
\[
 C m\sum_{n\ge m-1}\frac{(A^2\|B\|^2)^n}{n!}
 \le C m e^{A^2\|B\|^2}\frac{(A^2\|B\|^2)^{m-1}}{(m-1)!}.
\]
This is an explicit loss of spectral margin, not evidence of a negative true Gram: the already established absolute operator approximation cannot by itself control signs uniformly in such growing dimensions. At fixed two probes and \(a_2-a_1=\Delta\), normalizing coefficients to cancel the common degree-zero scalar instead gives an \(O(\Delta^2)\) upper on the leading smallest eigenvalue, by the differentiable feature map with bounded derivative on this compact interval. Thus even a two-probe claim uniform in colliding endpoints would need a *relative* estimate, not the absolute large-\(\beta\) transfer above.

Replay: 33,888 exact invariant-feature and Vandermonde checks. These fixtures verify the algebra, while the true finite-coupling estimate uses the analytical collar/donor comparison.
