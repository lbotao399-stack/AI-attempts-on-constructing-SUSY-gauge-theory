# Why a constant-coefficient differential operator is injective

For every nonzero $p\in\mathbb C[X_0,X_1,X_2,X_3]$, the map
$p(\partial)$ on labels is injective. This includes mixed
polynomials of arbitrarily high degree. It is useful to distinguish
this claim from a statement about relations between *different*
labels. Those relations are considered in [the extension problem](extension.md).

## Localize a smooth configuration

Take any smooth $\Phi$. Multiply both its connection coefficients
and its gluino coefficients by a smooth bump equal to one near the
origin, obtaining [`cutoff`](Localization.lean#L172). The multiplication is performed on the
fields themselves. Higher jets of the resulting configuration are
then computed with that connection.

Locality of the ordinary derivative, of the cross product and of
the covariant derivative lists is proved in [`partial_local`](Localization.lean#L29),
[`curvature_local`](Localization.lean#L39) and [`covs_local`](Localization.lean#L43). Thus [`trim_germ`](Localization.lean#L90) gives
the same reading at zero as before. Near every point outside the
support the trimmed fields vanish, so do their derivatives and
their curvature, and [`trim_empty`](Localization.lean#L126) kills every generator. Since
the allowed raw words are nonempty, [`trim_zero`](Localization.lean#L145) gives a zero
reading for all labels there. A constant field would invalidate
this step.

For any algebraic complex linear functional $L$ on the Grassmann
algebra form
$$
 f_{\Phi,L,V}(y)=L\bigl(\operatorname{germ}(\operatorname{cutoff}
 (\Phi),\operatorname{chart}(y),V)\bigr).
$$
The observations are smooth by [`view_smooth`](Localization.lean#L178), compactly
supported by [`view_compact`](Localization.lean#L181), hence Schwartz. This gives
[`observe`](Localization.lean#L187) on the Euclidean space used by GoT. Evaluation at
the origin gives back the original scalar by [`observe_origin`](Localization.lean#L202).
The family separates labels by [`separating`](Localization.lean#L206).

## A polynomial vanishing on a product of grids

Use lattice axes here. Their permutation to Euclidean derivative
names does not affect injectivity. [`observe_deriv`](Fourier.lean#L37) intertwines
the label derivative with a line derivative in the matching
coordinate. After Fourier transform the scalar multiplier is
$\omega(t)=2\pi\mathrm{i}\,t$ by [`mode_deriv`](Fourier.lean#L55).
Commutativity gives an algebra map [`applyPoly`](Fourier.lean#L123) into the
endomorphisms. [`mode_poly`](Fourier.lean#L133) proves
$$
 \widehat f_{\Phi,L,p(\partial)V}(z)
 =p\big(\omega(z_0),\ldots,\omega(z_3)\big)
   \widehat f_{\Phi,L,V}(z).
$$

Suppose $p(\partial)V=0$. If one observation had nonzero Fourier
transform at some point, continuity would give a neighborhood of
that point on which the polynomial factor vanishes. In a small
product box choose more than $\deg_j p$ distinct frequencies on
each axis. [`wave_grid`](Fourier.lean#L81) is valid for arbitrarily small intervals.
The evaluation map is injective on these polynomials by
interpolation on the product. This proves [`symbol_zero`](Fourier.lean#L89) without
any complex interior assumption on the imaginary axes.
It contradicts $p\ne0$. Every Fourier transform vanishes by
[`mode_vanish`](Fourier.lean#L156). Fourier inversion and separation give
[`torsion_free`](Fourier.lean#L169).

The consequences [`poly_injective`](Fourier.lean#L177), [`cyclic_injective`](Fourier.lean#L181) and
[`deriv_injective`](Fourier.lean#L188) apply to the actual quotient by classical
identities. The Fourier variable in this argument belongs to a
compactly localized observation of smooth data. The proof uses
no assumption about the spectral measure, poles or long-distance
decay of the quantum theory.
