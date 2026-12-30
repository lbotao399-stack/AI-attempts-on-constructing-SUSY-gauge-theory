# Exchange and linearity on the small periodic torus

This gives the sign and linearity convention for
[Periodic functional §§1, 3, 4](../mass_gap_20261227/gap_periodic_functional_dec27.md).
It applies to the separated fields in the $\xi$ calculation.
Use the same ordered limits and the **A** centering in P. This is a
written consequence of the prescriptions, conditional on the stated
existence and null-space results there. The elementary finite identities
below need only the polynomial prescription and nonzero integrated
denominators.

Fix charts with separated closed supports. Within each slot fix a
parity $p_i$ and a weight ceiling, and use the single reference level for
its coordinate space as in
[Short §1, Coordinates](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md).
Then the normalized P word is complex multilinear in the field
coordinates, also multilinear in the profiles, and
$$
 \omega_{\mathrm P}(\ldots,X,Y,\ldots)
   =(-1)^{p_Xp_Y}\omega_{\mathrm P}(\ldots,Y,X,\ldots).
$$
A slot carries its whole field, test and chart through the exchange.
For complexified real labels extend complex linearly. Conjugation of
a test in a reflected field is a separate operation. The empty word
has value one.

## Finite identity

Use [Products (1), (3)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
at the top, with fixed A columns on both geometries. The lift and the
ordered inverse are linear maps at a fixed fit. No fit is differentiated
or changed when a vector varies. Each component of the vector is
tested on a fixed derivative of the profile. Thus the raw insertion is
linear in the vector and separately in the profile. Subtracting the
integrated A expectation times the identity on P has the same property.
That scalar vanishes for odd parity by the change of sign of every
fermion variable. The action and the full Berezin orientation are even.
The centering therefore preserves homogeneity. Identity slots, when
inserted as scalars, are left as scalars.

Use distinct square-zero source variables, one per occurrence, with
the parities of the fields. Multiply them by the corresponding fields
in the order of Products §2. The combined entries are even. Moving the
sources to the front contributes $(-1)^{b(b-1)/2}$ for $b$ odd
occurrences. This is precisely the conversion back to field order and
has **the same value in either list**. Reordering the source monomial
for an adjacent exchange contributes just $(-1)^{p_Xp_Y}$. Equivalently
the two homogeneous Grassmann factors supercommute. This identity
holds before integration. It survives the fixed centered-slot
contractions by taking coefficients in the same source algebra.
There is no scalar between distinct separated labels by
[Translations §2](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
This argument retains the contractions within each composite field.
It does not commute individual letters within a field.

Each square-free coefficient of the full word uses each specified
input exactly once. Berezin extraction and the gauge integral are
linear, and the integrated P denominator is independent of the inputs.
This proves both identities at each common cutoff, even on histories
where the pointwise Pfaffian vanishes. A seam acts by the fixed linear
color transition, with periodic spin in P. Exchanging argument
positions entails no parallel transport around the torus.

## Limits and quotient

Use the same selection for the finitely many words in each identity.
For general profiles apply the identities first to the common dense
sets enlarged by the needed finite combinations, or extend the
identities by the separated distribution bounds of Periodic functional
§3. A partition of unity in each slot respects both identities and
preserves separation. Thus first taking the cutoff limit, then the
period limit gives the displayed rule. By §4 a null vector from A
gives zero in a P slot beside any separated word, including the
empty one. Linearity now gives independence of representatives one
slot at a time. The permutation sign on the quotient is the product
over inversions of pairs of odd slots. In particular, the two even
chiral fields in the pair commute.

No A reflection positivity or A rotation symmetry was transferred to
P. The claims do not prescribe an extension to the coincidence
diagonals or identify fields defined at different reference levels
without the coordinate changes of Short §1.
