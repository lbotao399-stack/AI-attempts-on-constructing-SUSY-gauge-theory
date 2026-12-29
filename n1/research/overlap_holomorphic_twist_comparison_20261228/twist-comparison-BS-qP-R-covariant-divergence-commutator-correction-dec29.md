# Complete covariant R divergence correction with actual relative Weyl convention

This strengthens the previous total-derivative P/M/N/PC reduction: the earlier identity \(R=-\frac12\operatorname{div}W\) was correctly stated only at free leading order. The covariant correction is computed here in the same physical letter and signed curvature convention, not absorbed into the R coordinate.

Use x=c1,y=c2 odd, \(D_1,D_2\) the chosen covariant null-direction derivatives, \(D_2x=D_1y=z\) in the relative Weyl ideal, \(u=D_1x,v=D_2y\). Let \([D_1,D_2]Z=[\Omega,Z]\), \(\Omega=\kappa_g b\) as in the exact earlier covariant P identity. In raw ordinary convention \(\kappa_g=4g\); in actual selected source keep its true signed normalization. Use **fully symmetric** rank3 dotted jets:
\[
a=c_{111}=D_1u,\qquad
b'=c_{112}=(2D_1z+D_2u)/3=D_1z-[\Omega,x]/3,
\]
\[
c'=c_{122}=(2D_2z+D_1v)/3=D_2z+[\Omega,y]/3,\qquad
d=c_{222}=D_2v .
\]
These are not unsymmetrized D1D2 jets. In particular
\[
D_2u=b'-2[\Omega,x]/3,\quad D_1z=b'+[\Omega,x]/3,\quad
D_2z=c'-[\Omega,y]/3,\quad D_1v=c'+2[\Omega,y]/3.
\]
Set \(R=a\cdot d-3b'\cdot c'\) and
\[
W_1=u\cdot c'-2z\cdot b'+v\cdot a,\qquad W_2=u\cdot d-2z\cdot c'+v\cdot b'.
\]
This matches the earlier free W convention. Since W is gauge invariant, its genuine total derivative equals the covariant Leibniz sum, \(\operatorname{div}W=\partial_2W_1-\partial_1W_2\), not an integration-by-parts quotient.

The required third-derivative commutator identities are
\[
D_2a-D_1b'=-\tfrac23[\Omega_1,x]-\tfrac53[\Omega,u],
\]
\[
D_2b'-D_1c'=-\tfrac13([\Omega_2,x]+[\Omega_1,y])-\tfrac53[\Omega,z],
\]
\[
D_2c'-D_1d=-\tfrac23[\Omega_2,y]-\tfrac53[\Omega,v],
\]
with \(\Omega_i=D_i\Omega=\kappa_g b_i\). Derive each by applying the covariant commutator before imposing the relative Weyl identity; e.g. \(D_2a=D_1D_2u-[\Omega,u]=D_1^2z-[\Omega_1,x]-2[\Omega,u]\), while \(D_1b'=D_1^2z-\frac13([\Omega_1,x]+[\Omega,u])\).

Expand div W. All terms with a derivative on the first spin combine to exactly \(-2a\cdot d+6b'\cdot c'=-2R\); the four explicit curvature terms from the first differentiated spin cancel pairwise. Terms with derivative on the high spin are
\[
u\cdot(D_2c'-D_1d)-2z\cdot(D_2b'-D_1c')+v\cdot(D_2a-D_1b').
\]
Use the actual odd slot order \(X\cdot[\Omega,Y]=-\epsilon(X,Y,\Omega)\), symmetric under swapping X and Y inside ε due the two odd/color signs. In the exact earlier P convention
\[
P_B=\epsilon(x,v,b_1)-\epsilon(x,z,b_2)-\epsilon(y,z,b_1)+\epsilon(y,u,b_2),\qquad
P_C=\epsilon(u,v,b)-\epsilon(z,z,b).
\]
Combining gives
\[
\boxed{\operatorname{div}W=-2R+\frac{2\kappa_g}{3}P_B+\frac{10\kappa_g}{3}P_C,\qquad
R=-\tfrac12\operatorname{div}W+\tfrac{\kappa_g}{3}P_B+\tfrac{5\kappa_g}{3}P_C.}
\]
The independent exact exterior/color polynomial checker expands all odd slots in three colors and the three independent curvature vectors \(\Omega,\Omega_1,\Omega_2\); 39 nonzero monomials agree identically. No equations of motion in the curvature sector were used.

**Physical scope.** This is a true lower operator identity in the declared relative covariant spin-jet algebra. Implement W at its actual weight six with true physical derivative profile and retain the exact source FE/contact corrections, original selected scalar and actual moving normalization. R's lower two-spin mixing line thus has a representation by a lower derivative field plus two explicit O(g) three-slot terms. In the same relative pure-three-spin target the prior leading \(T/g\) limit preserves b-count; \(\kappa_g qP_B,\kappa_g qP_C\) cannot feed that target at order g² under the same bounded normalized actual source coefficient conditions. Their contributions in other channels are not deleted. This may reduce a same-scheme A1 mixing/charge read to the true lower W profile plus known covariant source correction, but does not determine A1 or qP. Actual source-relative FE and compact restoration are still required. No numerical match or full Q2.
