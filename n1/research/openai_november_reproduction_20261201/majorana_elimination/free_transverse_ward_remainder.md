# Angular and transverse pieces of the free Ward-breaking remainder

This is a momentum-resolved free comparator calculation, not a new
signed source bound. Use the pointwise clover determinant in
[the original two-plane residue](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md)
and the scaled breaking in
[the original signed microscopic spectrum](full_ward_breaking_spectrum.md).
Let \(n\) be a unit photon direction, \(v\) a unit transverse polarization,
\(\alpha=(1+\sum_i n_i^4)/4\), and \(y=R(E_g+E_f)\) with \(Rr\to y/2\).
In units of the leading full mass spinor density, the scaled
breaking's scalar coefficient at fixed direction and polarization
is \(\alpha y^3/16\). The explicit mass contribution in the breaking
cancels the mass-dependent parallel term in the two-plane coefficient.
The pointwise Schur complement transverse to the mass spinor has
leading squared amplitude
\(y^6(n^{\circ3}\cdot v)^2/1024\), by scaling the pinned
\(r^4(n^{\circ3}\cdot v)^2/64\) plane determinant and the derivative.

Subtract the angle-averaged scalar multiplier \(y^3/40\).
The squared residual then has two orthogonal contributions after
the isotropic direction and polarization average:
\[
 y^6\frac{\operatorname{Var}(\alpha)}{256}
      =\frac{y^6}{134400},\qquad
 y^6\frac{\mathbb E(n^{\circ3}\!\cdot v)^2}{1024}
      =\frac{y^6}{53760}.
\]
Here \(\mathbb E\alpha=2/5\), \(\mathbb E\alpha^2=17/105\);
the transverse average is
\((\mathbb E\sum n_i^6-\mathbb E(\sum n_i^4)^2)/2=2/105\).
The sum is \(y^6/38400\) as in the pinned signed energy limit.
With the original radial density \(y^3/6\) and \(e^{-sy}\) tilt,
the two clock coefficients are \(9/(20s^{10})\) and \(9/(8s^{10})\).
Even arbitrary scalar multipliers allowed to see the direction and
polarization can remove only the angular-parallel part: \(5/7\) of
this corrected comparison norm remains (equivalently \(1/35\)
of the unmodified squared norm).

## A free pole check for a new test operator

Set \(d_i=\sin k_i\), \(e=(\sinh E_g)v'\) in the pinned four-leaf
Fourier convention, and let \(e_\parallel=d(d\cdot e)/|d|^2\).
Linearly polarizing the same Clifford trace, the electric norm is
a scalar times the coefficient dot product, and its real mixed
trace with the magnetic blade \(b\) is
\((d\times e)\cdot b/\sinh E_f\). Therefore the electric
longitudinal part is orthogonal in that free Gram to the transverse
electric and magnetic parts. The transverse electric–magnetic
Gram has zero determinant for this same polarization: substituting
\(e_\perp\) in the pinned determinant kills \(d\cdot e_\perp\).
Thus up to its small projection onto the full spinor, the leading
independent polarization is supplied by the longitudinal electric
piece.

Take the later free fermion wave at momentum \(-k\), and use
the positive-time pole convention
\((w-\Gamma\sinh E_f-i\gamma(d))\psi_f=0\);
here \(\gamma(d)=\sum_i d_i\gamma_i\).
Then the exact on-shell longitudinal electric blade obeys
\[
 \Pi_\sigma\Gamma\gamma(e_\parallel)\psi_f
   = i(d\cdot e)\,
       \frac{\sinh E_f-\sigma w}{|d|^2}\Pi_\sigma\psi_f .
\]
It follows by left-multiplying the pole equation by \(\Gamma\).
In the \(m=O(R^{-3})\), \(r\asymp R^{-1}\) comparison the fraction
is \(r^{-1}(1+o(1))\) and the later Ward multiplier
\(\sinh(E_g+E_f)+\sigma m\) is \(2r(1+o(1))\).
Thus in this fixed pole convention the leading independent
amplitude agrees with twice the free centered divergence factor
\(i\,d\cdot e\) multiplying the spinor. A simultaneous change
of Fourier or electric-blade phase changes the comparison
convention, not the squared constants above.

This is an on-shell *later-endpoint* flat test. A gauge-covariant
centered spatial divergence of the native electric clover is a
candidate new source on the **unchanged** original action. Its
complete time-reflected coherent adjoint, literal link contacts,
and direction-resolved signed marked comparison are unproved.
The result is not an interacting improvement, an action deformation,
or evidence for the fixed negative Ward endpoint.
