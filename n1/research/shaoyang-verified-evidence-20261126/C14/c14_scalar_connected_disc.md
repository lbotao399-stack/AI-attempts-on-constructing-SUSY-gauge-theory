# C14: zero-free local mass-source polydisc and connected response bounds

Use the original negative bare mass reference and signed thermal normalization of [the all-slice scalar bound](c14_scalar_arbitrary_thermal_slices.md). Mark any finite family of original scalar mass variables on arbitrary allowed slices. For a radius vector \(r\ge0\) define the coefficient norm \(\|f\|_r=\sum_\nu |f_\nu|r^\nu\) and \(R=\sum_x r_x\) (including the slice index). Variables at radius zero can be fixed to zero. Let \(z(s)=Z(s)/Z(0)\), \(c=6/(1-t)\). The all-cut theorem gives \(\|z\|_r\le e^{cR}\) with normalization \(z(0)=1\), so \(\|z-1\|_r\le e^{cR}-1\).

For \(R<(\log2)/c\), the coefficient algebra has submultiplicative norm by the Cauchy product, and the Neumann series and logarithm series converge in it. On the actual closed polydisc evaluation has norm one or less; thus
\[
 |z(s)|\ge 2-e^{cR}>0,\qquad
 \|z^{-1}\|_r\le (2-e^{cR})^{-1},\qquad
 \|\log z\|_r\le -\log(2-e^{cR}).
\]
The logarithm is the branch zero at the reference. These log coefficients give every connected scalar mass cumulant after multiplying by the corresponding multi-index factorial, in the original fully integrated physical trace. The analytic complex source polydisc is not an expanded admissible real critical mass range.

For one product probe assembled from separately bounded scalar spatial gauge factors \(E_i\) at its checkpoints, let \(a(s)\) be its unnormalized numerator divided by \(Z(0)\). All-cut trace Hölder gives \(\|a\|_r\le e^{cR}\prod_i\|E_i\|_\infty\). Therefore the actual normalized product-probe response has
\[
 \|a/z\|_r\le \frac{e^{cR}}{2-e^{cR}}\prod_i\|E_i\|_\infty .
\]
These are also bounds after exact full blocked integration on the same signed normalization. This is not a theorem for cumulants among several gauge probes or arbitrary signed binwise history variation: it covers derivatives in the original scalar source variables and responses of a fixed product probe, with capped total dimensionless radius. It does not control fixed coarse terminal normalization, odd/general spin-color sources, thermodynamic convergence, or an actual tuned physical trajectory.

Independent review checked the coefficient algebra, the zero-free implication, factorial convention, and product-probe scope. It is new connected control on the existing scalar subset, not another independent milestone credit.
