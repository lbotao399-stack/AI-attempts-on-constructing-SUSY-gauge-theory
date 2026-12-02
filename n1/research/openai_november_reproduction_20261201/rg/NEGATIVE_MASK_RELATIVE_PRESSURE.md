# Removing a geometric mask in a conservative negative retained-zero strip

Take a fixed ratio-three depth \(d\) in the actual native forward history, with its common positive retained-zero scalar \(w=\det(c_L)^{1/2}\), \(L=3^d\), and
\[
 D=D_W(m)+L^{-1}Q^Tc_L^{-1}Q,\qquad A=D+\lambda P_B.
\]
Here \(Q\) uses the actual realized coarse links, \(P_B\) is the same finite-hull geometric site mask and \(\lambda>0\) the fixed safe mask parameter as in [the positive pressure comparison](POSITIVE_MASK_RELATIVE_PRESSURE.md). Assume the same uniform masked real gap and bad-cell implication by fixed curvature/noise witnesses there, on a mass window including the small negative values below. Integrate the outgoing gauges by native normalized forward kernels, with their actual tags and noises. This is not a statement conditional on fixed outgoing coarse fields.

For each fixed depth there exist \(b_d,c_d,C_d>0\) such that, for sufficiently large admitted \(N\) of the positive first-body chessboard tilings and \(-b_d/\beta\le m\le0\), the original signed retained-zero \(Z_D\) is positive and
\[
 e^{-C_d V/\beta}\le Z_D/Z_A\le1+C_d e^{-c_d\beta^2},\qquad V=N^4 .
\]
The width \(b_d\) below is conservative, not the previously optimized fine mass coefficient. This extends the actual *geometric-mask comparison* to small negative mass; the angular restoration itself follows the [prior funded retained-zero forest method][funded].

## Forced angular rectangle fibers of the actual finite-depth law

As in the [four-dimensional Neumann forest][forest], use disjoint open rectangles of side \(\Theta(\sqrt\beta)\); call a rectangle bad when its covariant internal half-Laplacian has minimum at most \(\delta=u_d/\beta\). Write \(P_E\) for their site union. Add the angular correction \(\delta P_E\) to both \(D\) and \(A\), and optionally force it on one additional target rectangle. For \(0<\theta<1\) fixed and \(m\ge -\delta/2\), e.g. \(\theta=1/4\), both positive precisions have real part at least \(\theta W+c u_d/\beta\), by the internal Neumann lower bound on every unmarked rectangle and the positive gauge-crossing form. The actual compressed penalty is nonnegative. The charge-normalized signs are positive by accretivity.

Fix the primitive tag seeds (inverse CDF), primitive noises and every exterior fine link. Force the target mass correction throughout this conditional fiber. Vary one fine internal link of this rectangle. Other angular flags do not change because they use internal links of other rectangles; the target flag is forced. Native finite-depth locality implies that the remaining change in the precision and contact touches only \(O_d(1)\) site blocks even when geometric flags or tags jump. The two endpoint matrices have the positive lower forms \(H_0,H_1\) just given. On the affine path in precision space the lower form is \(H_t=(1-t)H_0+tH_1\), and \(H_t^{-1}\preceq(1-t)H_0^{-1}+tH_1^{-1}\). The endpoint site diagonals are bounded by scalar periodic heat kernels, with zero mode \(O(\beta/(u_d V))\); their uniform bound for sufficiently large \(N\) can be chosen independently of the fixed \(u_d>0\). The inverse of the interpolated precision between \(H_t^{1/2}\) factors has norm at most one. Its restricted trace against the finite support change is bounded by a constant depending only on the depth and the support size, by the diagonal bound. Therefore the log positive Pfaffian changes by \(O_d(1)\) on that single-link fiber. The same holds for the common contact scalar since it changes on finitely many site blocks with eigenvalues in \([1/3,1/2]\). No differentiability of the tags in the link was assumed.

The unchanged pure Wilson single-link angular Laplace factor in the original forest may thus be multiplied by at most \(e^{C_d}\) in the actual forced fiber, uniformly in the trial directions and all other coordinates. The elementary independent-direction version of the original four-dimensional forest bound has exponent per site approaching
\[
 2\ell u_d+\log 8+
 3\log\!\left(\min\{1,e^{C_d}\,3/(3+4\ell)\}\right)
\]
with fixed Laplace parameter \(\ell\); the small geometric entropy errors are chosen after the strict margin. This is the direct trial in the funded proof, not its optimized flat entropy refinement. In its peeling step the fixed-direction nonforest-edge estimate uses only the one-link conditional bound. The leaf integration of a remaining forest uses independent sphere trial directions and is pointwise in its fixed transports, so no gauge-invariance assumption on the fixed primitive tag seeds is needed. Choose \(\ell\) large enough after \(C_d\), then \(u_d\) small, to make the exponent strictly negative. The preceding diagonal estimate ensures this order of choices is not circular. Returning from forced to adaptive at the target costs a relative factor at most \(\exp(C\delta v)\) on a rectangle of volume \(v\), by the diagonal trace bound along its positive mass interpolation. This is \(o(v)\) in the exponent. Successive conditioning on each rectangle's internal fine links now bounds the probability of any specified defect set by \(\exp(-c_d\sum v)\) in each of the positive angular laws. Both auxiliary measures assign \(O(e^{-c_d\beta^2})\) mass to the union of exceptions, even with \(\exp(C\delta |E|)\) inserted, since each rectangle has volume \(\Theta_d(\beta^2)\).

## Restore sign, then compare the two actual positive auxiliaries

For removing \(\delta P_E\) use the original Grassmann polynomial expansion in site charge pairs, valid even when the unmasked precision is singular. The positive angular precision has uniformly bounded one-site diagonal heat costs. In each \(2j\)-row term its inverse sandwiched by the positive lower form is a contraction, so the absolute Pfaffian minor for any selection of internal mass pairs costs a constant per pair by the determinant Gram bound. Thus the absolute change of normalized vacuum at fixed angular history is at most \((1+C_d\delta)^{6|E|}-1\) in positive angular units. For fixed extra unit external rows, the same bound has the additional factor \((C_d\beta)^j\) for \(2j\) rows. Summing the exception bound gives \(Z_D/Z_{D+\delta P_E}=1+O(e^{-c_d\beta^2})\) and \(Z_{\rm abs,D}/Z_D=1+O(e^{-c_d\beta^2})\). For \(A\) the same ratio follows either this way or from positive monotonicity and equality on the good angular set. Nothing divides by the unmasked fieldwise Pfaffian.

On one fixed history interpolate the geometric positive mask between the two angular auxiliaries. Their common lower form is the same, so
\[
 0\le \log\frac{p(A+\delta P_E)}{p(D+\delta P_E)}
 \le C_d\lambda\,\operatorname{rank}P_B .
\]
The normalized \(A+\delta P_E\) law still has expected mask rank \(O_d(V/\beta)\) by the first-body distinct-defect estimate and the \(e^{O_d(V)}\) global density tilt. Here the uniform safe \(A\) gap bounds its angularly increased weight below; the common scalar is retained. Jensen gives \(Z_{D+\delta P_E}/Z_{A+\delta P_E}\ge\exp(-C_d V/\beta)\), and the upper bound is one by accretivity. This proves the claimed original comparison including the actual signs. It also transfers the macroscopic bad-volume tail up to the additive angular exception \(O(e^{-c_d\beta^2})\) in absolute true retained-zero normalization.

The pressure deficit is still extensive, and the constants may degrade with depth. This neither reaches the critical strip required by the original Ward mass nor supplies a uniform conditional coarse effective denominator, next-shell signed admission, or score increment.

[funded]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/conditional_angular_forest.md
