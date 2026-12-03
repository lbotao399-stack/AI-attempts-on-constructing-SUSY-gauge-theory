# A mixed two-star contact changes the retained quadratic gauge stiffness

Use the same conditional native two-star tangent patch and [quadratic source contact](RG_TWO_STAR_QUADRATIC_SOURCE_CONTACT.md). Introduce positive strengths \(\alpha_1,\alpha_2\) multiplying just the local facing root–leaf quadratic differences, retaining all other native bonds and transported orientations. The facing-leaf precision becomes
\[
 D=\begin{pmatrix}5+\alpha_1&-1\\-1&5+\alpha_2\end{pmatrix}
\]
per color. Completing the square in the exact Gaussian block produces retained cross-root stiffness \(-J I\) with
\[
 J(\alpha_1,\alpha_2)=\frac{\alpha_1\alpha_2}{(5+\alpha_1)(5+\alpha_2)-1}.
\]
The root center variables and determinant normalization are the same as in the original local bridge. At \((1,1)\), one has \(J=1/35,\ \partial_1J=29/1225,\ \partial_1\partial_2J=842/42875\), by direct differentiation. The simultaneous scalar vacuum term is \(-\frac32\log\det D\), whose mixed derivative there is \(3/2450\). Thus the previously isolated contact is not just a vacuum renormalization: the same two active links induce a nonzero mixed response of the retained gauge quadratic. Insert the actual transported color frames in the mixed term. This is a finite patch Gaussian tangent calculation for local sources; it neither tunes the physical bare \(\beta_N\) nor closes a global running gauge match.

## An induced quartic at the next order

For an exactly aligned exterior restrict the two scaled roots to a common Lie axis. The conditional facing-leaf Gaussian means along the axis are \((6x_1+x_2)/35,(x_1+6x_2)/35\). In the retained negative log density at order \(\beta^{-1}\), the coefficient of \(x_1^2x_2^2\) from Wilson bonds is
\[
 -\frac{6[\,2\cdot29^2+5^4+8\cdot6^2\,]}{24\cdot35^4\,\beta}
 =-\frac{2595}{4\cdot35^4\,\beta}.
\]
Indeed insert the leaf means into the homogeneous quartic part of the bare bond differences. The facing differences are \((29x_i-x_j)/35\), and the leaf-leaf difference is \(5(x_1-x_2)/35\); there are four external single-leaf costs per facing leaf. Other released leaves only generate terms in one root. Conditional Gaussian moments involving fluctuations lower the polynomial degree, so do not change the displayed mixed quartic. Exact simultaneous tangent inversion excludes a Wilson cubic at this aligned chart. Haar and a uniformly smooth positive-sea log-Pfaffian tilt contribute at most quadratic in the retained roots through this order, including the cumulant of the tilt's linear term. These claims use the fixed-size localized chart and the stated uniform positive-sea derivative bounds; on a generic nearby exterior additional center terms must be kept. This local coefficient rules out exact closure with merely the quadratic retained action and vacuum factor, not truncation with a proved relevance bound.
