# The one-link coefficient persists on an open exterior tube

At the original \(N=48\) coupling, start from the [six-aligned-staple enclosure](WARD_NATIVE_LINK_CLOVER_COFACTOR_COVARIANCE.md). Keep the active quaternion unrestricted. Constrain each distinct exterior link in the six staples and the four chosen clover leaves to quaternion distance \(\rho\le10^{-8}\) from the identity. For the squared clover use the unnormalized four-leaf scalar \(f\) at the base where exactly one leaf contains the active link. Telescoping products of unit quaternions in the fixed canonical basis gives
\[
 \|v-6\beta e_0\|\le18\beta\rho,\qquad
 |f-(\pm q_3)|\le15\rho,\qquad |f^2-q_3^2|\le30\rho+225\rho^2 .
\]
The genuine hopping subword \(P=R_{33}^2\) stays unchanged. A normalized likelihood whose log oscillation is at most \(2\epsilon\) has total-variation distance at most \(\tanh(\epsilon/2)\le\epsilon/2\) from its reference, where \(\epsilon=18\beta\rho\). This follows by bounding the normalized likelihood with its two extremal values and optimizing the absolute deviation over its mean; the worst case is attained by a two-point tilt. Changing measures on \([0,1]\)-valued \(q_3^2,P\) changes their covariance by at most three times TV. Then at the new measure use \(\mathbb E|P-\mathbb EP|\le1/2\) to bound the additional observable change.

The total loss is at most \((27\beta+15)\rho+112.5\rho^2<4.34\,10^{-6}\) at this \(N\). Thus the conditional covariance is \(>4.50\,10^{-6}\) before the common \(1/16\) clover factor, on a genuine positive-Haar-volume exterior tube. The Wilson factor is strictly positive there. No relative lower bound on its signed physical source mass or comparison against the rest of the exterior follows.

The tube radius improves to \(5\times10^{-6}\) using the actual conditional variances instead of the sup-norm estimate. Directed BigInt enclosures from the same positive even-cosh integrals give \(\operatorname{Var}_0(q_3^2)<0.000221\), \(\operatorname{Var}_0(P)<0.00593\); in particular their product square root is below \(0.001145\). Interpolate the log tilt from the aligned law to the given exterior. Its derivative is bounded by \(\epsilon\), and the covariance derivative is the triple centered cumulant with that increment. Thus the measure shift contributes at most \((e^{2\epsilon}-1)\sqrt{\operatorname{Var}_0(q_3^2)\operatorname{Var}_0(P)}\), using that variances under the interpolation are bounded by \(e^{2t\epsilon}\) times their aligned values. The mark change costs at most
\[
 \big(30\rho e^\epsilon\sqrt{\mathbb E_0 q_3^2}+225\rho^2\big)e^\epsilon\sqrt{\operatorname{Var}_0(P)} .
\]
Radial integration by parts gives \(\mathbb E_0 q_3^2=\mathbb E_0q_0/A\le1/A<0.104^2\). With \(\beta<15.485\) and \(e^x\le(1-x)^{-1}\) for \(0\le x<1\), the total loss is \(<4.43\,10^{-6}\), leaving \(>4.41\,10^{-6}\) on this larger tube before clover normalization. Positivity of its gauge probability does not lower-bound the combined signed source mass.
