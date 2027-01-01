# The transverse vector and ghost trace at zero radial scale

[Four-link derivation](WILSONFACE.md) · [Mass and inverses](REGULATOR.md) · [Angular moments](ANNULUS.md)

Use \(i\ne j\), \(w=s e_j\), \(\|u\|=1\), and the unhalved
generator \(i\sigma_3\). Write \(J\) for a rescaled operator jet
and \(F\) for its flat inverse. The [mixed trace](ChargeLimit/GLPrice.lean)
at incoming \(u\) is
\[
 p(J,F)=\mathrm{tr}(F(u)J_2(u,w))-
 \mathrm{tr}\!\left(F(u)J_1(u+w,-w)F(u+w)J_1(u,w)\right).
\]
Take the real part of \(p(Q,Q_0^{-1})/2-p(G,G_0^{-1})\) and sum
over the three colors. Call this \(f(r,h,u,s)\) and set
\(P(r,h,u)=\partial_s^2 f(r,h,u,0)/2\).
[`coefficient_s`](ChargeLimit/GLResidue.lean) proves joint smoothness
of this actual derivative on the [safe chart](ChargeLimit/GLChart.lean).

At \(r=h=0\) the entries can be checked separately.

* [`vector_hop`](ChargeLimit/GLSpin.lean) gives
  \[
   (Q_1)_{ab}=\ell[(2u_i+w_i)\delta_{ab}
           +2w_a\delta_{bi}-2w_b\delta_{ai}].
  \]
  The ghost has just the scalar \(\ell(2u_i+w_i)\).
  Both [contact matrices](ChargeLimit/GLContactTrace.lean)
  are \(2\ell^2 I\), in dimensions four and one respectively.
* The two [vector insertions](ChargeLimit/GLTransverse.lean) are
  \(2\ell(u_i I\pm s E)\), where
  \(E=e_j e_i^T-e_i e_j^T\) and
  \(\mathrm{tr}(E^2)=-2\). The [products](ChargeLimit/GLTraceSpin.lean)
  contain the same shifted denominator \(1+2u_j s+s^2\).
* [`total_limit`](ChargeLimit/GLHomogeneous.lean) and
  [`coefficient_limit`](ChargeLimit/GLNumerator.lean) now give
  \[
    f(0,0,u,s)=16-32\frac{u_i^2+s^2}{1+2u_j s+s^2},\qquad
    P(0,0,u)=8(4u_i^2-16u_i^2u_j^2-4).
  \]
  Only a neighborhood of zero external momentum is needed for
  differentiation. At a vanishing denominator the algebraic formula
  uses Lean's totalized inverse and makes no inverse claim.

For \(L\ge1\), [`angular`](ChargeLimit/GLAngular.lean) proves
\[
 \frac1{(2\pi)^4}
 \int_{1\le |x|\le L}\frac{P(0,0,x/|x|)}{|x|^4}\,d^4x
 =-\frac{11}{3\pi^2}\log L .
\]
Here the second and mixed fourth spherical moments are \(1/4\)
and \(1/24\). This equality concerns the homogeneous term of the
Wilson reference. The ultraviolet logarithm of a complete sequence
of blocked actions would require additional estimates on those actions.
