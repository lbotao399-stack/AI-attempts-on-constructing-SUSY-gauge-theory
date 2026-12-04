# Native balanced-partner differentiation on separated multipoint words

Keep the original potential-centered positive physical transfer, Gauss projection, signed AP vacuum and complete Grassmann/coherent marks of [the balanced partner](AP_NATIVE_BALANCED_ODD_PARTNER.md). Use the exact cyclic transfer split of [the native complex-clock word theorem](AP_NATIVE_MULTICLOCK_FILTER.md). At each cutoff write \(H=-a^{-1}\log(T/\|T\|)\) on the transfer support, \(S(t)=e^{-tH}\), \(\mathcal T=Na\), and use cyclic physical gaps \(b_i\) with \(\sum_i b_i=\mathcal T\). Work with actual slice insertions, or include every finite-width transfer/vacuum correction needed by that theorem. Each selected slot has the actual bounded Hermitian \(A_i=\operatorname{Herm}(F^{-1}U_iF)\) and its actual partner \(B_i=(F^{-1}U_iF-(F^{-1}U_iF)^\dagger)/(2i)\). At other slots any bounded completed native mark is allowed. A transfer kernel, if present, is projected out on both adjacent separated gaps.

For definiteness write \(A_i(z)=e^{zH}A_ie^{-zH}\) on a spectral cut. Let \(W(\mathbf z)\) be the original vacuum-normalized cyclic word with those insertions, where unshifted factors retain their original order and coherent signs. In this convention the real gap between slots \(i,i+1\) becomes \(b_i+\operatorname{Re}(z_i-z_{i+1})\). The representation by complex transfer powers extends the word to the open tube, whether or not \(A_i(z)\) alone extends boundedly there. If \(b_i\ge d>0\) and \(M=\prod_i\|A_i\|\) (using the original mark at unselected slots), Schatten Hölder gives the uniform bound \(M\) throughout this tube, also at arbitrary imaginary shifts. In particular, simultaneous discs of radius \(d/4\) centered at any purely imaginary shifts remain in the tube. This uses the true common vacuum and physical clock; no norm of a many-body logarithm enters.

## Exact insertion operator

By the native intertwining \(D_i^\dagger T=TD_i\), writing \(D_i=A_i+iB_i\), at finite \(H\) spectral energies the matrix element of \(B_i\) is \(-i\tanh(a(E_p-E_q)/2)(A_i)_{pq}\). The scalar identity
\[
\tanh(x/2)=2\int_0^\infty \sin(tx)/\sinh(\pi t)\,dt
\]
can be seen by expanding \(1/\sinh(\pi t)=2\sum_{n\ge0}e^{-(2n+1)\pi t}\), integrating the sine, and taking the logarithmic derivative of the Euler product for \(\cosh(x/2)\). The sum-integral interchange follows from \(|\sin(tx)|\le\min(1,|x|t)\). Thus insertion of \(2B_i/a\) replaces \(W\) by the following operator in its \(i\)-th clock:
\[
 \mathcal D_{a,i}W(\mathbf z)
 =-\frac2a\int_0^\infty
 \frac{W(\mathbf z+iat\,e_i)-W(\mathbf z-iat\,e_i)}{\sinh(\pi t)}\,dt .
\]
The formula first holds after inserting a spectral projection at all mark slots, with the original vacuum denominator. For each cutoff the projections can then be removed: cyclic Hölder bounds each partial trace, and gives trace-norm convergence uniformly on compact sets of the gap tube. In the integrals, a centered difference is bounded by \(2at\) times a uniform first derivative bound by Cauchy. For several slots apply this argument to mixed differences, dominated by the product of \(t/\sinh(\pi t)\) factors times a mixed derivative bound. Hence dominated convergence and Fubini apply even without norm continuity of the real-time conjugation as an operator on the whole Fock space.

## Uniform multipoint derivative error

For a finite set \(I\) of \(m\) distinct separated slots, write \(W_I^{\rm nat}\) for the actual word using \(2B_i/a\) at each \(i\in I\) and the original marks elsewhere. Differentiating the scalar identity at zero gives
\(\int_0^\infty t/\sinh(\pi t)\,dt=1/4\) and \(\int_0^\infty t^3/\sinh(\pi t)\,dt=1/8\).
Consequently \(\mathcal D_{a,i}\) costs at most the bound on one derivative \(\partial_i\), whereas \(\mathcal D_{a,i}+i\partial_i\) costs at most \(a^2/12\) times the bound on \(\partial_i^3\). For the latter expand along each imaginary ray through second order and use the two third-order remainders. These estimates hold uniformly around arbitrary imaginary shifts. Because the operators commute in distinct slots, telescope the product over \(I\) and apply the simultaneous Cauchy bounds (including when a third derivative occurs at one slot). This yields
\[
 \left|W_I^{\rm nat}\right|\le M(4/d)^m,\qquad
 \left| W_I^{\rm nat}-(-i)^m\Big(\prod_{i\in I}\partial_{z_i}\Big)W(0)\right|
 \le \frac{m}{2}\,a^2 M (4/d)^{m+2}.
\]
There is no use of the divergent operator norm of \(2B/a\) in the bound. The constants do not grow with the spatial volume or \(\mathcal T\) for a fixed number of insertions and fixed \(d,M\). The same statement holds uniformly for real clock perturbations that leave the gap floor unchanged. A different complex-clock convention for the word reverses the corresponding derivative sign; the operand is always the original \(2B/a\).

In particular, if bounded native \(A_i\) words converge on dense real separated configurations on one physical history, complex-clock normality and one-variable uniqueness successively in each coordinate determine the analytic limit locally, and the displayed estimate identifies all finite mixed partner words with the corresponding derivatives. The normal-family argument applies equally to spatially tested marks with uniform norm products, including their native coherent reflections. For finite reflected matrices on a common separated chart, every entry is an actual native ordered word: keep the graded adjoint/order convention and use the estimate entrywise. Positivity of these native Grams then passes to the limiting differentiated entries. One may smear in fixed separated compact time supports, preserving the bound by the product of their absolute \(L^1\) weights. This is not a claim about colliding derivatives, diagonal contact terms, uniformly bounded renormalized \(A_i\), actual critical-history separated limits, or a higher score. The improvement is that, for this source family and separated words, no separate many-body energy estimate or extra partner multipoint convergence assumption is needed once the original bounded words converge.

[Exact finite spectral and multipoint replay](check_ap_native_multipoint_partner_derivatives.mjs).
