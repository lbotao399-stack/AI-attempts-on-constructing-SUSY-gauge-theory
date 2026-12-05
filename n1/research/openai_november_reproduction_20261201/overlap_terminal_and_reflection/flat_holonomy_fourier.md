# Adjoint overlap flat temporal holonomy vacuum factor is not positive type

New scoped obstruction to importing a particular positive gauge-transfer proof into the positive overlap measure. It is not a counterexample to the original gauge-invariant joint reflected form after Gauss projection and gives no B02 score. The microscopic operator and one-copy Pfaffian convention are the actual adjoint overlap ones, not a Dirac doubling.

Take the physical admitted thermal torus with spatial periods \(2,2,2\), even temporal period \(T\), all spatial links trivial, and a flat temporal holonomy with adjoint charges \(0,\pm1\) and charged phases \(e^{\pm i\theta}\). Such fields have all plaquettes identity and lie strictly inside the original collar. Separate the neutral determinant factor, independent of \(\theta\) and nonzero by AP. Let \(f_T(\theta)\) be the remaining actual two charged colors' product in one physical Majorana Pfaffian, with its positive global orientation.

**Claim.** Real \(f_T\) is a smooth nonnegative \(2\pi\)-periodic function, but infinitely many of its \(U(1)\) Fourier coefficients are strictly negative. In particular its restriction to the torus inside \(SU(2)\) is not positive type as an ordinary holonomy function. Therefore no argument can simply attach the actual unsourced one-copy holonomy factor to the positive-type scalar Wilson temporal kernel and invoke closure of positive-type functions pointwise.

At the spatial periods 2 every \(p_i\) is \(0\) or \(\pi\); set \(W=\sum_i(1-\cos p_i)\in\{0,2,4,6\}\). In a charged temporal mode use \(z_0=e^{ip_4}\), \(u=(z_0+z_0^{-1})/2\), and the AP seam \(z_0^T=-e^{i\theta}\). The donor half-normalized overlap has spin determinant
\[
 \det_\mathrm{spin} D(p)
    =\left(\frac{E_W(u)+W-u}{2E_W(u)}\right)^2,\qquad
 E_W(u)=\sqrt{1+W^2-2Wu}.
\]
This follows by pairing the eigenvalues of the time Clifford matrix twice, with \(\sin p_i=0\). In one Majorana Pfaffian the two charged colors' full determinants are equal on the real torus (change \(p_4\) to \(-p_4\)); their square-root product is exactly the one charged-color spin determinant, not its modulus at a complex point. Its positive continuation on the real torus fixes the algebraic branch in the entire initial annulus. Thus, up to a positive fixed factor,
\[
 f_T(\theta)=\prod_{W=0,2,4,6}
     \left[\prod_{z_0^T=-e^{i\theta}}
       \left(\frac{E_W((z_0+z_0^{-1})/2)+W-(z_0+z_0^{-1})/2}
        {2E_W((z_0+z_0^{-1})/2)}\right)^2\right]^{\binom{3}{W/2}} .
\]
For \(W=0\) the neutral-in-spatial-momentum contact gives no branch at all; the product is a constant times a power of \(2+e^{i\theta}+e^{-i\theta}\), and its only nontrivial complex holonomy zero is at \(e^{i\theta}=-1\). Derive this directly from \(E_0=1\) and \(1-u=(1-z_0)(1-z_0^{-1})/2\); the exponent is fixed by the displayed square. In particular this factor neither cancels nor changes the order of the branch singularity below.

Write \(w=e^{i\theta}\). At \(W>0\) the closest root of the donor square root for a single time variable is at \(z_0=W\) (outside) or \(z_0=W^{-1}\) (inside), since \(1+W^2-W(z_0+z_0^{-1})=0\). In the holonomy plane it is therefore at \(w=-W^T\) or \(-W^{-T}\). The three \(W=2\) spatial momenta supply the unique closest outside holonomy singularity \(w_*=-2^T\), where exactly one branch in each AP time product reaches \(z_0=2\). Along the analytic approach to that point in the annulus, \(E_2(u)^2\) has a simple zero in \(w\) and \(2-u=3/4\) there. Thus that spin determinant has a nonzero simple-pole term and only Puiseux half-order corrections. The other time roots at \(w_*\) have nonzero \(E\) and nonzero spin determinant. Indeed a zero of \(E+W-u\) requires \(1-u^2=0\), but for \(W\ge2\) no such numerator zero exists on the positive real branch at the only possibilities \(z_0=\pm1\), and neither of those is present at \(w_*\) for any time root. The \(W=4,6\) determinants have no singularities there. Consequently
\[
 f_T(w)=c_T(1-w/w_*)^{-3}
       +O_T((1-w/w_*)^{-5/2}),\qquad c_T\in\mathbb R\setminus\{0\}.
\]
The real nonzero coefficient follows either from the conjugation symmetry of the time product or by real radial approach \(w<0\). This is the unique singular point on the outer circle \(|w|=2^T\); each symmetric AP product is single-valued on the open annulus and has an algebraic Puiseux continuation in a slit neighborhood of that circle.

The Laurent coefficient of positive order \(k\) is \(c_T(-2^T)^{-k}\binom{k+2}{2}+O_T(2^{-Tk}k^{3/2})\), by deforming the annular coefficient contour near the single exterior Puiseux singularity (equivalently subtract the pole and apply the elementary binomial coefficient estimates to the convergent Puiseux expansion). The negative-power Laurent part is analytic across the exterior circle and does not change it. For all sufficiently large \(k\) the sign alternates, regardless of the sign of \(c_T\). Positive type on a compact circle would force every Fourier coefficient to be nonnegative, since the integral quadratic form can be tested by the corresponding character. Restriction of a positive-type function on the group to this adjoint-periodic torus would preserve positive type, so it fails here as well.

**Scope.** The calculation is on actual admissible flat external holonomies using the one physical Majorana operator. It specifically defeats an attempt to treat this factor as a positive scalar holonomy transfer kernel. It does not construct a gauge-invariant reflected word of the full theory: positive-time physical insertions need not be able to read the high charged holonomy Fourier modes, and gauge integration/Gauss projection remain. It is compatible with correctly proved free fermion reflection positivity at a fixed untwisted link field. No score or conclusion about actual normalized interacting positivity is inferred.


## Extension to every admitted even spatial period, including all B08 cutoffs

The nearest singularity mechanism is not peculiar to the two-site spatial fixture. For general lattice spatial momenta put \(t_i=1-\cos p_i\in[0,2]\), \(W=\sum_it_i\), and \(\lambda^2=1+\sum_i\sin^2p_i\). The genuine determinant formula above persists, with \(E^2=\lambda^2+W^2-2Wu\); the spin determinant of the Clifford vector already includes the spatial \(\sin p_i\). For \(W>0\) the closest outer time-root modulus exponent satisfies
\[
 \cosh\omega_{\mathrm{branch}}
 =1+\frac{1+2\sum_{i<j}t_it_j}{2W}\ge\frac54 .
\]
If \(W\le2\) this is immediate, with equality exactly when \(W=2\) and all but one \(t_i\) vanish. If \(W>2\), \(\sum t_i t_j\) at fixed \(W\) is minimized by concentrating the \(t_i\) at their endpoints until at most one is interior (maximize \(\sum t_i^2\), a convex function). For \(2<W\le4\) this minimum is \(2(W-2)\); for \(4<W\le6\) it is \(4+4(W-4)\). Both give a strict bound. Therefore on any all-even spatial periods the nearest outside holonomy singularity is again \(-2^T\), supplied by exactly three momenta with one component equal to \(\pi\) and the others zero.

No other momentum can cancel the pole by a determinant zero there. A spin determinant zero requires \((E+B)(E-B)=\lambda^2-u^2=0\), hence \(u=\pm\lambda\). At \(w=-2^T\) each time root is \(2\) times a \(T\)-th root of unity; \(u\) is real only for roots \(2,-2\), giving \(u=\pm5/4\). It would follow that \(\sum_i\sin^2 p_i=9/16\), impossible for periodic lattice momenta: \(4\sum_i\sin^2p_i=\sum_i(2-e^{2ip_i}-e^{-2ip_i})\) is an algebraic integer, while \(9/4\) is rational and not an integer. An algebraic integer lying in \(\mathbb Q\) belongs to \(\mathbb Z\) by the rational-root theorem for monic integer polynomials. The \(W=0\) factor is already explicitly nonzero there. Thus the Laurent-asymptotic alternation argument holds for the actual all-even spatial/thermal periods, in particular every \(6\mid N\) on the massless trajectory, without approximation to the donor or AP seam. It does not amplify those tiny Fourier coefficients into a nonvanishing physical reflected defect; the scale depends strongly on \(T\).

High-precision diagnostics at spatial period 2 and \(T=2,4,6\) reproduce the alternating signs at \(k=7,8,19,20,39,40\). Those Fourier samples are corroboration only; strict negativity along a subsequence is from the complex singularity analysis.


The central \(SU(2)\) character coefficients themselves have the same alternating obstruction, not merely the U(1) test. For integer spin \(j\) the class angle in the above normalization is \(\theta/2\), and normalized Weyl Haar integration and the sine character formula give
\[
 \int_{SU(2)} f_T(U)\chi_j(U)\,dU
 =\widehat f_T(j)-\widehat f_T(j+1).
\]
Both Fourier coefficients are real by evenness. Their alternating leading terms imply this difference has the leading sign of \(\widehat f_T(j)\), strictly negative for one parity of all sufficiently large integer spins. A scalar holonomy convolution representation failed for that actual finite external family even after requiring centrality. This remains a statement about the external, unprojected representation weights, not a physical reflection word with a verified nonvanishing norm after the full gauge integral.


A genuinely physical follow-up test should use a reflected Gram matrix \(\langle\Theta O_i\,O_j\rangle\) for half-supported gauge-invariant words \(O_i\), not a winding-holonomy harmonic. A possible discriminating setup is a spatially averaged local plaquette/clover-square, its time translates, and a constant, on an even AP temporal torus with small fixed spatial period. At fixed central flat reference the leading free Gaussian part has a finite set of discrete transfer exponents (finite spatial momenta and a fixed observable degree), so a time-shift polynomial can remove that leading contribution. To use this for a negative Gram test one would additionally need control of the original toron logarithmic remainder, which can precede the fermion perturbative coefficient, and sign control of all remaining physical contact and normalization terms. No such reflected negative word was obtained in this packet.
