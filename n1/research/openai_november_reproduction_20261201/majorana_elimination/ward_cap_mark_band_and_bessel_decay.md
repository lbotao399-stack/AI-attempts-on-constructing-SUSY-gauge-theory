# Controlled spin tails with a finite-degree intervening marked factor

At the original temporal kinetic link let \(K_n=I_n(\beta)/I_1(\beta)\) and \(J_n=K_nR_n\), the uninserted and inserted multipliers in [the cap tail estimate](ward_cap_spin_order_and_tail.md). The pure Bessel factor has a convenient uniform large-range bound. Shift the entire \(2\pi\)-periodic contour for the \(n\)-th coefficient to imaginary height \(-s\), \(s\ge0\). The modulus is bounded by \(e^{-ns}I_0(\beta\cosh s)\), and \(I_0(\beta\cosh s)\le e^{\beta(\cosh s-1)}I_0(\beta)\) pointwise in the angle. With \(s=\operatorname{arsinh}(n/\beta)\) and \(\beta\ge1\),
\[
K_n\le C e^{-\beta\psi(n/\beta)},\quad
\psi(x)=x\operatorname{arsinh}x-\sqrt{1+x^2}+1
\ge \frac{x^2}{2\sqrt{1+x^2}}.
\]
The last inequality follows by integrating \(\psi''(x)=1/\sqrt{1+x^2}\). The constant comes from the lower bound for \(I_1\) in the reference and the Gaussian upper bound for \(I_0\). This covers \(n\asymp\sqrt\beta\) and the far tail in one bound.

An intervening complete source factor can be handled without commuting it through the spin projector **if it is actually a fixed-degree polynomial on that cut link**. Coordinate functions of the unit quaternion are linear combinations of fundamental (\(j=1/2\)) matrix coefficients. Thus multiplication \(S\) by a matrix polynomial of degree at most \(d\) couples dimensions \(n,n'\) only for \(|n-n'|\le d\): tensor at most \(d\) fundamental factors and apply the SU(2) addition rule before gauge projection. A gauge projection commuting with the link Casimirs preserves this statement. For \(P_{\ge L}\) on the cut link this gives the exact support identity \(P_{\ge L}S=P_{\ge L}S P_{\ge L-d}\) and
\[
\|P_{\ge L}J S K\|\le
\sup_{n\ge L}J_n\,\|S\|\,\sup_{n\ge L-d}K_n
\le\frac{C\beta^{3/2}\|S\|}{L}
 e^{-\beta\psi((L-d)/\beta)},\qquad L>d .
\]
This supplies a rapid tail for an inserted leg and one actual neighboring bare factor separated by a finite-degree mark. It does not assume the marked factor is diagonal. If the intervening object is an integrated source map, positive spatial Wilson density, or any non-band-limited factor, this proof does not apply without a quantitative estimate of its high-to-low spin transport. Even when it applies, the pre-kinetic source norms must be compared to the original normalized current; no integrated Ward covariance is asserted.

Left- or right-invariant electric derivatives on the cut link preserve the spin dimension, so a contact combining such a derivative with finite-degree multiplication has the bandwidth of its multiplication factors. Derivatives may be unbounded and need an appropriate weighted operator norm. For a vacuum Wilson–Majorana hopping term on one link, the adjoint endpoint block has spin rank \(2\), color dimension \(3\), hence rank at most 6. Its antisymmetric two-endpoint block has rank at most 12; the associated Grassmann exponential has at most six link factors, each adjoint matrix coefficient of quaternion degree two. This counts degree at most 12 for that vacuum link factor before adding the actual marked contacts. If a local spatial Wilson multiplier in the same collar is \(e^{v\cdot u}\) with \(|v|\le4\beta\), choose \(s=|v|\) and use \(e^{-s}\sum_{j=0}^K(v\cdot u+s)^j/j!\). This is a positive degree-\(K\) approximation; the relative error is the Poisson tail at parameter \(v\cdot u+s\in[0,2s]\), bounded by the tail at \(2s\). It does not replace the remaining interacting slabs or certify the full normalized margin.

For the four spatial staples at \(N=48,\ \beta=4\log48\), the largest shifted argument is at most \(8\beta=32\log48<123879/1000\). With degree \(K=240\) the endpoint Poisson tail is bounded by
\[
48^{-32}\frac{(123879/1000)^{241}}{241!\,[1-(123879/1000)/242]}<9\cdot10^{-21}.
\]
The last comparison and the upper bound on the logarithm can both be checked by rational arithmetic, using the atanh series at \(1/3,1/2\) for \(\log2,\log3\). Relative gauge-weight error for nonoverlapping collars is at most the sum of the local errors. It remains to specify a native collar arrangement and prove that the marked absolute errors are small relative to the original propagated current.
