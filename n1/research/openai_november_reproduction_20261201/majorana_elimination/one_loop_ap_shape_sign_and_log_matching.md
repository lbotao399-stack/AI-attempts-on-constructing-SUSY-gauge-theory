# The finite-AP transverse shape is strictly decreasing at the first probe

Use the [exact spatial sum for the AP shape](one_loop_majorana_gauge_first_ap_shape.md) with \(P=2\pi j\), \(T=T_{\rm adj}\), and denote the mass-dependent result by \(\mathcal T_j(z)\). For the first two fixed probes \(j=1,2\), it is an even function and **strictly decreases** with \(|z|\) for \(z\ne0\). This is an analytic sign check independent of floating partial sums. For every fixed \(j\) it matches the large-mass logarithm:
\[
 \mathcal T_j(z)=-\frac{T}{12\pi^2}\log|z|+C_j+O_j(|z|^{-1})
 \quad(|z|\longrightarrow\infty)
\]
for a finite shape-dependent constant \(C_j\). This relates the first-probe shape to the same perturbative large-scale stiffness, not a statement about the full signed gauge measure.

The spatial lattice is invariant under permutations. Since \(B_P\) is affine in \(w^2\) at fixed \(u\), replace \(w^2\) by \(|\mathbf v|^2/3\) in the sum. For a nonzero \(\mathbf v\) put \(x=u^2=|\mathbf v|^2+z^2,\ s=|\mathbf v|^2/3\le x/3\). The positive factor of the first negative term is proportional to
\[
 F(x)=\tanh(\sqrt x/2)\,\frac{x-s}{x^{3/2}(P^2+4x)} .
\]
Its logarithmic derivative is at most \(1/[2\sqrt{x}\sinh(\sqrt{x})]-4/(P^2+4x)\): the omitted pair \(1/(x-s)-3/(2x)\) is nonpositive. For \(j=1,2\), \(P^2\le4x\) at every nonzero mode, so this upper bound is strictly negative. The positive factor of the second negative term, \(s\,\mathrm{sech}^2(\sqrt x/2)/(4x)\), is also decreasing. The zero spatial mode has \(B_P=-P^2[\tanh(|z|/2)/(2|z|)]/(P^2+4z^2)\); both positive factors are decreasing strictly in \(|z|>0\). Each permutation-averaged \(B_P\) therefore increases, and the overall \(-2T/P^2\) reverses the sign.

For the large-\(|z|\) asymptotic, differentiate with respect to \(\log |z|\); the derivative of the absolutely summable mass difference can be taken termwise on compact \(z\)-intervals away from zero. Expand the first \(B_P\) at \(u\ge|z|\gg P\) and discard the exponentially small thermal images in this derivative. The leading contribution is
\[
 \frac{T}{4}\sum_{\mathbf n} z^2
  \left[-3(r^2+z^2)^{-5/2}
        +5w^2(r^2+z^2)^{-7/2}\right],\qquad r=|2\pi\mathbf n|.
\]
The derivative errors from the rational \(P^2/(4u^2)\) correction after summation are \(O_j(z^{-2})\); the thermal derivative error is exponentially small times a polynomial. The leading sum is the spatial integral in \(d^3 v/(2\pi)^3\) plus \(O(|z|^{-1})\), by scaling \(v=|z|y\) and the integrable gradient of the scaled profile. Angular symmetry gives \(w^2=r^2/3\), and
\(\int_0^\infty r^2(r^2+z^2)^{-5/2}dr=1/(3z^2)\),
\(\int_0^\infty r^4(r^2+z^2)^{-7/2}dr=1/(5z^2)\).
The logarithmic derivative tends to \(-T/(12\pi^2)\) with \(O_j(|z|^{-1})\) error. Integrate the error in log scale to obtain a finite \(C_j\) and the stated remainder.

As an independent numerical sanity replay, group the cubic \(\|\mathbf n\|_\infty\le50\) partial sum by integer squared radius, replacing \(w^2\) by \(r^2/3\) before evaluation. The result agrees with the direct three-index loop to about \(3\,10^{-15}\) for \(z=0.5,1,2,4\); at \(z=8,16\) it gives \(-0.035298100780\) and \(-0.046301364546\) on that cutoff. The exact monotonicity and logarithmic slope are proved above; these finite checks are not precision claims about the full sum beyond the analytic tail bound.
