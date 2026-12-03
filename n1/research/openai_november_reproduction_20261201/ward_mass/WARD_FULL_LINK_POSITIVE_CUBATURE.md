# Positive full-link cubature from 5,292 native evaluations

The [complete one-link reduction](WARD_NATIVE_FULL_LINK_WEIGHTED_MOMENTS.md) allows arbitrary exterior quaternion geometry and a complete undivided source polynomial \(f(q)\) of degree at most \(d=26\). Rotate the staple direction to \(x=q_0\) (or choose any at zero staple) and write \(q=(x,\sqrt{1-x^2}\,n)\). It is not necessary to extract the monomial coefficients of \(f\).

Use 27 equally spaced azimuths for \(n\in S^2\) at each of 14 Gauss–Legendre nodes in \(z=n_3\), with Legendre weights for \(dz/2\). Averaging the azimuth exactly kills all nonzero modes with \(|k|\le26\). For every monomial in \(n\), the zero Fourier coefficient is zero if the total transverse degree is odd, or a polynomial in \(z\) of degree at most 26 otherwise. Thus the angular rule is exact with all positive weights. The resulting polynomial in \(x\) after angular integration has the same degree bound.

Use 14 Gaussian nodes in \(x\) for the positive measure
\[
 d\lambda_\rho(x)=\frac{2}{\pi}\sqrt{1-x^2}
  \sum_{h=0}^{511}\frac{[\rho(x+1)]^h}{h!}\,dx.
\]
At \(N=36\) dropping the constant \(e^{-\rho}\) in this comparison cannot change a conditional sign. Compute the monic degree-14 orthogonal polynomial from the linear moment system through order 27. The Hankel matrix is positive definite because the measure is positive in the interval. The polynomial has exactly 14 simple interior roots: otherwise multiplying it by the product of its sign-changing factors in the interval gives a nonzero constant-sign integrand against a polynomial of degree below 14. Interpolate weights at its roots. They are positive, by exactness on the square of each Lagrange basis polynomial, and division by the orthogonal polynomial proves exactness through degree 27. The moments of the polynomial tilt are explicit from the even semicircle moments. The construction permits rigorous root and weight enclosures on algebraic exterior input; a floating eigenvalue without error bounds is not a certificate.

Consequently \(14\cdot14\cdot27=5,292\) evaluations of the original \(f(q)\) determine the polynomial-tilted full-link integral. The rule is shared across all same-degree marks. It can use the exact [bordered Pfaffian](WARD_ONE_LINK_RANK_REDUCED_PFAFFIAN.md) with one base factorization at that link rather than one per node. To bound a true-Wilson signed error, use the relative remainder from the preceding note and either the actual squared mark or its polynomial-weight enclosure. A degree-52 squared mark can be integrated by the same construction with 27 polar and radial nodes and 53 azimuths. Angular exactness and the radial degree bound, not cancellation among values, are what justify the positive readout.

The positive cubature removes explicit coefficient storage for a complete link but does not make a many-link contraction cheap. A successful signed comparison still needs a full integrated margin or a separate justified multiscale argument. No \(N=36\) production solve was performed.

Independent floating-point sanity replay of all 3,654 angular monomials through total degree 26 agreed with their closed moments to \(2.3\times10^{-16}\) absolute error. The exactness guarantee is the analytic quadrature argument above, not this floating-point check.
