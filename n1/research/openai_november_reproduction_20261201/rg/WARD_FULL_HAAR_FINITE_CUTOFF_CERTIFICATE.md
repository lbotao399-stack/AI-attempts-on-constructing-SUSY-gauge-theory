# End-to-end finite-cutoff Haar certificate for the original Ward signs

Let \(W=\prod_p e^{-2\beta}\exp[\beta(1+\tfrac12\operatorname{Re}\operatorname{tr}U_p)]\); the constant is immaterial. Replace each exponential by its Taylor polynomial \(T_M\) at zero, with the same positive prefactor, to obtain \(W_M\). Each argument is in \([0,2\beta]\); the exact relative error is a Poisson upper tail. Hence
\[
 (1-\delta_M)W\le W_M\le W,\qquad
 \delta_M=\min(1,\#p\,\Pr[\mathrm{Pois}(2\beta)>M]).
\]
For two complete original histories use the product weights and the relative error \(\delta'=1-(1-\delta_M)^2\). If \(F\) is the complete *undivided* two-history polynomial for \(P\), its determinant counterpart or a stated linear combination, write \({\cal I}_M\) for the corresponding truncated product integral. For \(\delta'<1\),
\[
 |{\cal I}(F)-{\cal I}_M(F)|\le
 \frac{\delta'}{1-\delta'}\sqrt{{\cal I}_M(1){\cal I}_M(|F|^2)} .
\]
This follows pointwise from the relative weight bound and then Cauchy–Schwarz under the positive gauge weight; there is no positivity hypothesis on the polynomial. Keep the cancellations inside the symmetrized \(F\). A finite separable expansion of \(F\) reduces evaluation of its square to pairwise one-history polynomial products, without replacing either history by a conditional average. In particular this step integrates the exterior as well as marked links. Terms with denominator factors must be converted to their actual original undivided polynomials before applying the formula; the sign of a separate physical normalization must be checked where needed.

Each term is a finite exact Haar polynomial integral. If the maximum degree of \(F\) in quaternion coordinates of a link in either history is \(D_F\), \(6M+2D_F\) suffices for all three integrals on a four-dimensional torus where each link belongs to six plaquettes. Either use the exact monomial moments of the unit \(S^3\), or use positive cubature: for \(U=(x,\sqrt{1-x^2}n)\) use exact sphere integration (equispaced azimuth and Gauss–Legendre in \(n_3\)), followed by Gauss–Jacobi in \(x\) with weight \(\sqrt{1-x^2}\). Sphere-odd homogeneous terms vanish; the rest have an integer power of \(1-x^2\), so the radial rule applies to a polynomial with the stated degree. Real interval arithmetic encloses the coefficients at \(\beta=4\log N\) and the tail; common exponential prefactors can be canceled. Since \(\delta_M\to0\) at fixed \(N\), a truly strict finite-cutoff sign is eventually certified. No polynomial complexity, computed \(N=36\) sign, or all-period convergence is implied. This replaces the sampling oracle in the finite-cutoff sign test without replacing the interacting signed observable.
