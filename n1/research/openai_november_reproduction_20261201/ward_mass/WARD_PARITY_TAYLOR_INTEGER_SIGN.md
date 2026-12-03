# A stiffness-uniform sign test for a single radial Ward coefficient

For a separated fixed-parity summand from the [degree-five link cubature](../majorana_elimination/finite_wilson_link_cubature.md), write the angular average as \(x^\ell(a+b x^2+c x^4)\), \(\ell=0\) or \(1\). Odd angular monomials vanish, and three-axis moments of even degrees \(2r_i\) are \(\prod_i(2r_i-1)!!/(2\sum_i r_i+1)!!\); the actual quaternion transverse radius contributes \((1-x^2)^{\sum_i r_i}\). With radial Haar \(\mu_j=\mathbb E x^{2j}=\mathrm{Cat}_j/4^j\). Hence the coefficient of \(s^{2j+\ell}\) in the unnormalized tilted integral has the sign of
\[
 a(2u+4)(2u+6)+b(2u+1)(2u+6)+c(2u+1)(2u+3),\quad u=j+\ell.
\]
This follows by extracting \(\mu_u/(2j+\ell)!\) and inserting the two consecutive Catalan ratios. If the quadratic is nonnegative on all integers \(u\ge\ell\), the corresponding integral is nonnegative for all \(s\ge0\); at \(s>0\) any strictly positive coefficient suffices for strictness. At \(s=0\) only the even constant coefficient can contribute. Test the integer half-line by the leading and linear signs, boundary and the closest admissible integers to the vertex in the convex case. For a product of pivots the Taylor coefficient is the corresponding multivariate polynomial, of degree at most two in each index for fixed parity; separate signs of unintegrated tensor components are not inferred. Reversing signs gives an upper test. This is sufficient, not necessary, and allows cancellation between radial monomials.

Checked exact Catalan ratio branches across hundreds of indices. The relevant exterior polynomial coefficients of the full signed Ward row have not been contracted.
