# Independent review of the weighted complete-polynomial estimate

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance`.
Original input: `2168fa69d7deaceaffd9c669cf2d49ea534cd650`.
Issue 149, original Wilson–Majorana B08.3.

This is an internal AI mathematical review. The reviewer did not
author the proposed weighted-polynomial theorem. The calculation
below independently checks its radial identity, finite polynomial
quadratic form, constants and scope. It is not an external human
review or a formal proof-assistant certificate.

## Analytic check

Use the manuscript's complete vector polynomial of total quaternion
degree at most the declared degree, on the unit three-sphere, with
weight given by the exponential of the nonnegative tilt times its
first coordinate; its magnitude is \(r\) in the manuscript. Decomposing its full spatial angular dependence
keeps every angular mode and every vector output. A mode of angular
degree \(l\) has radial factor \((1-x^2)^{l/2}q(x)\), with the
radial polynomial degree at most \(d-l\). The radial Haar measure
is \((1-x^2)^{1/2}dx\); the weight for this radial polynomial is
therefore \(e^{rx}(1-x^2)^{l+1/2}\).

I checked the integration by parts directly. The difference between
the original radial/angular Dirichlet integrand and

\[
e^{rx}(1-x^2)^{l+1/2}
\left[(1-x^2)|q'|^2+l(l+2+rx)|q|^2\right]
\]

is exactly

\[
-l\frac{d}{dx}
\left[e^{rx}(1-x^2)^{l+1/2}x|q|^2\right].
\]

Its boundary contribution vanishes at both endpoints, including
\(l=0\). Thus the tilt term has the asserted positive sign.

The scalar radial differential operator is symmetric in this
weighted inner product and maps a polynomial of degree \(k\) to
degree at most \(k+1\). Symmetry then makes its matrix in the full
orthonormal polynomial basis tridiagonal: testing against degree at
most \(k-2\) gives zero after moving the operator to that factor.

With the manuscript's orthonormal recurrence, multiplication by
\(x\) has norm at most one. Consequently the absolute values of
both its diagonal recurrence coefficients and its off-diagonal
recurrence coefficients are at most one. Comparing the leading and
next coefficients gives the radial diagonal entry

\[
k(k+2l+2)+r\left(\sum_{j<k}b_j+k b_k\right)
\le k(k+2l+2)+2kr,
\]

and the adjacent entry \(r k a_{k+1}\). The next coefficient in
the monic polynomial is minus \(\sum_{j<k}b_j\), which verifies
the summation index and both signs in this formula.

For a radial polynomial of degree at most \(n\), bounding every
retained adjacent product by the sum of its two squared coefficient
magnitudes gives an upper bound \(2nr\) for the off-diagonal
quadratic form. The entire radial form is therefore bounded by

\[
n(n+2l+2)+4nr.
\]

Adding the angular contribution and using \(n+l\le d\) yields

\[
n(n+2l+2)+l(l+2)+(4n+l)r
\le d(d+2)+4dr.
\]

All angular modes were retained before this bound. The calculation
also applies to complex polynomials and complete vector outputs by
sesquilinearity; no reality condition on the source coefficients is
needed.

The convention \(\exp(-i\epsilon\sigma_j/2)\) gives three
left-invariant tangent vectors of length one half. Their squared
derivative sum is exactly one quarter of the sphere gradient norm.
For degree thirteen and six unit fundamental staples, the tilt is
at most \(6\beta\), so the stated constants are

\[
\frac{13(13+2)}4+13(6\beta)
=\frac{195}{4}+78\beta,
\]

and after dividing each derivative by \(\beta\),

\[
\frac{195}{4\beta^2}+\frac{78}{\beta}.
\]

## Sharpness and physical scope

At zero tilt the degree term \(d(d+2)\) is attained by a
degree-\(d\) spherical harmonic. The proof does not show that the
coefficient four of the linear tilt term is optimal. No such
optimality is needed for the stated uniform estimate.

An exterior-dependent positive semidefinite coefficient Gram is
allowed provided that it is independent of the singled-out link:
factor it and apply the vector-polynomial estimate. Singular positive
Grams are also allowed. The numerator and denominator must be the
same polynomial contraction in the same tilted positive law.

The estimate does not by itself compare a signed Pfaffian contraction
with a physical positive current, turn a rational inserted propagator
into a polynomial, remove remaining link dependence from an exterior
coefficient, or control a summed number of differentiated links
without the actual support/counting argument. Replacing a signed
coefficient Gram by its absolute value would change the normalization
and is not part of the accepted statement.

The analytic estimate is accepted at this scope. No physical numerator
sign, determinant margin, or mass sequence follows from this
mathematical estimate alone.

## Exact checker and source review

I independently read the complete manuscript and the entire checker.
I checked the initial two radial-moment series against the normalized
zero-tilt weight, the first omitted positive term, its decreasing
ratio, and the geometric tail enclosure. The recurrence used for all
higher moments follows by integrating the derivative of the full
weighted polynomial, so its subtraction preserves interval bounds.
Both lower and upper fixed-point roundings are directed outward.

For every radial block, the certified matrix is the claimed constant
times the full monomial norm Gram minus the full derivative Gram.
Every derivative and angular term has the correct sign. Subtracting
the radial dimension times the maximal entrywise interval error from
the midpoint matrix gives a valid lower matrix in quadratic-form
order. The integer Bareiss algorithm checks all leading principal
determinants are strictly positive, with every division exact.
The complete block and multiplicity counts give 1,015 polynomial
directions at degree thirteen and 1,785 at degree sixteen.

The generator calculation gives the exact tangent metric. The
zero-tilt Gegenbauer identities retain all degrees and angular
multiplicities. The negative control uses the complete scalar
polynomial \(q_1\): at tilt 87 its derivative energy exceeds the
zero-tilt degree-one bound. Its computed positive defect is twelve
times the actual difference of the two integrals, which correctly
tests the required strict sign.

I ran, read-only, from the repository snapshot:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_signed_overlap_20261201/haar/verify_weighted_derivative_bound.py
```

It exited zero and reported both declared exact groups passed, with
14 and 17 full radial blocks respectively at each tilt 1 and 87,
768-bit directed intervals, and 257 retained positive-series terms
plus the rigorous tail. This replay contributes no additional group.
The all-degree, all-tilt theorem follows from the analytic argument;
the finite weighted matrices are independent exact checks of its
declared instances.

I also read the complete pinned staple theorem. Its local bytes
match the input Git tree: 12,833 bytes and blob
`14c58b9a8c7c76cd9b2d757a53e9be898a26e34f`. It supplies the original
six-staple bound and complete degree limits thirteen and sixteen.
The derivative theorem does not re-prove or expand those degree
claims. The degree twenty-six and thirty-two table entries correctly
treat the complete bilinear itself as a new amplitude; they are not
the unsquared source degrees.

## Accepted bytes

Paths are relative to this packet. I independently computed the final
byte counts and SHA256 hashes after reading and replaying the files.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `haar/complete_weighted_derivative_bound.md` | 7850 | `13e2ee6dae4eb3ef9a177bd4c33d59856bb47cff2271690e649639db7dd46ada` |
| `haar/verify_weighted_derivative_bound.py` | 7160 | `9ef70d1f8a58eff3d73adbf9803ae30f2c1da9d4b7b8058833d858d3b7694b22` |
| `haar/weighted_derivative_bound_receipt.json` | 1218 | `6e4828a6c43687d2500408642e6aa52a916890fdf250a3d7b3e711d425e309b8` |

These exact files are accepted at their stated mathematical scope.
Their physical-current comparison and endpoint flags correctly remain
false. The unchanged tuning acceptance receives zero new credit.
