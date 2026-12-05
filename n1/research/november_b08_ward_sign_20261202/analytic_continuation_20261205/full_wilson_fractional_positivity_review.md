# Independent review of full fractional Wilson positivity and the magnetic CAR commutator

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/majorana`.
This is a distinct internal AI mathematical review, not external human
approval or a formal proof-assistant certificate.

**Decision: accept the stated full-operator identities and commutator
bound, with the stated two-arc and score boundary.**

Reviewed exact bytes:

- `full_wilson_fractional_positivity.md`, SHA-256
  `a416a4f50c3dde072c1c2ff939c654ad071b836e8a065123303b16997fceae91`.
- `check_full_wilson_fractional_positivity.py`, SHA-256
  `fa30b49579674cfa6af359c907622fa20bb2d0a4d66cd2c2cd5f233668787631`.

The reviewer independently executed the verifier: **79 exact assertions
passed**, including all 64 canonical Fock occupations and all four
magnetic output rows.

The reviewer authored related earlier one-link spectral and mass-frame
notes, which were themselves separately reviewed. The Hartman
infinite-divisibility application, complete-product positive-kernel
argument, and full spatial CAR estimate here were authored by
`/root/analytic_bridge` with the root's disclosed contribution.
The reviewer did not derive those new arguments before this review.

## Primary theorem and full spectrum

I independently retrieved Hartman's [1976 primary paper][hartman],
inspected its displayed Theorem 1.0(a) and equations on pages 267–268,
and read the [erratum][erratum], page 725. The probability law at the
infinite endpoint has Laplace transform `I_mu(beta)/I_0(beta)`
with exponent `r mu^2`, and is infinitely divisible. The
erratum changes the auxiliary definitions and a remark used in its
proof; it does not remove the quoted theorem.

Raising that Laplace transform to any nonnegative real power and
tilting its convolution law by `e^(-r)` gives total mass
`[I_1(beta)/I_0(beta)]^s`. The manuscript's prefactor is
therefore exactly its reciprocal. Under the original Haar-generator
normalization,

\[
1+4j(j+1)=(2j+1)^2.
\]

The heat clock is consequently `4r`, and the entire spin
eigenvalue is exactly
`[I_(2j+1)(beta)/I_1(beta)]^s`. The trivial representation
has eigenvalue one. Every other representation and its multiplicity
remain in the bounded spectral identity. Positivity, symmetry,
preservation of constants and preservation of Haar measure follow
from the positive probability mixture of the original heat kernels.
Independent copies give the complete spatial product because the
original link convolutions commute. This identifies the original
operator rather than defining a new gauge measure.

## Full spatial coefficient and source calculation

1. Fundamental and adjoint matrix entries are eigenfunctions with the
   displayed normalized Bessel eigenvalues. Conditional independence
   of distinct links gives the fourth power for an ordered plaquette,
   including inverse orientations. For two complete fundamental
   special-unitary matrices their chord square is scalar, so its
   operator norm square is exactly two minus the real relative trace.
   This verifies equations (6)–(7).

2. A clover leaf has coefficient `-1/2`, and its complete
   three-color difference square is at most one quarter of that
   fundamental chord square. Four-term Cauchy keeps all four leaves
   and their possible interference. Its expectation is therefore
   bounded by `8[1-(I_2/I_1)^(4s)]`. The complete curvature
   contribution after the inverse-square-root frame is
   `48N^3[1-(I_2/I_1)^(4s)]`, hence
   `384N^3s/beta`.

3. The full spatial matrix has diagonal `7/2` and six
   covariant hops with coefficient `-1/2`. Its full
   Neumann series in the site supremum norm has ratio bounded by
   `3/(7/2+u)<1`. Summing the entire series gives exactly
   `1/(1/2+u)`. This estimate is uniform in the original
   volume and does not assume small links.

4. In the mass-frame difference, the resolvent coefficient vector is
   fixed by the conditioning configuration. Its site supremum norm
   is at most `2/(1/2+u)` in each of the three full planes.
   Six-term Cauchy is legitimate even though the changes of different
   hops can be correlated. The resulting coefficient is

   \[
   6\cdot\frac14\cdot6\cdot2\cdot4\cdot3=216.
   \]

   The outer resolvent uses the full Hilbert-space spectral bound.
   The norm-convergent inverse-square-root integral contributes

   \[
   \frac1\pi\int_0^\infty
   \frac{u^{-1/2}}{(1/2+u)^2}\,du=\sqrt2.
   \]

   Minkowski in the full transition-probability and coefficient
   direct sum therefore gives `432N^3[1-(I_3/I_1)^s]`,
   and then `2160N^3s/beta`.

5. The adjoint link matrices and original clover coefficients are
   real. Their complete mass-frame coefficient difference is
   consequently a real spatial coefficient in the exact balanced
   canonical source. Both coherent orders give its full CAR square
   with coefficient two. All four output spinors are necessary:
   the verifier's negative control explicitly rejects retaining only
   the annihilator block. The original pairing remains in the full
   density and transfer and does not reappear spuriously in this
   balanced linear row.

6. For the operator commutator, Cauchy–Schwarz is applied against the
   complete positive transition probability. Its integral contains
   the full squared coefficient difference multiplying the norm of
   the original column at the second gauge argument. Symmetry of
   that probability interchanges the two gauge arguments; the
   uniform conditional increment bound then applies. The exact
   scalar CAR square makes this step valid for arbitrary Fock
   columns and Hilbert–Schmidt spectators. It introduces no state
   dimension or partition-function factor.

The final arithmetic is

\[
2(\sqrt{384}+\sqrt{2160})^2
=5088+1152\sqrt{10}
<5088+1152\frac{13}{4}
=8832<9216.
\]

The case `s=0` has zero commutator directly. Thus the
stated non-strict bound applies on the full declared domain.

## Accepted physical scope

The positivity theorem is for every fractional power of the entire
original gauge convolution. The commutator controls the actual
spatially contracted four-output balanced magnetic row, including
the complete nonpolynomial mass frame, against that full product.
It is stronger in source scope than an open coefficient-leg estimate.

The interacting transfer still contains the complete canonical and
spatial-density factors. The manuscript does not move those through
the convolution, identify a polar-transformed source with a scalar
multiplier, or divide the extensive moment of the full product out
of the original current weight. Both thermal arcs and the original
reader sign remain separate requirements. I accept the author's
statement that no B08.3.3 gate closure or score increase follows.

[hartman]: https://www.numdam.org/article/ASNSP_1976_4_3_2_267_0.pdf
[erratum]: https://www.numdam.org/item/ASNSP_1976_4_3_4_725_0.pdf
