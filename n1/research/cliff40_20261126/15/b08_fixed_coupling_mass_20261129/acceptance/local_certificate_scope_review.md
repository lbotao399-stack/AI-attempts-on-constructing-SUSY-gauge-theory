# Review of the complete fixed-coupling enclosures and local use

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/fixed_acceptance_31`.
Input: PR 209, `aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.

This is a separate internal AI analytic and scope review. It is not
external human refereeing or formal verification. The upper-enclosure
theorem is assessed separately from existence of an actual candidate.

Reviewed upper-enclosure proof: `../response/raw_polynomial_mass_enclosures.md`,
10,109 bytes, SHA256
`82dbbf12f9a29e5de16bdd50ef3bc88ca70ebeb0714365786109274e4988d1ea`.

## 1. Reviewed source and calculation

I independently retrieved the complete source
`b08_critical_control/response/all_order_full_current_mass_jets.md`
at the exact input. Its Git blob is
`6e86f5e8e26474f11afa0abf7e01cda51a86f7ff`.
I inspected equations (6)–(21), including the fixed real canonical
balance, all exterior degrees, both differentiated pairing endpoints,
the complete coherent source, the two current half-steps and every
original density position.

The proposed `../response/raw_polynomial_mass_enclosures.md` establishes
coefficients directly in those factors. This distinction matters:
coefficientwise binomial bounds are not inferred by differentiating a
radial operator-norm inequality. On each complementary exterior degree,
the coefficient is an elementary symmetric sum of reciprocal eigenvalues
bounded by `(1+m)^(-1)`. For the gauge derivative, the rank-one identity
leaves one fewer exterior degree; summing the complete singular-value
decomposition yields the middle bound with `binom(6N^3-1,k)`. The two
pairing derivatives retain the full `binom(6N^3,k)` bound. Both remain
balanced at the original real mass.

The complete trace estimate keeps exactly `N` density positions, not
`N+2`, because the current replaces its original position. Summing all
ordered mass allocations gives `binom(6N^4,k)`. The two separate gauge
histories and both determinant terms give

\[
\frac{\max\{|[z^k]P(m+z)|,|[z^k]\widehat\delta(m+z)|\}}
{Z_m^2}
\le
2^{45}N^{10}\left(\frac b\beta\right)^4
\binom{12N^4}{k}(1+m)^{-k}.
\]

Here `z`, `k`, `b` and the fixed-base partition `Z_m` have exactly the
meanings in the reviewed proof. In particular `Z_m` is held fixed when
forming these coefficients. The full Pfaffian and complete physical
source insertions remain in `P` and `widehat delta`.

I checked the complete finite binomial sums giving determinant variation,
slope variation and the quadratic remainder. The constants are correct:
the product coefficient is `2*(2^22)^2=2^45`, and differentiating the
degree-`12N^4` binomial contributes `12N^4/(1+m)`.

At `beta_N=4 log N` the stated replacement of `b/beta` is exact:

\[
\frac b\beta\le
1+\frac{3}{2N(1+m)\log N}
 +\frac{3N^3\max(0,-m)}{(1+m)\log N}.
\]

This is an actual upper enclosure at the prescribed coupling. It does
not pick a generic constant or average coupling values.

## 2. Exact local root deduction

The radius `r>0` below is a proposed real mass radius, with both
`m-r` and `m+r` in the original cap. Suppose actual central values and
the complete enclosures verify the strict inequalities

\[
\begin{aligned}
\frac{|P(m)|}{Z_m^2}
&+2^{45}N^{10}\left(\frac b\beta\right)^4
\left[
\left(1+\frac r{1+m}\right)^{12N^4}
-1-\frac{12N^4r}{1+m}
\right]\\
&<r\frac{|P'(m)|}{Z_m^2},
\end{aligned}
\tag{1}
\]

\[
\frac{|\widehat\delta(m)|}{Z_m^2}
>
2^{45}N^{10}\left(\frac b\beta\right)^4
\left[
\left(1+\frac r{1+m}\right)^{12N^4}-1
\right].
\tag{2}
\]

The prime is the derivative of the original raw polynomial. These
conditions concern actual integrated values; none is supplied merely
by the upper-enclosure theorem.

Equation (1) implies `P'(m)!=0`. The exact Taylor enclosure at the
two real endpoints gives

\[
P(m-r)<0<P(m+r)\quad\text{if }P'(m)>0,
\]

\[
P(m+r)<0<P(m-r)\quad\text{if }P'(m)<0.
\]

For both endpoints the positive difference between the right and left
sides of (1) is an explicit lower bound for the absolute endpoint
numerator divided by `Z_m^2`. Equation (2) gives a strictly positive
lower bound for `|widehat delta|/Z_m^2` throughout the bracket.
Real continuity of the actual numerator therefore supplies an interior
mass with

\[
P(m_*)=0,\qquad \widehat\delta(m_*)\ne0,
\qquad \mathfrak m_N(m_*)=0.
\]

Thus sign stability of the slope throughout the bracket is not necessary
for this sufficient root deduction. If the separate slope-variation
bound is smaller than `|P'(m)|/Z_m^2`, it additionally proves a constant
slope sign and uniqueness, but those conclusions are not added acceptance
requirements. A negative central slope reverses the endpoint orientation
without invalidating the complete admissible-root deduction.

## 3. Exact local residual deduction

For any proposed real `z` with `m+z` in the cap, suppose the denominator
on the following right side is strictly positive. The same complete
variation and Taylor estimates imply

\[
\begin{aligned}
N|\mathfrak m_N(m+z)|
\le N\frac{
\dfrac{|P(m)+zP'(m)|}{Z_m^2}
+2^{45}N^{10}\left(\dfrac b\beta\right)^4
\left[
\left(1+\dfrac{|z|}{1+m}\right)^{12N^4}
-1-\dfrac{12N^4|z|}{1+m}
\right]
}{
\dfrac{|\widehat\delta(m)|}{Z_m^2}
-2^{45}N^{10}\left(\dfrac b\beta\right)^4
\left[
\left(1+\dfrac{|z|}{1+m}\right)^{12N^4}-1
\right]
}.
\end{aligned}
\tag{3}
\]

The positive denominator also proves the original determinant is nonzero
at the trial mass. If `P'(m)!=0`, the exact trial shift
`z=-P(m)/P'(m)` cancels the displayed linear numerator. A certified
rational trial shift can instead be inserted directly into (3), with its
linear residual retained. Neither trial becomes admissible evidence
until its actual integrated central values and the positive denominator
have been certified.

Complete rational enclosures of the three central values can replace
their exact values by interval arithmetic in (1)–(3): an upper bound is
needed for the absolute numerator and Taylor error, a lower bound for
the determinant modulus, and a sign-separated slope interval if the root
criterion is used. Strictness is essential. Equality, an interval
containing zero in an indispensable denominator, or missing source terms
cannot be accepted.

## 4. Efficient rational upper bounds

The large finite binomial powers need not be expanded. For successive
positive terms their exact ratio is

\[
\frac{
\binom{12N^4}{k+1}(r/(1+m))^{k+1}
}{
\binom{12N^4}{k}(r/(1+m))^k
}
=\frac{12N^4-k}{k+1}\frac r{1+m}.
\]

After the first variation term this ratio is at most
`(12N^4-1)r/[2(1+m)]`; after the first quadratic term it is at most
`(12N^4-2)r/[3(1+m)]`. For slope variation, the degree is `12N^4-1`
after factoring `12N^4/(1+m)`, giving ratio bound
`(12N^4-2)r/[2(1+m)]`. Summing the corresponding geometric series yields
the coordinator's three rational bounds whenever their denominators
are strictly positive. They are upper bounds for complete finite sums,
not approximations to the physical functional. Using them in (1)–(3)
preserves soundness, while possibly weakening the certificate.

## 5. Connected normalization and acceptance boundary

The normalized numerator derivative is

\[
\partial_m(P/Z_m^2)
=P'/Z_m^2-2(P/Z_m^2)\partial_m\log Z_m.
\]

It is not the raw slope in (1). The scalar subtraction cannot be deleted
on an uncertified bracket. The full mass insertion, Pfaffian score,
source terms and both independent histories must be included when
enclosing any central value or derivative.

The new upper bounds and the local deductions remain **zero-credit
suppliers until actual physical central data satisfy the displayed
inequalities** at the prescribed coupling, with the required cutoff
coverage. No actual such candidate has been supplied for this review.
A single successful cutoff would still not prove the original
all-cutoff endpoint leaf or asymptotic residual family. The existing
strict scalar certificate and the accepted finite-prefix alternative
retain the scopes recorded in `fixed_coupling_acceptance.md`.

**Analytic review decision:** the frozen upper-enclosure argument and
conditional local deductions above are valid at the stated scope.
The subsequent inspection and execution of the coordinator's verifier
are recorded separately in `verifier_acceptance_review.md`.
No physical sign or score increment is awarded.
