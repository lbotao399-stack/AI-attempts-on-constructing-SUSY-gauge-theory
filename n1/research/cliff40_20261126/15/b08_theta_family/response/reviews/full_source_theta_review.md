# Distinct analytic review of the complete theta-source domain

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root.
Author reviewed: /root/theta_response.

**Decision: accept the stated finite-regulator analytic theorem.**
This is a separate internal AI review, not external human refereeing
or formal verification. It awards no score and proves no critical-domain
inclusion.

Reviewed proof:
joint_theta_full_source_domain.md,
SHA2563180442c123e21692a05b78567192733463a63ffe5ec1ff830d3c1a08e7f07d3.
The input is PR166 at441e3e58991506885146b25f1708432528c0c093.
The source registry identifies three actual input blobs. I checked
their bytes and their paths against the independently retrieved complete
input Git tree. I read the original action, the complete canonical
density factorization and the previous coupling theorem.

I authored the earlier coupling theorem used as an input, and the
separate new Ward-interface note. During this turn I suggested checking
the factor i in the Majorana parity map. I did not author the new
Pfaffian coefficient proof, source-minor inequality or resulting
three-parameter bounds. This review is not described as blind review.

## 1. The new pointwise polynomial argument is valid

The original full Wilson matrix is accretive at bare mass zero,
including the temporal seam. Thus every eigenvalue has nonnegative
real part. Gamma-five Hermiticity makes its determinant polynomial
real. The normalized Pfaffian is monic and its square is that
determinant. Comparing successive coefficients proves the Pfaffian
polynomial real, without assuming a pointwise Pfaffian sign.

Its roots lie in the closed left half-plane. The complete real-linear
and conjugate-quadratic factorization therefore has nonnegative
coefficients. This proves the complex-mass majorant at |m|+|z|
for the original oriented Pfaffian. Physical zeros remain allowed.
The result is about the displayed bare-mass convention; it does not
extend positivity to an unproved negative critical mass.

## 2. The mass comparison uses the correct complete density

In the imported canonical factorization, the pairing factor E is
independent of mass and the middle factor is the complete complementary
exterior polynomial of B_m. For h nonnegative and m greater than minus
one, each complete factor is bounded by
(1+h/(1+m)) raised to the full spatial dimension6N^3.
The original congruence and the same real kinetic/gauge factors preserve
this order.

For the positive compact transfer, eigenvalue monotonicity bounds
the trace of its Nth power by the factor raised to N. This proves
the exponent6N^4 in equation(12). The proof does not claim that
taking an arbitrary positive integer power preserves operator order.
The scalar comparison can go slightly beyond the original small mass
cap because its actual hypothesis is m greater than minus one.
The center of the old complex disk still satisfies its original cap.

## 3. The joint partition margin is computed on the original law

Absolute integration at complex mass/coupling is bounded by the
original positive partition at |m|+|z| and beta-|w|. The previous
complex theorem gives the endpoint price287/225, and the real mass
comparison supplies exactly the ratio to power6N^4 in equation(14).

The Majorana parity substitution is i gamma0 on every spinor, with
unit determinant and preserved C pairing. It leaves the physical
temporal seam intact. Combined with the companion charge's oddness,
it replaces the phase by its cosine for the vacuum, also at complex
mass and coupling. No positivity of a nonzero-theta integral is used.

The full even power series gives cosh(x)-1 no greater than
x^2/(2-x^2). At the stated theta radius this is bounded by the
reciprocal mass ratio divided by seven. It cancels exactly the
absolute mass-comparison price, leaving287/1575. The final arithmetic is

\[
 \frac{62}{225}+\frac{287}{1575}=\frac{721}{1575},
 \qquad 1-\frac{721}{1575}=\frac{854}{1575}.
\]

The old two-parameter partition disk is imported evidence, not a
second credited result. The theta extension is new.

## 4. Every source degree is bounded without a physical inverse

For Hermitian part at least -u and the shift2u+r, direct multiplication
gives a positive Gram matrix at least D-dagger-D plus r squared.
The determinant of this matrix is the fourth power of the shifted
Pfaffian modulus. For every complementary Pfaffian, the exterior norm
bound uses the largest12N^4-2k singular values of the complete
original matrix. The other2k singular-value factors each contribute
at least r squared before taking the fourth root. The exact price
is therefore r to power minus k.

This works also for k=0 and k=6N^4, and for every intervening source
position. In particular a vanishing original vacuum Pfaffian does not
erase its saturated coefficient. No source sector or eigenvalue is
discarded, and no inverse is used.

The proof's shift increases the real comparison mass by exactly
131(1+m)/(768N^4) beyond |m|. Its transfer cost is below
4 times the stated mass ratio. The phase costs less than2.
Together with the endpoint and partition normalization prices,

\[
 2\cdot4\cdot\frac{287}{225}\cdot\frac{1575}{854}
       =\frac{8036}{427}<20.
\]

This verifies the bound for every normalized original unit-basis
coefficient. Bounded gauge spectators may depend on the whole
spacetime configuration: the minor estimate precedes the gauge
integral. General source rows retain their full exterior coefficient
weights. A derivative of an additional parameter-dependent source row
must likewise keep that row's dependence; it is not silently frozen
by the unit-basis bound.

## 5. The polynomial signed tube and derivative prices follow

On the negative part of
-1/(12N^4) no greater than m no greater than1/2592,
Bernoulli's inequality makes the charge-radius mass factor at least
one half and its square reciprocal at most four.
The same comparison gives Z_abs/Z at most four. Consequently
b/beta is less than two, so the sharper coupling radius is valid.
The three common radii are exactly

\[
 \frac1{769N^4},\qquad
 \frac1{32768N^4},\qquad
 \frac1{16N^4}.
\]

The strict partition margin and compact closed product of disks permit
Cauchy estimates at their actual radii. This accounts for all mass,
coupling and theta normalization derivatives. The inequality
15552/2591 less than7 verifies equation(32a). The logarithm series
has norm at most721/854, as stated.

All coefficients are retained simultaneously, but the bound is
coefficientwise with explicit source-degree growth. It is not a
uniform bound on the sum of all degrees in a renormalized source norm.
At a fixed negative mass in the larger original cap the angle radius
still has the explicitly displayed exponential factor. Neither
limitation is hidden.

## 6. Acceptance boundary

The theorem supplies a real bounded advance: the full source hierarchy
has a common three-parameter analytic domain and polynomial prices at
fixed degree/order on the stated signed tube. It does not prove that
the physical tuned mass stays in that tube, create an absolute Ward
determinant anchor, remove charge-interface terms, or establish the
interacting continuum equivalence of the chosen theta regulator.

The charge definition's boundedness, gauge covariance and parity are
companion inputs requiring their own distinct review. General-angle
reflection positivity, an anomaly matching theorem and critical
locality/source closure are not inferred. These boundaries agree
with the retained original B08 acceptance.

This review checked the analytic argument and the displayed exact
constant arithmetic. It does not report an unexecuted finite program
as passed; any later exact finite replay has a separate receipt.
