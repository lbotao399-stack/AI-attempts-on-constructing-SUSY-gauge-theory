# Rational evaluation of the complete fixed-coupling variation bounds

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input: PR 209, `aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.
This calculation evaluates the upper bounds proved in
[raw_polynomial_mass_enclosures.md](raw_polynomial_mass_enclosures.md).
It supplies no signed value of an actual integrated current.

Keep its original real base mass `m`, fixed partition `Z_m`, coupling
`beta=4 log N`, and signed-mass comparison quantity `b`. Let `r>=0`
be a proposed mass-shift radius. Assume

\[
\frac{(12N^4-1)r}{2(1+m)}<1.
\tag{1}
\]

This is a domain for the rational upper bound below; the preceding exact
finite-binomial theorem itself has no such restriction.

## 1. Exact ratios of consecutive coefficients

For `r>0` and a nonzero binomial summand of order `k`, the ratio of the
next summand to it is exactly

\[
\frac{12N^4-k}{k+1}\frac{r}{1+m}.
\tag{2}
\]

For `r=0`, all variation bounds below hold directly with both sides zero.
For `r>0`, the ratio decreases with `k`. Starting at order one and bounding all remaining
ratios by their first value gives

\[
\left(1+\frac r{1+m}\right)^{12N^4}-1
\le
\frac{12N^4r/(1+m)}
 {1-(12N^4-1)r/[2(1+m)]}.
\tag{3}
\]

Starting at order two instead gives

\[
\left(1+\frac r{1+m}\right)^{12N^4}
-1-\frac{12N^4r}{1+m}
\le
\frac{12N^4(12N^4-1)r^2}
 {2(1+m)^2\{1-(12N^4-2)r/[3(1+m)]\}}.
\tag{4}
\]

These are bounds on the entire finite sums. No omitted physical mass
coefficient or source term is set to zero. Replacing the exponent by
`12N^4-1` in (3), then using the exact derivative prefactor, also gives
the slope-variation bound below.

## 2. Actual complete-polynomial enclosures

Multiplying (3)–(4) by the proved full two-history coefficient budget gives
for every complex `|z|<=r`

\[
\boxed{
\frac{|\widehat\delta(m+z)-\widehat\delta(m)|}{Z_m^2}
\le
\frac{12\cdot2^{45}N^{14}(b/\beta)^4 r}
 {(1+m)\{1-(12N^4-1)r/[2(1+m)]\}}.
}
\tag{5}
\]

The prime in the next equations differentiates the original raw numerator;
`Z_m` remains fixed at the base mass.

\[
\boxed{
\frac{|P'(m+z)-P'(m)|}{Z_m^2}
\le
\frac{12\cdot2^{45}N^{14}(12N^4-1)(b/\beta)^4 r}
 {(1+m)^2\{1-(12N^4-2)r/[2(1+m)]\}}.
}
\tag{6}
\]

\[
\boxed{
\frac{|P(m+z)-P(m)-zP'(m)|}{Z_m^2}
\le
\frac{12\cdot2^{44}N^{14}(12N^4-1)(b/\beta)^4 r^2}
 {(1+m)^2\{1-(12N^4-2)r/[3(1+m)]\}}.
}
\tag{7}
\]

All denominators are strictly positive under (1). These formulas can be
evaluated by rational arithmetic without constructing a polynomial with
`12N^4` coefficients or forming an integer power with that exponent.
The exact source, both histories and the original separated cut are those
of the preceding physical theorem.

## 3. A rational coupling bound without changing the coupling

The evaluator finds the largest positive integer for which its power of
three is no larger than `N`. The exact series

\[
\log3=2\sum_{j=0}^{\infty}\frac{(1/2)^{2j+1}}{2j+1}>1
\]

proves that integer is strictly below `log N`. Substituting it for
`log N` only in the denominators of the upper bound

\[
\frac b\beta\le
1+\frac{3}{2N(1+m)\log N}
 +\frac{3N^3\max(0,-m)}{(1+m)\log N}
\tag{8}
\]

therefore gives a rational upper bound. The physical evaluation parameter
remains exactly `beta_N=4 log N`. Actual candidate integrals, if supplied,
must be certified at that parameter, including any coupling-enclosure
error. This integer bound is only a convenient reproducible budget; the
more accurate inherited logarithm enclosures can be substituted.

At the actual allowed period `N=36` and base mass `m=0`, this gives

\[
\log36>3,\qquad \frac b\beta<\frac{73}{72},\qquad
6N^4=10077696,\qquad 12N^4=20155392.
\tag{9}
\]

The resulting exact coefficient budgets are

\[
2^{22}36^5(73/72)^2=2^{20}73^2 36^3,
\qquad
2^{45}36^{10}(73/72)^4=2^{41}73^4 36^6.
\tag{10}
\]

In particular,

\[
\frac{|P'(0,4\log36)|}{Z_0^2}
\le20155392\cdot2^{41}73^4 36^6.
\tag{11}
\]

This is an actual upper bound, not an evaluated derivative or a positive
lower bound. Neither an integrated numerator sign nor a regular residual
is inferred from it.

## 4. What the local arithmetic can certify from supplied anchors

The [separate scope review](../acceptance/local_certificate_scope_review.md)
proves the precise implications. At one actual candidate mass, independently
validated intervals for

\[
\frac{P(m)}{Z_m^2},\qquad
\frac{P'(m)}{Z_m^2},\qquad
\frac{\widehat\delta(m)}{Z_m^2}
\]

can be combined with (5) and (7). If the Taylor bound proves opposite
endpoint signs and (5) excludes a determinant zero throughout the bracket,
the bracket contains an original admissible exact zero. This conclusion
does not additionally require monotonicity or uniqueness.

Alternatively, at any admitted rational trial shift, the linear numerator
enclosure plus (7), divided by the determinant lower enclosure from (5),
gives a rigorous bound on the original residual. That can certify a regular
small residual without proving either endpoint sign. Formula (6) is
available when a sign-stable slope is useful; it is not made mandatory.

The accompanying verifier tests these arithmetic implications using
explicitly auxiliary scalar-polynomial data. It cannot authenticate physical
integrals from numerical intervals or a provenance label. Its output always
records `physical_candidate_verified=false`. No actual integrated candidate
anchors have been obtained in this packet, and the score remains 40.44.
