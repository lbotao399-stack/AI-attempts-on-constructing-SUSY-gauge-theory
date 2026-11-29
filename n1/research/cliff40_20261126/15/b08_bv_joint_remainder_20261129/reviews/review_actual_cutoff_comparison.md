# Independent internal AI review of the actual-cutoff comparison

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
Authors under review: `/root` and `/root/staple_tensor_extension`.
Human operator: Li Botao. This is internal AI analytic and arithmetic
review, not external human refereeing or formal verification.

## Reviewed bytes

| Packet-relative file | SHA256 |
| --- | --- |
| `actual_cutoff_comparison.md` | `94cfe08bb8613341dc43ef886dda23cf1fbcebe7268dad6a2cde956134cea682` |
| `verify_actual_cutoff_comparison.py` | `ff31b6ea89e454df71d9db4a5dbced8157afc934410852cfc9bce141a6b69ce0` |
| `actual_cutoff_comparison_receipt.json` | `a14176e9e8124731b29cc1a74778c5a7caef450e7d77eb318bf653da5fd18417` |
| `staple/complete_joint_staple_tensor.json` | `eb56ff8efb4a0c577a08e4fd14dd7093bc655d0b4b0693b7f6ff647c6250b8b3` |

The input revision is PR #230,
`24f76c47a2763848e40f95aaaa58f7ffc485c0eb`. The actual period and
character cutoff remain `N=36`, `beta=4 log36`, and `J=228`.

## Analytic audit

**Positive omitted coefficient tail.** At cutoff 228 the first omitted
representation label is 229, hence its Bessel order and dimension are
both 230. The coefficient is exactly
`2*230^2*I_230(beta)/(36^4 beta)`. The derivative-free positive series
for `I_230(beta)/beta` has first power `beta^229`, as used in the
program. The stated consecutive coefficient ratio is
`beta*(n+2)/(2*(n+1)^2)`, not a ratio with a missing representation
dimension. It decreases in `n`. For `beta<15` and `n>=229` it is
strictly smaller than `1/30`, so the complete remaining positive
tail is at most `30/29` times its first coefficient. The strict
lower bound follows from that first coefficient alone.

The author's logarithm remainder has the correct denominator
`(2K+1)(1-z^2)`, and its 33-term Bessel sum includes indices 0--32.
The next term has denominator `4*33*263`; the following ratio has
denominator `4*34*264`. These indices and both directions of the
endpoint substitutions are correct. The method never subtracts
a retained coefficient sum from one.

**Original gauge-domain bound.** The minimum original single-plaquette
weight is `36^-8`. Combining it with `q<2^-831` and `36^8<2^42`
gives a relative single-plaquette error below `2^-789`. There are
exactly `6*36^4=10077696` factors. Their nonnegative binomial bound
therefore gives a one-history relative error below `2^-764`.
The two independent histories have twice as many factors and give
the stated `2^-763` bound. Squaring yields precisely the exponents
1528 and 1526.

Multiplication by the complete source square and integration preserve
these bounds. For the paired numerator/determinant matrix, applying
the same scalar bound to every real linear combination proves the
positive-semidefinite matrix inequality. It does not give separate
entrywise sign bounds or remove signed mixed entries. The exact
denominator remains `(Z_N c_2)^4` for the error outer matrix, and the
individual physical errors retain `(Z_N c_2)^2`. No history is
identified with another.

**Complete-source zero-staple consequence.** The compatible zero-staple
star has constant full weight `36^-24`. The tensor's zero radial slot
uses the corresponding normalized full squared weight exactly equal
to one. Its exact dyadic endpoints verify the strict ratio bounds
`2^-1597` and `2^-1596` in equation (8).

For the entire degree-thirteen SU(2) polynomial space, normalized
matrix-coefficient orthogonality and unitarity give point-evaluation
norm squared

\[
\sum_{n=0}^{13}(n+1)^2=1015.
\]

This includes every matrix coefficient of every label 0--13 and
both center parities. Thus the source supremum square is bounded by
1015 times its actual one-link Haar second moment. Multiplication
by the nonnegative star remainder square then gives the complete-source
comparison. Since `1015<2^10`, the upper scalar error exponent 1596
gives the stronger source exponent 1586. Its denominator is the
same complete source square with the constant full star weight.
The argument does not require, or claim, another matrix elimination
at this stronger exponent.

The note correctly limits this last bound to the specified compatible
zero-staple boundary. Its entire-gauge-domain result is the distinct
fixed-period estimate (6). Neither estimate controls the remaining
gauge-weighted source moment relative to the integrated physical
current. Higher-degree force or cubic source families are not
silently assigned the degree-thirteen constant.

## Independently executed arithmetic

The author's read-only verifier passed its one exact arithmetic group.
I also wrote and executed `review_actual_cutoff_comparison.py`, using
48 logarithm terms and 24 direct-factorial Bessel terms, instead of
the author's 64 logarithm terms and 33 recursively generated Bessel
terms. I directly summed six positive omitted representation
coefficients, at Bessel orders 230--235, and bounded the positive
remainder from order 236 by its decreasing ratio. The independent
result is

\[
\frac{1118227782015340727}{10^{18}}
<2^{832}q_{36,228}
<\frac{1118227782996576237}{10^{18}}.
\]

It also independently verifies the author's stated first-term lower
constant `1083269/10^6`, whole-tail upper constant `1120624/10^6`,
the actual-volume relative error factors, the complete dimension
1015, and the cited zero-staple tensor inequalities. Every arithmetic
operation is rational or integer. The independent receipt binds
all four reviewed files above.

This second calculation and the repeated author replay are review
evidence; they do not add primary scientific groups.

## Decision

**Pass at the stated scope.** The fixed-cutoff positive-series bound
and both complete-source consequences are correct. They preserve
the original physical normalization, full source polynomial, mass
window, and independent histories. No original physical current,
numerator endpoint, or determinant margin is evaluated. No positive
actual-current comparison or admissible small-ratio sequence follows.
Keep the criterion, direct Ward line, and ledger unchanged. New
completion credit is zero; reviewed score remains `1011/25=40.44`.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
