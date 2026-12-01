# Independent AI scope review: explicit period-42 Ward root

Date: 26 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, agent `/root/repo_audit`.
Author reviewed: distinct agent `/root/ward_audit`.
This is an independently executed AI review, not external human refereeing or
formal proof verification.

## Reviewed result and provenance

**Accepted at the stated bounded scope.** The new computation certifies a
strictly positive derivative of the original full-probe leading Ward mass
throughout the original interval `|m| <= 1/2592`, at the explicit period
`N = 42` and original separation `t = 14`. Together with Guo's original two
endpoint signs, this gives a unique simple leading root. The positive-bare-
coupling conclusion uses the independently inspected analytic premise from
[PR81, section 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md).
That premise explicitly states uniform convergence with any fixed number
of mass derivatives on the compact real mass cap. It is an imported
compact-integral theorem, not a conclusion of this finite program.

The vendor source has Git blob
`9c7962c316e36d885f130d6bd80a36193ad1cb82`, size 6763 bytes, and SHA-256
`2db5d2914dcf66a6be847b347bba0c76a53e8574011753a272a500797817095a`.
The independent replay verified both hashes before computing.

## Independent calculation review

I read the original value evaluator and the complete derivative evaluator,
checked each added mass derivative against the inherited pole formula,
and executed:

```sh
python -I -B verify_n42_uniqueness.py
```

Environment: Python 3.12.14, mpmath 1.3.0, SymPy 1.14.0. The complete
replay exited successfully, reproducing the recorded value and derivative
intervals and both original endpoint signs. It retained all signed spatial
permutation multiplicities, whose sum is `42^3`, both temporal pole images,
the separately evaluated spatial-zero harmonic contribution, and the
separate centered-time values at 13 and 15.

The mass derivatives of the pole parameter, square root, decaying root,
image powers, scalar-spin coefficient, temporal-spin coefficient, spatial-
spin coefficients, and zero-spatial powers have the displayed product and
quotient factors. There is no finite difference or differentiated numerical
inequality. The interval arithmetic evaluates the derivative expressions
themselves. The complete full-probe contraction retains the original
six clover planes and both scalar traces.

The following strict integer bounds were independently reproduced on the
single full closed mass box:

| Quantity | Bound |
|---|---:|
| `D*` | `7737 < D* < 8615` |
| `H*` | `abs(H*) < 1592` |
| `partial_m D*` | `abs(partial_m D*) < 47809` |
| `partial_m H*` | `245908 < partial_m H* < 449166` |
| Each scaled channel | absolute value below `203` |
| Each first mass derivative | absolute value below `2098` |

The endpoint evaluator gives `H*(-1/2592) < -41` and `H*(0) > 91`.
The normalizations imply the original Ward quotient is `H*/(42 D*)`,
so its derivative bound is exactly

```text
(245908*7737 - 1592*47809)/(42*8615^2)
= 913239134/1558582725
> 1/2.
```

The proof uses the lower denominator bound in the positive numerator term
and the upper denominator bound only in the final denominator; those
inequality directions are correct. The stronger first-derivative bound
also proves uniqueness throughout the full mass cap, not only inside the
negative endpoint bracket.

## Transfer and quantitative budget

At this fixed period, the imported uniform first-derivative convergence,
the positive determinant floor, and the two strict endpoint signs permit
one common sufficiently small positive coupling interval. On that
interval the exact original Ward quotient derivative exceeds `1/4`.
Existence, uniqueness and simplicity follow on the unchanged mass cap.
Finite compact integrals are real analytic near any positive coupling;
the implicit function theorem and uniqueness therefore join the local
root branches on an interval `0 < g < g_42`. This does not require, and
does not assert, analyticity at `g = 0`.

I separately checked the conditional finite-coupling error arithmetic.
Per-channel value and mass-derivative errors `1/20` and `1` give determinant
value error `8121/200` and determinant derivative error `6159/5`.
The remaining denominator, two endpoint signs and numerator slope are
respectively bounded by `1539279/200`, `-79/200`, `10079/200`, and
`1223381/5` with the appropriate strict directions. This is a valid
supplier condition for the original signed normalized channels. It is
not an evaluated physical finite-coupling remainder.

## Scope decision

The advance makes the earlier unspecified sufficiently-large-period
unique-root argument concrete at `N = 42`. It preserves the original
probe and mass cap. It supplies no numerical positive lower bound for
`g_42`, no bound uniform as the period grows, no specified renormalized
output coupling, and no repeated-renormalization mass trajectory.
It therefore neither completes B08 nor changes the canonical score.

The original compact-measure analytic theorem remains an explicit
dependency. This review verifies its quoted scope and the present
finite-period deduction; it does not independently re-prove every
compact-cover and flat-orbit estimate underlying that older theorem.
