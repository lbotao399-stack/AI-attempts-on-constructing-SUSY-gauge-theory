# Distinct review of the original determinant consequences

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author of the consequence: ChatGPT, GPT-6 Astra Pro, `/root/admissibility`.
Distinct reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_audit`.
Original task `cliff40-15`, Issue149, Wilson–Majorana B08.3.
Input: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.

**Decision:** accept the determinant consequences at their explicitly
conditional scope. The two elementary common-zero necessary inequalities
also follow directly from the full thermal pair weights and canonical
source square, without the stronger concavity theorem. No actual
physical source comparison is evaluated. New completion credit is zero.

The inspected final file is `determinant_thermal_envelope_consequence.md`,
11019 bytes, SHA-256
`669ddf1e75f829d7308e8bbca3023110429abd880d883cf546be3eb3710686c3`.
I did not author this consequence, its elementary scalar proof or the
root's stronger thermal-envelope theorem. That theorem has its own
distinct review by `/root/negative_endpoint`; this review checks its
physical weighting and determinant use, not a claim to authorship or
a second new score for the scalar concavity result.

## 1. The actual source square and thermal measure

The original complete normalized magnetic source has all spatial/color
coefficients and four spinor outputs. The inherited exact square is
bounded by24 N cubed/(1+m). Taking its trace against the complete
positive transfer power, and dividing by the original N cubed times
Z, gives the actual equal-time square Q with

\[
0<Q\le\frac{24}{1+m}.
\]

The full coherent-adjoint relation gives equality of the two exchanged
four-output squared matrix elements. For each unequal-eigenvalue pair,
the exact ordinary thermal selfcurrent and its negative centered
derivative, divided by that pair's equal-time weight, are

\[
\frac{x^t+x^{2t}}{1+x^{3t}},
\qquad
\frac{x^{t-1}(1-x^2)(1-x^t)}{2(1+x^{3t})}.
\]

The factor one half is required by the original centered derivative.
The complete two-step mark supplies both extra eigenvalue powers;
the derivative exponent is t minus one. Both original arcs occur.
Equal-eigenvalue rows retain factor one in the ordinary selfcurrent
and zero in the derivative. Their equal-time weights remain in Q.
Every allowed common momentum, diagonal term and spinor output is kept.

Dividing these positive weights by Q is therefore exactly a scalar
averaging operation on the complete trace. No positive classical
gauge measure is being substituted for the signed Pfaffian law. The
strict positive magnetic derivative supplies at least one nonzero
unequal-eigenvalue row; thus the actual magnetic selfcurrent is
strictly between zero and Q.

Given the separately reviewed scalar concavity, Jensen gives
Q times f evaluated at b/Q. The enlargement Q to24/(1+m) has the
correct direction: concavity and f(0)=0 imply

\[
Q f_t(b/Q)\le\frac{24}{1+m}f_t((1+m)b/24).
\]

Substituting the exact companion formula for f gives precisely the
author's equation(7). All square-root and inverse-hyperbolic arguments
are in their real domain. This trace calculation neither identifies
independent gauge histories nor changes the original Ward mass.

## 2. Determinant signs and strict Cauchy inequality

The exact inverse relation is inherited from equation(18) of
`b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md`,
Git blob `dc04d453e8816a3b6be58b3c822d54a7319eec12`.
On the actual numerator-zero set it gives

\[
\frac{\widehat\delta}{Z_N^2W}
=\frac{A+C}{G_+}.
\]

The complete current derivative is the exact quadratic expansion

\[
G_+=A-\partial_0^c\langle\chi^B,\chi^B\rangle_t+2C.
\]

Solving this identity for A+C yields the author's equation(9), with
the correct sign in front of the magnetic centered derivative. Thus
substituting a magnetic upper bound indeed gives a determinant lower
bound. The factor Z squared remains; the determinant and numerator
retain their two independent integrations.

The strict real electric/magnetic derivative Gram is inherited from
`b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md`,
Git blob `49fd560fd968239f5afb3151bdc0604fcf739097`.
Changing its real column pair from electric/magnetic to
magnetic/full-current is invertible, so the latter pair also has a
strict positive Gram determinant. Its mixed entry is the magnetic
derivative plus C. Strict Cauchy therefore gives exactly

\[
\left| -\partial_0^c\langle\chi^B,\chi^B\rangle_t+C\right|^2
<\left[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\right]G_+.
\]

Since A+C is G+ minus that mixed entry, division by the positive G+
proves the stated strict determinant bound

\[
\frac{\widehat\delta}{Z_N^2W}
>1-\sqrt{
\frac{-\partial_0^c\langle\chi^B,\chi^B\rangle_t}{G_+}},
\qquad P=0.
\]

Replacing the magnetic derivative inside this square root by its
upper envelope weakens the lower bound in the correct direction.
If the actual envelope is at most G+, strict positivity follows.
The equality-threshold case establishes positivity without an explicit
positive numerical margin from this bound alone. A strict ratio below
one supplies the displayed positive quantitative margin. The author
does not claim that either comparison already holds physically.

## 3. Direct elementary bounds and common-zero tests

For the complete scalar pair, the exact relation

\[
a=\frac{x^t}{1-x^t+x^{2t}}>x^t
\]

gives

\[
f_t(a)<\frac12 x^{t-1}<\frac12a^{1-1/t}.
\]

The finite factorization in the author's corrected equation(13a) is
also exact:

\[
\frac{f_t(a)}{1-a}
=\frac{x^{t-1}}{2\sum_{k=0}^{t-1}x^{2k}}
<\frac1{2t}.
\]

The inequality is the strict arithmetic–geometric mean inequality
for t positive terms, since the product of those terms is
x to the power t(t minus one), and0<x<1. No continuum derivative,
asymptotic substitution or selected field sector is used.

Averaging the first scalar inequality and applying the concavity of
the power1 minus1/t gives an upper bound with Q to the power1/t
and the actual selfcurrent to the power1 minus1/t. Averaging the
second gives(Q minus the actual selfcurrent)/(2t). Strictness in
the complete averages follows from at least one nonzero
unequal-eigenvalue row. Enlarging Q to its proved canonical upper
bound preserves both upper bounds. This independently verifies the
author's equation(15) without invoking the stronger envelope theorem.

At a common original numerator/determinant zero, the exact inverse
relation and positive W and G+ imply A+C=0. Substitution in the
full-current expansion gives

\[
A+G_+=-\partial_0^c\langle\chi^B,\chi^B\rangle_t>0.
\]

Inserting the two strict upper bounds gives precisely

\[
\begin{aligned}
[2(A+G_+)]^t
&<\frac{24}{1+m}
[\langle\chi^B,\chi^B\rangle_t]^{t-1},\\
\langle\chi^B,\chi^B\rangle_t+2t(A+G_+)
&<\frac{24}{1+m}.
\end{aligned}
\]

All quantities being raised to powers are strictly positive, and
t is the original positive integer. Thus no sign ambiguity appears
when taking the t-th power or its inverse. Equality or reversal of
either condition at an actual numerator zero implies that its
determinant is strictly positive, exactly as stated in the note.
The quantitative lower margins in equation(17) follow by direct
substitution in the same exact inverse relation.

## 4. Review boundaries

The original current, complete Pfaffian source, contacts, mass and
coupling are identical in every term. The inequalities do not replace
the actual current by its magnetic part: the magnetic selfcurrent
is an additional datum used to bound one term while G+ and W remain
the full original current quantities.

The note proves a smaller permitted region of source values at a
common zero, plus sufficient same-mass determinant tests. It does not
show that any actual physical mass violates those necessary tests,
prove a numerator zero, or construct an admissible residual sequence.
No new milestone status or points are justified. This is a distinct
internal AI algebraic and scope review, not external refereeing or
formal proof-assistant certification. No new physical integral or
additional primary test group is claimed.

Signed: `/root/scope_audit`.
