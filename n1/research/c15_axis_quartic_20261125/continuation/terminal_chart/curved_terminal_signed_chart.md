# Curved terminal normalization at the original common kernel width

Human operator: Li Botao. AI author: ChatGPT, GPT-6 Astra Pro, coordinating
agent. Date: 2026-11-24 (America/Los_Angeles). Task: Issue 68; Wilson–Majorana
C14/C15 interface. Input: PR71 at
9936bbf2469acf8295cfacbb925a3bef6c35e0a1. This is a new bounded reference
theorem. A distinct AI mathematical review is required.

## 1. What is extended

Use the full original gauge histories, scalar reference, repeated-free
Majorana matrix, physical temporal sign and normalized 81-path kernels in
[signed_flat_terminal_history.md][flat]. Every initial and intermediate
compact field is integrated. Fix the same group length k, starting finite
torus, arbitrary starting free-family depth j, mass interval and coupling
conditions (11), (14) of that proof. In particular,

\[
 |m|\le (54N_0^2)^{-1},\qquad
 Z_{\rm ref}(U_k(0))\ge \frac{p_{\rm flat}}2Z_{\rm gauge}(U_k(0))>0,
 \qquad
 Z_{\rm abs,ref}(U_k(0))\le3Z_{\rm ref}(U_k(0)).
 \tag{1}
\]

Here U_k(0) is any of the permitted flat terminal fields: arbitrary
commuting spatial holonomies and temporal holonomy within quaternion
angle pi/4 of a center. All constants p_flat, M, n, c and C have exactly
the definitions in that source. The reference contains the complete
oriented Pfaffian; a zero of its integrand is never divided out.

The new conclusion is an explicit complex terminal chart, including
non-Abelian curved real terminal fields, on which this signed integral
is zero-free and every original source coefficient is analytic. The
last kernel has the **same width g** as all preceding kernels. No
condition comparing g with exp(-constant/g^2) is introduced.

This is the scalar gauge marginal after every Majorana variable has
been integrated. It is not the scalar coefficient at zero retained
Majorana field. The latter remains a separate next-input condition.

## 2. Exact terminal variation of the normalized kernel

Use the same Pauli coordinates as the nonlinear-reference packet:

\[
 U_{k,e}(z)=\exp\!\left(\frac{i}{2}\sum_{a=1}^3z_{e,a}\sigma_a\right)
              U_{k,e}(0).
 \tag{2}
\]

Only this chart parametrizes the terminal argument; it changes no
integrated variable. Give these existing coordinates nonnegative
absolute Taylor radii \(\rho_{e,a}\), and put
\(\rho_e=\sum_{a=1}^3\rho_{e,a}\). A zero radius means that particular
terminal argument is fixed, not that a physical coordinate was removed.
The coefficient norm of a power series is the sum of absolute matrix
coefficient norms times the corresponding products of these radii.

Let M_e(U_{k-1}) be the actual arithmetic average of all 81 ordered
transports in the last kernel. On its full compact integration domain
it obeys \(\|M_e\|\le1\). The exact denominator depends on U_{k-1} but
not on the outgoing argument. Consequently it cancels in the ratio:

\[
 \frac{K_g(U_k(z)\mid U_{k-1})}
      {K_g(U_k(0)\mid U_{k-1})}
 =
 \exp\!\left[
 \frac4{g^2}\sum_e
 \frac12\operatorname{Tr}
 \left\{[U_{k,e}(z)^{-1}-U_{k,e}(0)^{-1}]M_e(U_{k-1})\right\}
 \right].
 \tag{3}
\]

No denominator or path average is dropped from either original
integral. Equation (3) is their exact pointwise quotient.

Submultiplicativity of the matrix coefficient norm and
\(\|\sigma_a\|=1\) give

\[
 \left\|U_{k,e}(z)^{-1}-U_{k,e}(0)^{-1}\right\|_{\rho}
       \le e^{\rho_e/2}-1.
 \tag{4}
\]

The trace divided by two has absolute value at most the operator norm.
Thus the absolute Taylor norm of the exponent in (3) is at most

\[
                   \frac4{g^2}\sum_e(e^{\rho_e/2}-1).
 \tag{5}
\]

Assume the following explicit total terminal radius:

\[
             \boxed{\quad \sum_e\rho_e\le\frac{g^2}{32},
                         \qquad 0<g\le1.\quad}
 \tag{6}
\]

Since \(\rho_e/2\le1/64\), the exponential series gives
\(e^{\rho_e/2}\le(1-\rho_e/2)^{-1}\le64/63\). Integrating its
derivative, or comparing its series term by term, yields

\[
 \sum_e(e^{\rho_e/2}-1)
 \le\frac12e^{1/64}\sum_e\rho_e
 \le\frac{g^2}{63}.
 \tag{7}
\]

Therefore the full coefficient norm of the ratio in (3) is at most
\(e^{4/63}\le63/59\), and the coefficient norm after subtracting one
is at most \(e^{4/63}-1\le4/59\). These estimates include mixed
derivatives in different links and different noncommuting Pauli
directions; the exponential series is not replaced by a commuting
product.

## 3. Zero-free signed normalization and its complete Taylor series

Write \(Z_{\rm ref}(U_k(z))\) for the original full conditional
integral evaluated at (2). Compact domination justifies termwise
integration of its entire Taylor series. Apply the nonconstant bound
after (7) to the complete absolute Pfaffian integral in (1). This gives

\[
 \boxed{\quad
 \left\|
 \frac{Z_{\rm ref}(U_k(z))}{Z_{\rm ref}(U_k(0))}-1
 \right\|_{\rho}\le\frac{12}{59}.
 \quad}
 \tag{8}
\]

In particular, throughout the whole complex polydisc described by (6),

\[
 |Z_{\rm ref}(U_k(z))|
       \ge\frac{47}{59}Z_{\rm ref}(U_k(0))>0,
 \qquad
 \left\|
 \frac{Z_{\rm ref}(U_k(0))}{Z_{\rm ref}(U_k(z))}
 \right\|_{\rho}\le\frac{59}{47}.
 \tag{9}
\]

The geometric series proves the second bound in the coefficient norm,
not merely pointwise. The logarithm is the unique analytic branch
which is zero at z=0 after division by \(Z_{\rm ref}(U_k(0))\).
Its absolutely convergent series gives

\[
 \boxed{\quad
 \left\|
 \log\frac{Z_{\rm ref}(U_k(z))}{Z_{\rm ref}(U_k(0))}
 \right\|_{\rho}
 \le\sum_{r=1}^{\infty}\frac{(12/59)^r}{r}
 \le\frac{12}{47}.
 \quad}
 \tag{10}
\]

Thus every Taylor coefficient of the normalized partition and of its
logarithm is controlled, including every terminal contact derivative.
There is no inference from a quadratic Hessian to all higher orders.

For real terminal coordinates the same integrand has its original
real Pfaffian and a positive scalar kernel. Equations (1), (7)--(9)
then yield

\[
 \boxed{\quad
 Z_{\rm ref}(U_k(z))
       \ge\frac{47p_{\rm flat}}{118}Z_{\rm gauge}(U_k(0))>0,
 \qquad
 \frac{Z_{\rm abs,ref}(U_k(z))}
      {Z_{\rm ref}(U_k(z))}
       \le\frac{189}{47}.
 \quad}
 \tag{11}
\]

The positive scalar normalizer at the new real argument obeys
\(Z_{\rm gauge}(U_k(z))\le(63/59)Z_{\rm gauge}(U_k(0))\).
Consequently the same-field comparison is also explicit:

\[
 \boxed{\quad
 Z_{\rm ref}(U_k(z))
       \ge\frac{47p_{\rm flat}}{126}Z_{\rm gauge}(U_k(z)).
 \quad}
 \tag{12}
\]

These statements keep the signed physical denominator. They do not
replace it with its absolute value.

## 4. Every original source coefficient and every compact event

Take the complete original source polynomial P, its exterior radius
\(h=M^{-1/2}\), and its norm \(B_{\rm source}\), exactly as in
section 5 of [the flat theorem][flat]. All twelve Majorana coordinates
per initial site remain, as do the full complementary Pfaffians,
the original-source contact factor and complete saturation.
Allow P also to depend analytically on the terminal argument, provided
its full compact/exterior/Taylor norm at (6) is at most B_source.

Let the numerator in (16) of that source be integrated over any fixed
measurable event in the complete initial and intermediate gauge
history. Its indicator is independent of the terminal chart coordinate.
The complementary-Pfaffian estimate, (7) and (9), give

\[
 \boxed{
 \left\|
 \frac{\displaystyle\int_{\mathrm{event},\,U_k(z)}
 e^{-S_j^+/g^2}\prod_iK_g\,dU\,d_C\lambda\,
 e^{-\lambda^TC(D_j^{\rm cov}+m)\lambda/2}P}
 {Z_{\rm ref}(U_k(z))}
 \right\|_{\eta,\rho}
 \le
 \frac{126M^n}{47p_{\rm flat}}B_{\rm source}\,
       \mathbb P_g(\mathrm{event}\mid U_k(0)).
 }
 \tag{13}
\]

The factor is exactly
\((63/59)(59/47)(2M^n/p_{\rm flat})\).
The proof uses the full unnormalized polynomial at singular fibers,
and then divides by the integrated signed normalizer (9).
It does not divide a complementary minor by a vacuum Pfaffian.
With the full history as the event, (13) controls every degree.

A real moving bad-history event also has a direct estimate.
For real z satisfying (6), unitarity along the exponential path gives

\[
 \sup_e\|U_{k,e}(z)-U_{k,e}(0)\|
       \le\frac12\sup_e\sum_a|z_{e,a}|
       \le\frac{g^2}{64}.
 \tag{14}
\]

If \(g^2\le32\varepsilon\), a mismatch exceeding epsilon at the
curved terminal argument exceeds epsilon/2 at the flat argument.
The first-field curvature and all earlier intermediate mismatches
are unchanged. Hence the actual curved bad event is contained in the
flat bad event with threshold epsilon/2. Its indicator may depend on
the real z; the following is a real pointwise bound, not an analytic
claim about that indicator.

Apply the full normalized flat-history tail from
[grouped_history_complement.md][history], equation (21), with its
threshold set to epsilon/2. Under that source's explicit additional
coupling condition, (13)--(14) prove

\[
 \boxed{
 \left\|
 \frac{\displaystyle\int_{\mathrm{bad}(U_k(z)),\,U_k(z)}
 e^{-S_j^+/g^2}\prod_iK_g\,dU\,d_C\lambda\,
 e^{-\lambda^TC(D_j^{\rm cov}+m)\lambda/2}P}
 {Z_{\rm ref}(U_k(z))}
 \right\|_{\eta}
 \le
 \frac{126M^n}{47p_{\rm flat}}B_{\rm source}
 \exp\!\left[-\frac{c\varepsilon^2}
 {16\cdot5715127874082817\,g^2}\right].
 }
 \tag{15}
\]

This keeps every rough configuration in the complete integral and
estimates its entire source polynomial. It is a consequence of the
already proved global history bound; it does not replace the local
mixed-history work owned by Issue91.

## 5. Conditional stability under a complete interaction

Let the source-free complete interaction have compact, exterior and
terminal Taylor norm at most v. It includes every scalar compensator,
bilinear difference and higher Majorana degree in the actual density.
The exact Grassmann exponential has deviation norm at most \(e^v-1\).
Repeating (13) for that deviation proves

\[
 \left\|
 \frac{Z_{\rm phys}(U_k(z))-Z_{\rm ref}(U_k(z))}
      {Z_{\rm ref}(U_k(z))}
 \right\|_{\rho}
 \le\frac{126M^n}{47p_{\rm flat}}(e^v-1).
 \tag{16}
\]

Consequently the sufficient test

\[
 \boxed{\quad
 v\le\log\!\left(1+\frac{47p_{\rm flat}}{252M^n}\right)
 \quad}
 \tag{17}
\]

makes the right side of (16) at most one half. The interacting signed
conditional partition is zero-free on the same complex chart. The
all-source bound (13) and real moving-event bound (15) are multiplied
by at most \(2e^v\). A genuine physical action makes the real
partition positive there by (11) and (16).

Equation (17) is a conditional theorem. This note does not assert
that the generated interaction satisfies it, or omit any term to
force it to do so.

## 6. Uniformity, finite verification and remaining obligations

For r marked terminal links one may assign \(\rho_e=g^2/(32r)\)
to each marked link, distributed among its three Pauli directions.
For all \(4V_k\) terminal links one may instead use
\(\rho_e=g^2/(128V_k)\). The norm constants in (8)--(17) do not depend
on r or j. The allowed original coupling and p_flat still depend on
the fixed starting volume through the inherited flat theorem.
The chart therefore is not a volume-uniform full-field neighborhood,
nor a depth-uniform nonlinear minimum theorem.

The accompanying exact program reconstructs all 324 paths of the
actual 81-path kernel on the full \(3^4\) fine torus, with four
independent noncommuting link assignments, and checks every mean
against a separate complex 2-by-2 matrix implementation. It checks
an explicitly curved terminal configuration and the rational
majorant constants. It certifies precisely those finite identities.
The full signed, analytic and source statements are the proofs
(1)--(17), with the cited complete source theorem as input.

The first actual remaining conditions are a local uniform signed
estimate across the full allowed terminal domain, the scalar body
with retained Majoranas, the actual compensated interaction bound,
and a common critical-mass trajectory. No B08, C14 or C15 completion
is claimed.

[flat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9936bbf2469acf8295cfacbb925a3bef6c35e0a1/n1/research/c15_axis_quartic_20261125/continuation/signed_flat_terminal_history.md
[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9936bbf2469acf8295cfacbb925a3bef6c35e0a1/n1/research/c15_axis_quartic_20261125/continuation/grouped_history_complement.md
