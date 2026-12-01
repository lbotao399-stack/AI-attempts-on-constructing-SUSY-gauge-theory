# Original determinant margins from the complete magnetic thermal envelope

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/admissibility`.
Issue 149; task `cliff40-15`; original Wilson–Majorana B08.3.
Input PR239: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.

This note gives the exact same-mass determinant consequences of the
companion [complete magnetic thermal envelope][envelope]. That envelope
is the distinct mathematical contribution of `/root`; its scalar
concavity proof has a different reviewer. This note separately checks
the physical weighting and the passage from the exact canonical square
to its original operator bound, and derives two explicit algebraic
necessary conditions at every common numerator/determinant zero.

No actual endpoint, zero, or source value is evaluated. The estimates
therefore do not complete B08.3.5 or change its score.

## 1. Complete thermal weighting and the original canonical square

Use the original source and parameter family of
[the paired magnetic estimate][paired], equations (1)–(5), with
\(N=3t\) and \(t\ge12\). The companion theorem denotes the
exact equal-time canonical magnetic square by

\[
Q=\frac1{N^3Z_N}\operatorname{Tr}_{\mathrm{physical}}
T^N\sum_a
\widehat{\sum_x\chi_a^B(x)}
\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger,
\qquad 0<Q\le\frac{24}{1+m}.
\tag{1}
\]

Both canonical square orderings agree by the exact full-source
anticommutation identity. For every unordered pair of unequal positive
transfer eigenvalues the weight in (1) is

\[
\frac{\lambda_r^N+\lambda_s^N}{N^3Z_N}
\sum_a\left|\left\langle r\left|
\widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle\right|^2.
\tag{2}
\]

The complete ordinary magnetic selfcurrent multiplies this weight by

\[
\frac{x^t+x^{2t}}{1+x^{3t}},
\qquad x=\lambda_s/\lambda_r\in(0,1).
\tag{3}
\]

Its negative centered derivative multiplies the very same weight by

\[
\frac{x^{t-1}(1-x^2)(1-x^t)}{2(1+x^{3t})}.
\tag{4}
\]

Equal-eigenvalue rows, including all degeneracies and diagonal entries,
retain factor one in (3) and factor zero in (4). Summing (2) and the
complete equal-eigenvalue terms is exactly \(Q\). Hence division by
\(Q\) gives a positive scalar averaging measure without altering the
underlying gauge or Majorana law. This is a calculation of the complete
trace, with all four spinor outputs and every common-momentum block.

The inherited strict magnetic centered derivative implies that at least
one unequal-eigenvalue contribution is nonzero. Therefore

\[
0<\langle\chi^B,\chi^B\rangle_t<Q\le\frac{24}{1+m}.
\tag{5}
\]

The companion theorem proves that (4), as a function of (3), is
strictly concave, continuous on the closed unit interval, and zero at
both endpoints. Applying Jensen to the exact measure above gives its
bound with \(Q\). Its replacement by \(24/(1+m)\) follows directly
from the same concavity: mixing a point with zero preserves its mean
argument and increases the perspective expression. In the companion
notation this is

\[
Q f_t\!\left(\frac{b}{Q}\right)
\le\frac{24}{1+m}
f_t\!\left(\frac{(1+m)b}{24}\right),
\qquad b=\langle\chi^B,\chi^B\rangle_t,
\tag{6}
\]

because \(f_t(0)=0\). All the variables and the function in (6) are
those already defined in the companion theorem; no new source or norm
is introduced.

This verifies the physical normalization of its final estimate

\[
\begin{aligned}
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le{}&\langle\chi^B,\chi^B\rangle_t\,
\sinh\!\left[
\frac1t\operatorname{arcosh}
\frac{24/(1+m)+\langle\chi^B,\chi^B\rangle_t}
     {2\langle\chi^B,\chi^B\rangle_t}\right]\\
&\qquad\cdot
\sqrt{\frac{24/(1+m)-\langle\chi^B,\chi^B\rangle_t}
            {24/(1+m)+3\langle\chi^B,\chi^B\rangle_t}}.
\end{aligned}
\tag{7}
\]

All square roots and the inverse hyperbolic cosine in (7) have their
real positive arguments by (5).

## 2. Exact original determinant on the entire possible-zero set

Retain the original quantities introduced in the electric-row theorem:

\[
A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t>0,
\qquad C=-\partial_0^c\operatorname{Re}
\langle\chi^E,\chi^B\rangle_t,
\qquad G_+=-\partial_0^c c_2(t)>0.
\tag{8}
\]

Here \(A\) is that electric derivative selfresponse, as in the
inherited electric-row notation; it is not the different mixing
readout of the original Ward prescription. The original Wronskian is
\(W=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0\).

At every actual zero of the complete numerator \(P\), the exact
[original inverse relation][inverse], equation (18), gives

\[
\frac{\widehat\delta}{Z_N^2 W}
=\frac{A+C}{G_+}
=\frac{A+G_++\partial_0^c\langle\chi^B,\chi^B\rangle_t}
       {2G_+}.
\tag{9}
\]

The second equality follows by expanding the full-current derivative
\(G_+=A-\partial_0^c\langle\chi^B,\chi^B\rangle_t+2C\).
The factor \(Z_N^2\) in (9) retains the original two independent
integrations. In particular (9) is not a same-history surrogate.

Substitution of (7) into (9) gives the explicit lower margin

\[
\begin{aligned}
\frac{\widehat\delta}{Z_N^2 W}
\ge{}&\frac{A+G_+}{2G_+}
-\frac{\langle\chi^B,\chi^B\rangle_t}{2G_+}
\sinh\!\left[
\frac1t\operatorname{arcosh}
\frac{24/(1+m)+\langle\chi^B,\chi^B\rangle_t}
     {2\langle\chi^B,\chi^B\rangle_t}\right]\\
&\qquad\cdot
\sqrt{\frac{24/(1+m)-\langle\chi^B,\chi^B\rangle_t}
            {24/(1+m)+3\langle\chi^B,\chi^B\rangle_t}}.
\end{aligned}
\tag{10}
\]

The strict real derivative Gram gives a second, complementary bound.
Its bilinear form pairs the complete magnetic source with the complete
full current, whose mixed derivative is
\(-\partial_0^c\langle\chi^B,\chi^B\rangle_t+C\).
These two real source columns are linearly independent in that
strict form. Therefore

\[
\left| -\partial_0^c\langle\chi^B,\chi^B\rangle_t+C\right|^2
<\left[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\right]G_+.
\tag{11}
\]

Since \(A+C=G_+-[-\partial_0^c\langle\chi^B,\chi^B\rangle_t+C]\),
equations (9) and (11) imply

\[
\boxed{
\frac{\widehat\delta}{Z_N^2 W}
>1-\sqrt{\frac{-\partial_0^c\langle\chi^B,\chi^B\rangle_t}{G_+}},
\qquad P=0.
}
\tag{12}
\]

The right side of (7) can replace the magnetic derivative inside the
square root in (12). In particular, if that complete envelope is at
most \(G_+\), (12) proves a strictly positive actual determinant
at the same numerator zero. A strict margin below \(G_+\) gives
the displayed quantitative margin directly. Neither comparison is
asserted to hold for the unevaluated physical source values.

## 3. Two explicit algebraic necessary conditions at every common zero

The scalar envelope admits two simple strict bounds that retain its
dependence on the actual magnetic selfcurrent. For the scalar argument
\(a\in(0,1)\), already used in the companion theorem, write
\(y=x^t\) in its exact relation

\[
a=\frac{y}{1-y+y^2}>y.
\]

Every factor omitted in the following scalar upper bound is strictly
between zero and one, so

\[
f_t(a)
=\frac{x^{t-1}(1-x^2)(1-x^t)}{2(1+x^{3t})}
<\frac12 x^{t-1}<\frac12 a^{1-1/t}.
\tag{13}
\]

There is also an exact scalar identity, with the companion variable
\(u=\operatorname{arcosh}[(1+a)/(2a)]>0\):

\[
\frac{f_t(a)}{1-a}
=\frac{x^{t-1}}{2\sum_{k=0}^{t-1}x^{2k}}
=\frac{\sinh(u/t)}{2\sinh u}.
\tag{13a}
\]

The first equality follows by canceling \(1-x^t\) and factoring
\(1-x^{2t}=(1-x^2)\sum_{k=0}^{t-1}x^{2k}\) in the complete
scalar kernel. The second follows from \(u=-t\log x\).
The arithmetic–geometric mean inequality is strict here:
\(\sum_{k=0}^{t-1}x^{2k}>t x^{t-1}\), since the \(t\)
positive terms are not all equal for \(0<x<1\) and \(t>1\).
Equivalently strict convexity gives
\(\sinh(u/t)<\sinh u/t\). Therefore

\[
f_t(a)<\frac{1-a}{2t}.
\tag{14}
\]

Consequently (7) yields both actual bounds

\[
\boxed{\begin{aligned}
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&<\frac12\left(\frac{24}{1+m}\right)^{1/t}
[\langle\chi^B,\chi^B\rangle_t]^{1-1/t},\\
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&<\frac{24/(1+m)-\langle\chi^B,\chi^B\rangle_t}{2t}.
\end{aligned}}
\tag{15}
\]

The two bounds in (15) can also be derived directly from the complete
measure (2), independently of the companion's stronger concavity
theorem for \(f_t\). For (13), apply concavity of
\(a^{1-1/t}\) to that positive measure. For (14), the bound is
linear in \(a\), so its average is exactly
\([Q-\langle\chi^B,\chi^B\rangle_t]/(2t)\). Strictness survives
because the original magnetic response has a nonzero unequal-energy
row. Finally use \(Q\le24/(1+m)\). Thus (16) below already follows
from the exact thermal weights and canonical source square.

At a common zero \(P=\widehat\delta=0\), the original inverse
identity gives \(\tau_1=0\); equation (9) then gives
\(A+G_+=-\partial_0^c\langle\chi^B,\chi^B\rangle_t\).
Thus every such zero must satisfy the two strict algebraic inequalities

\[
\boxed{\begin{aligned}
[2(A+G_+)]^t
&<\frac{24}{1+m}\,
  [\langle\chi^B,\chi^B\rangle_t]^{t-1},\\
\langle\chi^B,\chi^B\rangle_t+2t(A+G_+)
&<\frac{24}{1+m}.
\end{aligned}}
\tag{16}
\]

There are no unknown polynomial-order constants in these tests.
The mass, coupling, period, source and original positive partition are
identical in every term. Violation of either inequality, including
equality at its displayed threshold, excludes a common zero. More
strongly, at any actual numerator zero satisfying either reversed
nonstrict inequality, (9) and the corresponding strict bound in (15)
give \(\widehat\delta>0\).

For a quantitative margin, substitute either explicit upper bound of
(15) for the magnetic derivative in (9). This gives respectively

\[
\begin{aligned}
\frac{\widehat\delta}{Z_N^2W}
&>\frac{A+G_+
-\tfrac12[24/(1+m)]^{1/t}
 [\langle\chi^B,\chi^B\rangle_t]^{1-1/t}}{2G_+},\\
\frac{\widehat\delta}{Z_N^2W}
&>\frac{A+G_+
-[24/(1+m)-\langle\chi^B,\chi^B\rangle_t]/(2t)}{2G_+},
\qquad P=0.
\end{aligned}
\tag{17}
\]

These signed bounds use the original Wronskian and determinant,
including both complete histories. They do not add positivity as a
mandatory acceptance condition; they give sufficient nonvanishing
conditions when their actual source comparisons can be established.

## 4. Remaining physical work

The estimates prove a smaller possible common-zero region expressed in
actual source values. They do not show that the original parameter
family avoids that region, and they do not establish a numerator zero.
Actual same-family signs or regular masses with
\(N|P/\widehat\delta|\to0\) remain open. No stronger uniqueness,
root slope, bounded mixing, or physical gap is assumed. The original
Pfaffian polynomial, all source contacts, both thermal arcs, complete
spinor outputs, and all independent integrations are preserved.

[envelope]: complete_magnetic_thermal_envelope.md
[paired]: complete_paired_magnetic_bound.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md
