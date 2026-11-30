# A coupled determinant and original mass-residual certificate

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input: `58e42f1cb86ce746158e9692ccaf0b878162cd7d`, PR #239,
Issue #149 / `cliff40-15`, original Wilson–Majorana B08.3.

## Result and hypotheses

The complete thermal Gram calculation in the [companion proof][gram]
gives a determinant lower bound and a quadratic enclosure of the
**original** physical mass quotient. The same physical magnetic norm
controls both errors. Their covariance is retained in the quadratic;
independently maximizing the numerator and denominator errors would
lose it. Every displayed inequality is at one mass and one coupling.
No positive physical margin is asserted without the explicit condition
(4). This calculation does not establish an admissible mass sequence.

Keep the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad \beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\]

The original readouts obey

\[
\begin{aligned}
G_+&=-\partial_0^c c_2>0,\\
W&=c_1\partial_0^c c_1+c_2G_+>0,\\
\frac{P}{Z_N^2}
 &=G_+\tau_2-(\partial_0^c c_1)(A+C),\\
\frac{\widehat\delta}{Z_N^2}
 &=c_1\tau_2+c_2(A+C),\\
\mathfrak m&=\frac{P}{\widehat\delta}
 \quad\text{where }\widehat\delta\ne0.
\end{aligned}
\tag{1}
\]

Here the existing derivative forms are
\(A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t\) and
\(C=-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t\).
Thus
\(G_+=A-\partial_0^c\langle\chi^B,\chi^B\rangle_t+2C\).
These are full source contractions with the original vacuum denominator.
The original mass quotient and its source definitions are equations
(2.2), (3.2) of the [physical condition][condition]; the same-mass
identity is equation (13) of the [longitudinal calculation][longitudinal].

## 1. The complete magnetic error in the determinant

Use the complete real derivative-weighted spinor inner product from
the companion proof. At every positive-gap transition, the two current
columns are

\[
\langle r|T_\chi|s\rangle,
\qquad
\coth(tE_{rs}/2)\gamma_0\langle r|T_\chi|s\rangle.
\]

Their squared norms are respectively \(G_+\) and the complete
second moment bounded by \(G_++2c_2/t\). Their real inner product
is \(\partial_0^c c_1\). The full electric column equals the full
current column minus the full magnetic column, including matrix
elements where the current column vanishes. Consequently the exact
determinant error is minus the inner product of the full magnetic
column with

\[
c_2\langle r|T_\chi|s\rangle
+c_1\coth(tE_{rs}/2)\gamma_0
                  \langle r|T_\chi|s\rangle.
\]

Expanding its entire squared norm and then using the thermal bound
gives

\[
\boxed{
\left|\frac{\widehat\delta}{Z_N^2}-W\right|^2
\le
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right].
}
\tag{2}
\]

In particular the original physical determinant satisfies the
one-sided lower bound

\[
\boxed{
\frac{\widehat\delta}{Z_N^2}
\ge W-
\sqrt{
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right]}.
}
\tag{3}
\]

This is an unconditional bound; its right side has not been proved
positive on the physical mass-search domain. The sufficient
same-mass positivity condition used in the rest of this note is

\[
\boxed{
W^2>
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right].
}
\tag{4}
\]

No estimate of a magnetic selfcorrelation by a constant is made
before the complete current and magnetic columns have been sewn.
All spinor outputs, both electric boundaries and both thermal arcs
remain. The physical magnetic norm in (2) includes its entire
contribution at every zero of the full-current matrix element.

## 2. A joint quadratic bound on the original quotient

The exact numerator error, after substituting
\(T_{\chi^E}=T_\chi-T_{\chi^B}\), is the real inner product of
the magnetic column with

\[
(\partial_0^c c_1)\langle r|T_\chi|s\rangle
-G_+\coth(tE_{rs}/2)\gamma_0
                      \langle r|T_\chi|s\rangle.
\tag{5}
\]

At a regular mass, multiply the exact determinant identity by
\(\mathfrak m\) and add (5). The magnetic inner product is then
exactly \(\mathfrak m W\), with full current column

\[
\bigl(\partial_0^c c_1+\mathfrak m c_2\bigr)
                         \langle r|T_\chi|s\rangle
+\bigl(\mathfrak m c_1-G_+\bigr)
 \coth(tE_{rs}/2)\gamma_0\langle r|T_\chi|s\rangle.
\tag{6}
\]

Apply Cauchy–Schwarz once to this full column. Replacing its exact
gamma-zero second moment by \(G_++2c_2/t\) is legitimate:
the change is multiplied by the nonnegative square
\((\mathfrak m c_1-G_+)^2\). Expansion gives

\[
\boxed{\begin{aligned}
&\left\{W^2-
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right]
\right\}\mathfrak m^2\\
&\quad+2c_1
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[G_+^2+\frac{2c_2G_+}{t}
             -(\partial_0^c c_1)^2\right]\mathfrak m\\
&\quad-
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]G_+
\left[G_+^2+\frac{2c_2G_+}{t}
             -(\partial_0^c c_1)^2\right]
\le0.
\end{aligned}}
\tag{7}
\]

The covariance term in the middle line is indispensable. In
particular the numerator and determinant errors are not independent.
Equation (7) holds at every regular physical mass; positivity of its
leading coefficient is needed only for the finite interval below.

## 3. Exact discriminant and explicit sufficient residual bound

The following identity performs the cancellation in the discriminant:

\[
\begin{aligned}
&G_+\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right]\\
&\quad-c_1^2\left[G_+^2+\frac{2c_2G_+}{t}
                     -(\partial_0^c c_1)^2\right]
=(c_2G_++c_1\partial_0^c c_1)^2=W^2.
\end{aligned}
\tag{8}
\]

The square bracket in the second line is nonnegative by the full
two-column Gram. Thus (4) implies

\[
G_+> -\partial_0^c\langle\chi^B,\chi^B\rangle_t.
\tag{9}
\]

One quarter of the discriminant of (7) is exactly

\[
W^2
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[G_+^2+\frac{2c_2G_+}{t}-(\partial_0^c c_1)^2\right]
\left[G_++\partial_0^c\langle\chi^B,\chi^B\rangle_t\right].
\tag{10}
\]

Solving the complete quadratic, including its linear coefficient,
therefore gives the explicit bound

\[
\boxed{\begin{aligned}
|\mathfrak m|\le
\frac{
\begin{aligned}
&|c_1|\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
 \left[G_+^2+\frac{2c_2G_+}{t}-(\partial_0^c c_1)^2\right]\\
&+W\sqrt{
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[G_+^2+\frac{2c_2G_+}{t}-(\partial_0^c c_1)^2\right]
\left[G_++\partial_0^c\langle\chi^B,\chi^B\rangle_t\right]}
\end{aligned}
}{
W^2-
\bigl[-\partial_0^c\langle\chi^B,\chi^B\rangle_t\bigr]
\left[(c_2^2+c_1^2)G_+
 +2c_1c_2\partial_0^c c_1+\frac{2c_1^2c_2}{t}\right]
}.
\end{aligned}}
\tag{11}
\]

All quantities in (11) are original one-mass physical readouts or
complete magnetic selfcorrelations. Their normalization is retained:
\(\widehat\delta=Z_N^2\delta\) and
\(\mathfrak m=P/\widehat\delta\). The partition therefore cancels
from the quotient, not from a separate source estimate.

A rigorously selected admitted sequence for which (4) holds and
\(N\) times the right side of (11) tends to zero would satisfy the
original controlled-residual condition. This implication keeps the
original coupling, cutoff and selection requirements. Such a sequence
has **not** been constructed here. Neither (4) nor this limiting
estimate follows from the currently available absolute magnetic bound.
In particular (9) still compares the actual long-distance signals.

## Scope, verification and next estimate

The result supplies unconditional inequalities (2), (3), (7) and the
conditional original-quotient bound (11). No actual endpoint sign,
same-mass determinant exclusion on the required family, or mass
sequence is claimed. The full Wilson insertion and Pfaffian/contact
polynomials are already contained in the original source maps used
in (1); none is discarded or replaced by an absolute Pfaffian.

The accompanying exact verifier checks the full Gram determinant,
the combined norm before expansion, the sign of the second-moment
replacement, the discriminant cancellation and a rational full-column
example with both signs of the numerator. These finite identities are
distinct from evaluating the physical Haar integrals. Analytic
uniformity of the thermal constant is proved in the companion note.

The next missing estimate is a current-relative physical bound
sufficient for (4) and for the limit following (11), or the original
signed anchor and same-mass bracket route. The reviewed score remains
\(1011/25=40.44\); no scoring files are modified.

[gram]: ../conditional/complete_thermal_gram_remainder.md
[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[longitudinal]: ../../b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
