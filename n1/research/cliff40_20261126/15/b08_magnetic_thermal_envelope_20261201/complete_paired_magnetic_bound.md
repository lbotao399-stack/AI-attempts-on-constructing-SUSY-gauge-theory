# Complete magnetic response with both thermal row weights

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/admissibility`.
Issue 149; task `cliff40-15`; original Wilson–Majorana B08.3.
Scientific input: PR239 at `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.
Distinct internal AI mathematical review is a separate contribution.

The new estimate retains both thermal orientations in the response and
both row weights in its complete canonical square. It improves the
existing actual integrated magnetic estimate at every admitted cutoff.
It also gives a sharper necessary condition at every common original
numerator/determinant zero. No actual tuned mass or new completion
credit is established.

## 1. Original source, complete canonical square, and folded response

Keep the original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad \beta_N=4\log N,\qquad g_N^2=1/\log N.
\tag{1}
\]

The normalized magnetic source is the entire canonical source
\(\widehat{\sum_x\chi_a^B(x)}\), with the original density, all
clover leaves, all spatial/color positions, and all four spinor
outputs. The [complete magnetic-source theorem][magnetic], equations
(6)–(8), supplies the exact full operator identity and inequality

\[
\begin{aligned}
\sum_a
\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
\widehat{\sum_x\chi_a^B(x)}
&=\sum_a
\widehat{\sum_x\chi_a^B(x)}
\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger\\
&=2\sum_{\substack{1\le i<j\le3\\x,y,c,d}}
F_{ij}^{\,c}(x)(B_m^{-1})_{xc,yd}F_{ij}^{\,d}(y)\,I\\
&\preceq\frac{24N^3}{1+m}I.
\end{aligned}
\tag{2}
\]

This identity uses the entire spatial inverse, including every
off-diagonal entry. Its source map and full coherent adjoint are
unchanged. In particular, the coherent adjoint's unitary spinor
matrix gives, for every pair of complete physical transfer states,

\[
\sum_a\left|\left\langle r\left|
\widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle\right|^2
=\sum_a\left|\left\langle s\left|
\widehat{\sum_x\chi_a^B(x)}\right|r\right\rangle\right|^2.
\tag{3}
\]

The states \(r,s\) in this note are the inherited complete transfer
states; their positive eigenvalues are \(\lambda_r,\lambda_s\).
For \(\lambda_r>\lambda_s\), the scalar
\(x=\lambda_s/\lambda_r\) lies in \((0,1)\). Equations (9)–(11)
of the same source theorem give the exact folded derivative

\[
\begin{aligned}
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
={}&\frac1{2N^3Z_N}
\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\lambda_r^N x^{t-1}(1-x^2)(1-x^t)\\
&\qquad\cdot\sum_a\left|\left\langle r\left|
\widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle\right|^2.
\end{aligned}
\tag{4}
\]

Both temporal arcs are already in \(1-x^t\). The exact temporal
centered derivative supplies \(1-x^2\). Equal-eigenvalue rows have
their exact zero derivative. All allowed common momenta remain.

Using (3), the positive row sum satisfies

\[
\begin{aligned}
&\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
(\lambda_r^N+\lambda_s^N)
\sum_a\left|\left\langle r\left|
\widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle\right|^2\\
&\quad\le\sum_r\lambda_r^N
\sum_{s,a}\left|\left\langle r\left|
\widehat{\sum_x\chi_a^B(x)}\right|s\right\rangle\right|^2\\
&\quad\le\frac{24N^3}{1+m}\sum_r\lambda_r^N
=\frac{24N^3 Z_N}{1+m}.
\end{aligned}
\tag{5}
\]

The first inequality only adds the nonnegative equal-eigenvalue
terms of the full square. It does not delete them from the physical
law. The second uses the second ordering in (2); the trace is the
original physical trace. Thus no source-free or different-period
partition is substituted.

Since \(N=3t\), divide each factor in (4) by the already retained
\(\lambda_r^N+\lambda_s^N\), and then use (5). The new bound is

\[
\boxed{
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le\frac{12}{1+m}
\max_{0\le x\le1}
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}}.
}
\tag{6}
\]

The positive strictness is inherited from the [original real
electric/magnetic response theorem][response]. Every sum and
comparison above is nonnegative; the full finite neighboring-time
traces justify their limits. No inverse transfer power occurs.

## 2. Exact maximum and an explicit cutoff-uniform rational bound

For the following scalar calculation alone, set \(v=-t\log x>0\).
The complete scalar kernel in (6) is exactly

\[
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}}
=\frac{2\sinh(v/t)\sinh(v/2)}{\cosh(3v/2)}.
\tag{7}
\]

The logarithmic derivative of the right side with respect to \(v\)
and its derivative are

\[
\begin{aligned}
&\frac1t\coth(v/t)+\frac12\coth(v/2)
 -\frac32\tanh(3v/2),\\
&-\frac1{t^2}\operatorname{csch}^2(v/t)
 -\frac14\operatorname{csch}^2(v/2)
 -\frac94\operatorname{sech}^2(3v/2)<0.
\end{aligned}
\tag{8}
\]

The first line tends to positive infinity at zero and to
\(1/t-1<0\) at infinity. Consequently there is one interior
maximizer. It is characterized exactly, in the inherited scalar
\(x\), by

\[
t-1-\frac{2x^2}{1-x^2}
-\frac{t x^t}{1-x^t}
-\frac{3t x^{3t}}{1+x^{3t}}=0.
\tag{9}
\]

All denominators in (9) are positive at the root. Clearing them
gives a finite integer polynomial, so the unique maximum can also
be bounded to any rational precision by complete real-root
isolation. No numerical value is needed for the following uniform
estimate.

At fixed \(v>0\), the derivative with respect to a positive real
\(t\) is

\[
\frac{d}{dt}\bigl[t\sinh(v/t)\bigr]
=\sinh(v/t)-(v/t)\cosh(v/t)<0.
\tag{10}
\]

The last inequality follows because
\(z\cosh z-\sinh z=\int_0^z u\sinh u\,du>0\).
It follows from (7)–(10) that the maximum of \(t\) times the
kernel for every \(t\ge12\) is bounded by the corresponding
maximum at \(t=12\).

The fixed-degree inequality needed at \(t=12\) is

\[
\boxed{
31(1+x^{36})-720x^{11}+720x^{13}
+720x^{23}-720x^{25}\ge\frac1{64}>0,
\qquad 0\le x\le1.
}
\tag{11}
\]

Here (11) is certified exactly, not by sample points. Divide the
unit interval into the sixteen intervals
\([i/16,(i+1)/16]\), \(i=0,\ldots,15\). Substitute
\(x=(i+y)/16\) into the complete polynomial on the left of (11)
and express the result in the degree-36 Bernstein basis
\(\binom{36}{k}y^k(1-y)^{36-k}\), \(k=0,\ldots,36\).
Each basis function is nonnegative and their sum is one on the
whole unit interval. The exact minimum among all 592 rational
coefficients is

\[
\frac{4387862929999181388037494984376599}
     {176538093190184139370036875193483264}
>\frac1{64}.
\tag{12}
\]

The adjacent exact certificate records every coefficient; the
read-only verifier reconstructs the complete polynomial from the
entire basis on every interval before checking (12). This finite
coefficient proof establishes (11) at every real point. Equations
(7) and (10) then establish the bound at every required cutoff.

Dividing (11) by \(720(1+x^{36})\) gives the strict bound
\(31/720\) for the \(t=12\) kernel. Therefore

\[
\boxed{
\max_{0\le x\le1}
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}}
<\frac{31}{60t},\qquad t\ge12.
}
\tag{13}
\]

Combining (6) and (13) yields the complete actual-model estimate

\[
\boxed{
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{31}{5(1+m)t}
=\frac{93}{5(1+m)N}.
}
\tag{14}
\]

The bound in (6) is stronger than its explicit consequence (14).
The rational estimate in (14) is already strictly stronger, for
every \(t\ge12\), than the prior bound

\[
\frac{24}{(1+m)(t+1)}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\tag{15}
\]

Indeed \(\log(1+u)<u\) for \(u>0\) implies the power in
(15) is greater than \(1/e>1/3\). The inequality \(e<3\)
follows directly by summing its factorial series. Thus \(t\)
times (15) is greater than \(96/[13(1+m)]\), and
\(96/13>31/5\) since \(480>403\). This comparison does not
use rounded constants.

## 3. Necessary condition at an actual common zero

The original source identities give

\[
2\tau_1=-\partial_0^c\langle\chi^B,\chi^B\rangle_t
+\partial_0^c\langle\chi^E,\chi^E\rangle_t
+\partial_0^c c_2(t).
\tag{16}
\]

Both original electric and full-current selfresponses are strictly
positive after multiplication by minus one. The accepted common-zero
theorem gives \(P=\widehat\delta=0\) if and only if
\(\tau_1=\tau_2=0\) on the original cap. Consequently every
actual common zero must obey the stronger quantitative restriction

\[
\boxed{
0<-\partial_0^c c_2(t)
< -\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{93}{5(1+m)N}.
}
\tag{17}
\]

The same implication holds at every zero of \(\tau_1\).
Equivalently, an actual mass with
\(-\partial_0^c c_2(t)\ge93/[5(1+m)N]\) cannot be a common
numerator/determinant zero. The sharper cutoff-dependent maximum
from (6) can replace the last threshold in this implication.

No original mass is shown to violate (17). The necessary condition
therefore does not prove that the possible-zero set is empty or
provide an admissible numerator zero. The other response
\(\tau_2\), the full physical mass ratio, the original signed
law, and both independent histories remain unchanged. B08.3.5 is
open and the new completion credit is zero.

## 4. Verification and exact input provenance

`verify_complete_paired_magnetic_bound.py` performs two exact groups:

1. It reconstructs all sixteen complete Bernstein expansions,
   verifies every coefficient and the minimum (12), and proves the
   rational scalar inequality (11). It also checks the exact
   threshold comparison \(96/13>31/5\).
2. It contracts every ordered thermal transition for a complete
   rational four-output norm-symmetric algebra fixture at each of
   \(N=36,39,42,45\), including repeated eigenvalues and all
   common-momentum blocks. It checks the two-arc derivative (4),
   the row-weight accounting (5), and the exact kernel conversion
   before any inequality is applied. The prescribed unitary spinor
   reversal verifies the pairwise norm symmetry used in (5); these
   arrays are not asserted to realize an involutive physical
   operator-adjoint relation. They are complete algebra fixtures,
   not physical transfer eigenvalues or Haar integrals.

The all-field source identity (2) is imported at its exact pinned
scope. The novel physical estimate is its composition with the
exact two-row accounting and complete thermal scalar maximum.
There is no new score claim or formal proof-assistant claim.

Input blobs at the scientific input commit:

- `b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md`:
  `dc04d453e8816a3b6be58b3c822d54a7319eec12`.
- `b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md`:
  `49fd560fd968239f5afb3151bdc0604fcf739097`.

[magnetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/electric/complete_integrated_electric_row_bound.md
[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md
