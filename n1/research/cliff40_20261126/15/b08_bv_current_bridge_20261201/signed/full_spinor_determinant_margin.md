# The complete two-history determinant kernel and its unchanged source remainder

1 December 2026. Human operator: Li Botao. Actual system: ChatGPT,
GPT-6 Astra Pro. Author: `/root/history_exchange`; the nonnegative
two-history kernel was proposed by `/root` and independently derived
here. Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input: `890995fbbfb84c8b839ad648dcfa45799e28498f`.
The positive-endpoint scalar input is read at the separate PR207 pin
`375d6163f41b28920b69e719b300b5aaa38eb3a5`.

The exact original determinant is the sum of a nonnegative complete
two-history expression and a signed, explicitly bounded remainder.
The same full source difference occurs in the companion numerator
calculation. No source is set equal to its reference term. No physical
relative remainder estimate, endpoint sign, admissible mass, or new
completion credit is asserted. The reviewed score remains `1011/25`.

## 1. Original full readouts and both thermal orientations

Retain
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad g_N^2=1/\log N,\quad\beta_N=4\log N.
\tag{1}
\]
Every transfer eigenvalue, common momentum, source column, spinor norm,
partition factor, and centered derivative has the meaning in the
[complete longitudinal source formulas][longitudinal]. In particular,
\(T_\chi=T_{\chi^E}+T_{\chi^B}\),
\(G_+=-\partial_0^cc_2>0\), and
\(W=c_1\partial_0^cc_1+c_2G_+>0\). The original determinant is
\(\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1\).
For \(\lambda_r>\lambda_s>0\), retain the inherited
\(E_{rs}=\log(\lambda_r/\lambda_s)\). The original complete current is
\[
\begin{aligned}
c_2={}&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\cosh(tE_{rs}/2)\|\langle r|T_\chi|s\rangle\|^2\\
&+\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r=\lambda_s}}
\frac{\lambda_r^{N-4}}{N^3Z_N}
\|\langle r|T_\chi|s\rangle\|^2,\\
c_1={}&-\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle.
\end{aligned}
\tag{2}
\]
The equal-eigenvalue sum is over all ordered pairs, including all
degeneracies. Its centered derivative is exactly zero. The unequal
terms include both original arc weights. All contractions in this
note retain the entire four-spinor column; the two common momenta in
a product remain independent.

Substitute only the algebraic identity
\[
2\langle r|T_{\chi^E}|s\rangle
=(I_4\pm\gamma_0)\langle r|T_\chi|s\rangle
+\langle r|T_{\chi^E}-T_{\chi^B}|s\rangle
\mp\gamma_0\langle r|T_\chi|s\rangle
\tag{3}
\]
in the original mixed rows. Both sign choices below are separate exact
identities; upper signs give the positive-mass orientation used by the
companion numerator calculation. The result is
\[
\begin{aligned}
\frac{\widehat\delta}{Z_N^2}={}&
\frac12\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\\
&\quad\times\langle r|T_\chi|s\rangle^\dagger
\left[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0\right]
(I_4\pm\gamma_0)\langle r|T_\chi|s\rangle\\
&+\frac12\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\\
&\quad\times\operatorname{Re}\!\left\{
\langle r|T_\chi|s\rangle^\dagger
\left[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0\right]
\left[\langle r|T_{\chi^E}-T_{\chi^B}|s\rangle
\mp\gamma_0\langle r|T_\chi|s\rangle\right]\right\}.
\end{aligned}
\tag{4}
\]
The first contraction is real because its two Hermitian matrices
commute. The second retains the physical real part. This is an
identity for the complete sources, including electric norm on rows
where the full current matrix element vanishes.

## 2. Exact nonnegative kernel

The first sum on the right of (4) equals the following three complete
sums:
\[
\begin{aligned}
&\frac1{N^6Z_N^2}\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\\lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\\lambda_{r_2}>\lambda_{s_2}}}
(\lambda_{r_1}\lambda_{s_1}\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}
\sinh E_{r_2s_2}\\
&\quad\times\left[\|\langle r_1|T_\chi|s_1\rangle\|^2
\mp\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
\langle r_1|T_\chi|s_1\rangle\right]\\
&\quad\times\left[\|\langle r_2|T_\chi|s_2\rangle\|^2
\pm\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_\chi|s_2\rangle\right]
\sinh\!\left[\frac t2(E_{r_1s_1}+E_{r_2s_2})\right]\\[3pt]
&+\frac1{2N^6Z_N^2}\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\\lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\\lambda_{r_2}>\lambda_{s_2}}}
(\lambda_{r_1}\lambda_{s_1}\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}
(\sinh E_{r_2s_2}-\sinh E_{r_1s_1})\\
&\quad\times\left[\|\langle r_1|T_\chi|s_1\rangle\|^2
\pm\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
\langle r_1|T_\chi|s_1\rangle\right]\\
&\quad\times\left[\|\langle r_2|T_\chi|s_2\rangle\|^2
\pm\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_\chi|s_2\rangle\right]
\sinh\!\left[\frac t2(E_{r_2s_2}-E_{r_1s_1})\right]\\[3pt]
&+\frac1{N^6Z_N^2}\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\\lambda_{r_1}=\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\\lambda_{r_2}>\lambda_{s_2}}}
\lambda_{r_1}^{N-4}(\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}
\sinh E_{r_2s_2}\sinh(tE_{r_2s_2}/2)\\
&\quad\times\|\langle r_1|T_\chi|s_1\rangle\|^2
\left[\|\langle r_2|T_\chi|s_2\rangle\|^2
\pm\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_\chi|s_2\rangle\right].
\end{aligned}
\tag{5}
\]

Here is a direct derivation of the factors. Insert (2) in the first
sum of (4), multiply the full spinor contractions, and use
\[
\begin{aligned}
\cosh(tE_{r_1s_1}/2)\sinh(tE_{r_2s_2}/2)
\pm\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)
={}&\sinh\!\left[\frac t2(E_{r_2s_2}\pm E_{r_1s_1})\right].
\end{aligned}
\tag{6}
\]
Writing each full norm and gamma-zero contraction as half the sum or
difference of their two displayed quadratic forms gives coefficient
`1/4` before the product of the two original factors `2/(N^3 Z_N)`.
This gives the first coefficient in (5). Exchange the two complete
histories in the difference term and average; the odd hyperbolic sine
then gives `1/8`, and hence the second coefficient in (5). Multiplying
the complete equal-gap part of (2) by the remaining derivative row
gives the third coefficient. There is no equal-gap contribution to
the differentiated row.

Each summand in (5) is nonnegative. Indeed
\[
\left|\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle\right|
\le\|\langle r|T_\chi|s\rangle\|^2
\tag{7}
\]
follows from the complete Hermitian involution
\(\gamma_0^\dagger=\gamma_0\), \(\gamma_0^2=I_4\).
Both factors in the difference kernel have the same sign because
`sinh` is strictly increasing. Every other factor is nonnegative.
No eigenvector condition for the output spinor is used.

One may first do this calculation with finite complete transfer sums.
The bound (7), together with `sinh(tE/2)<=cosh(tE/2)`, bounds each
double sum by products of the ordinary full-current norm and its
finite derivative or `coth`-weighted derivative norm. The latter is
finite by Cauchy–Schwarz and (11). Thus the products converge
absolutely, and exchanging the two complete histories is justified
before passing to the full trace.

There is a useful strictness implication:
\[
G_+>|\partial_0^cc_1|
\quad\Longrightarrow\quad
\text{the first sum in (5) is strictly positive for both sign choices.}
\tag{8}
\]
To prove this, suppose that one of the two full quadratic forms in
(7), added to or subtracted from the full norm, vanished on every
positive-gap transition. The spectral formulas then give
\[
|\partial_0^cc_1|
=\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2
\ge G_+,
\tag{9}
\]
contrary to (8). Thus each quadratic form is strictly positive on
at least one complete positive-gap row. Their independent product
occurs in (5), where the energy-sum hyperbolic sine is strictly
positive. This proves (8) without deleting any row. The scalar
inequality on the left of (8) holds eventually at the positive
endpoint by [the fixed-mass frequency theorem, equation (2)][frequency]
applied to the full original-current readouts. It is not asserted
throughout the mass cap. Strict reference positivity is not a lower
rate for the complete determinant after its remainder.

## 3. Exact error coefficient and its finite thermal bound

Cauchy–Schwarz bounds the absolute value of the second sum in (4) by
\[
\begin{aligned}
\frac12\Bigg[&c_2^2G_++2c_1c_2\partial_0^cc_1
+c_1^2\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\coth^2(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2\Bigg]^{1/2}\\
\times\Bigg[&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\left\|\langle r|T_{\chi^E}-T_{\chi^B}|s\rangle
\mp\gamma_0\langle r|T_\chi|s\rangle\right\|^2\Bigg]^{1/2}.
\end{aligned}
\tag{10}
\]
The first bracket is exactly the full squared norm of
\([c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
\langle r|T_\chi|s\rangle\), summed with the displayed derivative
weight. In particular it is nonnegative even when its cross term is
negative. Squaring the full matrix, before taking any absolute value,
gives the coefficient `2 c1 c2` in (10).

The [complete thermal calculation][thermal] proves
\[
\begin{aligned}
&\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\coth^2(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2\\
&\hspace{40pt}<G_++\frac{2c_2}{t}.
\end{aligned}
\tag{11}
\]
Its exact scalar remainder is `2 sinh(E)/sinh(tE)` relative to the
ordinary current weight. This is strictly below `2/t` at every
positive gap. Equal-gap ordinary current remains in `c2`; no limit
value is inserted into a derivative sum at exactly zero gap.
Consequently the first bracket of (10) is at most
\[
c_2^2G_++2c_1c_2\partial_0^cc_1
+c_1^2\left(G_++\frac{2c_2}{t}\right).
\tag{12}
\]
The inequality is strict when \(c_1\ne0\). The second bracket of
(10) is finite: the triangle inequality bounds its square root by
the sum of the three finite full derivative norms of
`chi^E`, `chi^B` and `chi`. No lower spectral gap is needed.

Equations (4), (5) and (10) are a quantitative conditional certificate:
if the actual right side of (10) is smaller than the actual sum (5),
then \(\widehat\delta>0\). Normalizing every term by the unchanged
\(c_2^2\) gives the certificate at
\(\widehat\delta/(Z_Nc_2)^2\). This note proves neither of those
actual strict inequalities. In particular an absolute magnetic or
minority-source bound cannot be silently divided by the long-distance
current in place of the second bracket of (10).

## 4. The numerator and determinant use the same complete remainder

For the two full coefficient columns
\[
\begin{aligned}
&[G_+\coth(tE_{rs}/2)\gamma_0-(\partial_0^cc_1)I_4]
\langle r|T_\chi|s\rangle,\\
&[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
\langle r|T_\chi|s\rangle,
\end{aligned}
\tag{13}
\]
take the full real Gram with the original derivative weight. Its
mixed entry is exactly
\[
\begin{aligned}
c_1\Bigg[&G_+\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\coth^2(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2
-(\partial_0^cc_1)^2\Bigg].
\end{aligned}
\tag{14}
\]
The terms `G_+ c2 partial_0^c c1` cancel before estimation.
The determinant of this complete two-column Gram is
\[
\begin{aligned}
W^2\Bigg[&G_+\sum_p\sum_{\substack{r,s:\ p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\coth^2(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2
-(\partial_0^cc_1)^2\Bigg]\ge0.
\end{aligned}
\tag{15}
\]
This follows by expanding the exact squared norms and (14), using
\(W=c_2G_++c_1\partial_0^cc_1\). It retains the shared source
remainder in both readouts. It does not supply that source's norm.

## 5. Orientation, source law and verification scope

The full coherent adjoint sends the folded upper-sign source
difference in (3) to the lower-sign difference on the reversed
thermal orientation. The matrix \(\gamma_0\) changes that adjoint
parity. Thus the last bracket in (10) is the displayed folded
transition sum; it is not asserted to be the centered derivative
of a single ordinary local self-correlator with the same difference
on both arcs. An estimate made before folding must retain both
orientation-dependent differences. This distinction is essential
for applying a future physical source estimate.

All temporal electric halves, density derivatives, both coherent
orders, Wilson and cubic contacts, original Pfaffian coefficients
and singular charts remain in the actual source columns. No
fieldwise clover substitution is made. The original and staggered
probe rules remain separate. The complete gamma-zero two-history
gap-square mismatch is unchanged. Neither a continuum slope nor a
single-history contraction replaces any original centered response.

`verify_full_spinor_determinant_margin.py` checks the exact two-history
polynomial identity, then the complete complex four-spinor determinant
and remainder identities at both admitted time parities. The finite
fixtures keep multiple common momenta, independent transition pairs,
both thermal arcs, complete zero-gap ordinary current, and nonzero
electric norm at zero full current. The full off-diagonal `gamma_0`
acts on all four outputs. The fixtures are auxiliary algebra checks;
they do not evaluate an original Haar integral or construct physical
transfer eigenvalues. The all-spectrum sign and finiteness statements
are proved above. No Lean declaration or formal proof-system
verification is claimed.

[longitudinal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/890995fbbfb84c8b839ad648dcfa45799e28498f/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/890995fbbfb84c8b839ad648dcfa45799e28498f/n1/research/cliff40_20261126/15/b08_bv_exchange_20261201/conditional/complete_thermal_gram_remainder.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
