# Exact relative control of the complete numerator and determinant coefficients

1 December 2026. Human operator: Li Botao. Calculation: ChatGPT,
GPT-6 Astra Pro, `/root/mass_topology`. Scientific input:
`a0d2b249f0bc2a78b6a6118509a11c04936bf430`; the separate positive-mass
source-plane input is PR207 at
`375d6163f41b28920b69e719b300b5aaa38eb3a5`. Issue 149, task
`cliff40-15`, original Wilson–Majorana B08.3.
The numerator-reference and threshold comparison was sharpened by
`/root/relative_source`. Independent whole-calculation review is separate.

The complete two-column Gram has a rank-one thermal correction. Its
optimal relative matrix bound is exponentially small at the original
positive endpoint. The same estimate compares the complete numerator
reference and both determinant references with their full-current
expressions. These are coefficient and reference estimates. The
physical signed source remainder remains present, and no endpoint
sign, admissible mass sequence, or new completion credit follows from
the estimates alone. The reviewed lane remains `1011/25`.

## 1. Original quantities and the midpoint excess

Keep the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad g_N^2=1/\log N,\quad\beta_N=4\log N.
\tag{1}
\]

The inherited current readouts are evaluated at time \(t\), unless a
time argument is written. The existing symbols have their original
meanings:

\[
G_+=-\partial_0^c c_2>0,\qquad
W=c_2G_++c_1\partial_0^cc_1>0,\qquad
T_\chi=T_{\chi^E}+T_{\chi^B}.
\tag{2}
\]

For the inherited transfer eigenvalues, \(E_{rs}=\log(\lambda_r/
\lambda_s)>0\) when \(\lambda_r>\lambda_s\). Every sum below
contains all common spatial momenta, all degeneracies, and the full
four-spinor matrix element. The two independent histories in products
of sums remain independent. Both original temporal arcs are included
in every hyperbolic factor. The ordinary midpoint current includes
all ordered equal-eigenvalue pairs.

The [complete midpoint theorem][midpoint] gives the exact identity
and strict bound

\[
\begin{aligned}
0<&\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\bigl[\coth^2(tE_{rs}/2)-1\bigr]
\|\langle r|T_\chi|s\rangle\|^2\\
={}&\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2
<\frac2t c_2(\lfloor N/2\rfloor).
\end{aligned}
\tag{3}
\]

The strict scalar inequality is
\(\sinh E/\sinh(tE/2)<2/t\), since \(t/2>1\).
For odd \(N\), the ordinary midpoint weight contains
\(\cosh(E/2)\ge1\); for even \(N\), it contains \(1\).
The equal-gap ordinary current is retained on the right of (3).
Thus (3) does not replace the original thermal trace by its larger
arc or omit an ordinary-current term.

## 2. Exact complete Gram and a matrix proof without inversion

The numerator coefficient is the entire spinor
\((G_+\coth(tE_{rs}/2)\gamma_0-\partial_0^cc_1)
\langle r|T_\chi|s\rangle\), from equation (10) of the
[inherited numerator margin][numerator]. The determinant coefficient
is the entire spinor
\([c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
\langle r|T_\chi|s\rangle\), from equations (10), (14), and (15)
of the [inherited determinant margin][determinant].
Their complete real Gram is

\[
\begin{aligned}
&\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)\\
&\quad\times\begin{pmatrix}
\|[G_+\coth(tE_{rs}/2)\gamma_0-\partial_0^cc_1]
\langle r|T_\chi|s\rangle\|^2
&\operatorname{Re}\!\left\{
\langle r|T_\chi|s\rangle^\dagger
[G_+\coth(tE_{rs}/2)\gamma_0-\partial_0^cc_1]
[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
\langle r|T_\chi|s\rangle\right\}\\
\operatorname{Re}\!\left\{
\langle r|T_\chi|s\rangle^\dagger
[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
[G_+\coth(tE_{rs}/2)\gamma_0-\partial_0^cc_1]
\langle r|T_\chi|s\rangle\right\}
&\|[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
\langle r|T_\chi|s\rangle\|^2
\end{pmatrix}\\
={}&\begin{pmatrix}
G_+[G_+^2-(\partial_0^cc_1)^2]
&c_1[G_+^2-(\partial_0^cc_1)^2]\\
c_1[G_+^2-(\partial_0^cc_1)^2]
&G_+(c_2^2+c_1^2)+2c_1c_2\partial_0^cc_1
\end{pmatrix}\\
&+\left[
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2\right]
\begin{pmatrix}G_+^2&G_+c_1\\G_+c_1&c_1^2\end{pmatrix}.
\end{aligned}
\tag{4}
\]

This follows by multiplying the full coefficient matrices, using
\(\gamma_0^\dagger=\gamma_0\), \(\gamma_0^2=I_4\), and inserting
the two complete derivative formulas, equation (3) of
[the numerator margin][numerator]. The off-diagonal cancellation is
\(-G_+c_2\partial_0^cc_1+G_+c_2\partial_0^cc_1=0\).
No absolute value is applied before that cancellation.

Assume now \(G_+>|\partial_0^cc_1|\). The explicit matrix

\[
\begin{pmatrix}
G_+[G_+^2-(\partial_0^cc_1)^2]
&c_1[G_+^2-(\partial_0^cc_1)^2]\\
c_1[G_+^2-(\partial_0^cc_1)^2]
&G_+(c_2^2+c_1^2)+2c_1c_2\partial_0^cc_1
\end{pmatrix}
\tag{5}
\]

is positive definite: its first diagonal entry is positive and its
determinant is
\([G_+^2-(\partial_0^cc_1)^2]W^2>0\).
The following exact identity proves the needed upper comparison
without a matrix inverse:

\[
\begin{aligned}
&\frac{G_+}{G_+^2-(\partial_0^cc_1)^2}
\begin{pmatrix}
G_+[G_+^2-(\partial_0^cc_1)^2]
&c_1[G_+^2-(\partial_0^cc_1)^2]\\
c_1[G_+^2-(\partial_0^cc_1)^2]
&G_+(c_2^2+c_1^2)+2c_1c_2\partial_0^cc_1
\end{pmatrix}
-\begin{pmatrix}G_+^2&G_+c_1\\G_+c_1&c_1^2\end{pmatrix}\\
&\hspace{35pt}=
\begin{pmatrix}0&0\\0&\dfrac{W^2}{G_+^2-(\partial_0^cc_1)^2}\end{pmatrix}.
\end{aligned}
\tag{6}
\]

In the order in which one Hermitian matrix is below another exactly
when their difference is positive semidefinite, (4) is therefore
bounded below by (5) and bounded above by (5) multiplied by

\[
1+\frac{G_+}{G_+^2-(\partial_0^cc_1)^2}
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2.
\tag{7}
\]

For the upper comparison, subtract (4) from (7) times (5) and apply
(6): the result is the full excess sum in (3) times the diagonal
matrix on the right of (6). The upper factor is optimal. The first
diagonal entries in this upper comparison are exactly equal; reducing
the scalar factor gives a negative first diagonal entry in their
difference. This is an identity of the two complete coefficient
columns, with no restriction on a physical spinor.

Replacing the full excess in (7) by (3) gives the explicit bound

\[
1+\frac{2G_+c_2(\lfloor N/2\rfloor)}
{t[G_+^2-(\partial_0^cc_1)^2]}.
\tag{8}
\]

At \(m=1/2592\), the [positive-endpoint theorem][frequency] gives
\(G_+>|\partial_0^cc_1|\) eventually on the original running
family. The [midpoint theorem][midpoint] then proves

\[
\limsup_{\substack{N\to\infty\\3\mid N}}
\left[
\frac{G_+}{G_+^2-(\partial_0^cc_1)^2}
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2
\right]^{1/N}
\le\left(\frac{2592}{2593}\right)^{1/6}.
\tag{9}
\]

No strict-slope assertion is needed for the finite prefix or for
other masses. Equation (4) itself remains valid there without (5)
being positive definite.

## 3. Exact residual thresholds and their relative factors

The conservative sufficient threshold for the full squared residual
in equation (12) of [the inherited numerator margin][numerator],
using the exact coefficient norm rather than its earlier thermal
upper bound, is

\[
\begin{aligned}
&\frac{[G_+^2-(\partial_0^cc_1)^2]^2}
{G_+\left\{G_+^2-(\partial_0^cc_1)^2+
G_+\displaystyle\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2\right\}}\\
&\quad=
\frac{G_+^2-(\partial_0^cc_1)^2}{G_+}
\left[1+\frac{G_+}{G_+^2-(\partial_0^cc_1)^2}
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2\right]^{-1}.
\end{aligned}
\tag{10}
\]

Specifically, if \(G_+>|\partial_0^cc_1|\) and the entire sum

\[
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\left\|\langle r|T_{\chi^E}-T_{\chi^B}|s\rangle
-\gamma_0\langle r|T_\chi|s\rangle\right\|^2
\tag{11}
\]

is strictly below (10), the original numerator satisfies \(P>0\).
This is a conditional statement about the same original source and
mass. Equation (3) places (10) strictly between

\[
\frac{G_+^2-(\partial_0^cc_1)^2}{G_+}
\left[1+\frac{2G_+c_2(\lfloor N/2\rfloor)}
{t[G_+^2-(\partial_0^cc_1)^2]}\right]^{-1}
\quad\text{and}\quad
\frac{G_+^2-(\partial_0^cc_1)^2}{G_+}.
\tag{12}
\]

The reciprocal factor in (10) is exact. There is also a two-sided
comparison when the full positive numerator reference is retained.
The first-coth-moment and gamma-zero deviation estimates of the
[midpoint theorem][midpoint] imply

\[
\begin{aligned}
0<&G_+\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2\\
&-(\partial_0^cc_1)
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle
-[G_+^2-(\partial_0^cc_1)^2]\\
<&G_+\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2.
\end{aligned}
\tag{13}
\]

For completeness, subtract the full-current expression in (13) from
the full positive reference. The result is \(G_+\) times the
first-coth-moment excess, plus \(\partial_0^cc_1\) times the
gamma-zero deviation. The latter has absolute value at most the
first-coth-moment excess. Hence the difference is strictly positive
when \(G_+>|\partial_0^cc_1|\). Its upper bound is
\(G_++|\partial_0^cc_1|<2G_+\) times that excess, and twice that
excess is strictly less than the complete excess sum in (3).
This proves both strict signs in (13).

Square the complete positive reference in the first two lines of
(13) and divide by the first diagonal entry of (4). This is the
exact sufficient residual threshold when that reference, rather
than its lower bound, is used. Upon division by
\([G_+^2-(\partial_0^cc_1)^2]/G_+\), the threshold lies strictly
between

\[
\left[1+\frac{G_+}{G_+^2-(\partial_0^cc_1)^2}
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2\right]^{-1}
\tag{14}
\]

and

\[
1+\frac{G_+}{G_+^2-(\partial_0^cc_1)^2}
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2.
\tag{15}
\]

Equations (10), (14), and (15) have the exact coefficient norm in
their denominators. The universal matrix factor (7) is sharp; no
claim of separate physical attainment of both strict bounds (14)
and (15) is made. The normalized threshold (10) and the normalized
threshold using the complete reference both differ from one by an
absolute amount bounded by (15) minus one. At \(m=1/2592\), their
absolute differences therefore have upper \(N\)-th-root limit at
most \((2592/2593)^{1/6}\), by (9). This does not estimate (11).

## 4. Both complete determinant references

For each of the two synchronized sign choices, the first term in
equation (4) of [the inherited determinant margin][determinant]
satisfies the exact identity

\[
\begin{aligned}
&\frac12\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger
[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
(I_4\pm\gamma_0)\langle r|T_\chi|s\rangle\\
&\qquad-\frac12(c_2\pm c_1)(G_+\pm\partial_0^cc_1)\\
={}&\pm\frac{c_2}{2}\left[
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle-\partial_0^cc_1\right]\\
&\quad\pm\frac{c_1}{2}\left[
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\cosh(tE_{rs}/2)
\|\langle r|T_\chi|s\rangle\|^2-G_+\right].
\end{aligned}
\tag{16}
\]

The factors \(I_4\pm\gamma_0\) in (16) are the exact algebraic
reference factors already present in the inherited identity. They
do not change the source, the full coefficient columns, or either
remainder. Each factor acts in the full four-spinor contraction.

The gamma-zero deviation bound, the strict first-moment bound, and
\(|c_1|\le c_2\) imply that the absolute value of (16) is strictly
less than

\[
\frac{c_2}{2}
\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\frac{\sinh E_{rs}}{\sinh(tE_{rs}/2)}
\|\langle r|T_\chi|s\rangle\|^2
<\frac{c_2c_2(\lfloor N/2\rfloor)}{t}.
\tag{17}
\]

Indeed, its absolute value is at most
\((c_2+|c_1|)/2\) times the first-coth-moment excess, and twice that
excess is strictly less than (3). This proves (17) for both signs,
including possible zero differences in (16).

At \(m=1/2592\), the [positive-endpoint theorem][frequency] gives
strict positivity of \(c_2\pm c_1\) and
\(G_+\pm\partial_0^cc_1\) eventually. Each factor has
\(N\)-th-root limit \((2592/2593)^{1/3}\). The midpoint theorem
and (17) therefore give, for both sign choices,

\[
\begin{aligned}
\limsup_{\substack{N\to\infty\\3\mid N}}
\left|\vphantom{\frac{\sum_p}{(c_2)}}
\frac{
\displaystyle\sum_p\sum_{\substack{r,s:\p_r=p_s=p\\\lambda_r>\lambda_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh E_{rs}\sinh(tE_{rs}/2)
\langle r|T_\chi|s\rangle^\dagger
[c_2I_4+c_1\coth(tE_{rs}/2)\gamma_0]
(I_4\pm\gamma_0)\langle r|T_\chi|s\rangle}
{(c_2\pm c_1)(G_+\pm\partial_0^cc_1)}-1
\right|^{1/N}
\le\left(\frac{2592}{2593}\right)^{1/6}.
\end{aligned}
\tag{18}
\]

For this rate, the absolute error in (17) has upper root
\((2592/2593)^{5/6}\), while the denominator in (18) has root
\((2592/2593)^{2/3}\). The difference is the exponent \(1/6\).
All estimates use \(N\)-th roots of nonnegative quantities, so
zero errors need no logarithm convention.

## 5. Source remainder and exact verification scope

Equations (4)–(18) preserve every electric and magnetic term. The
original mixed rows, temporal electric halves, coherent orders,
density derivatives, Wilson and cubic contacts, Pfaffian
coefficients, and singular charts are unchanged. The upper-sign
residual in (11) remains paired with its lower-sign counterpart on
the reversed coherent orientation, as in section 5 of the inherited
determinant margin. It is not replaced by an ordinary self-correlator
with one orientation-independent source difference.

The complete midpoint theorem separately controls thermal errors in
the original mixed rows and their two-product numerator and
determinant contractions. Even when these errors are small relative
to the complete current, an estimate for the full signed source
alignment is still required. In particular, no inequality placing
the physical residual (11) below (10) has been proved here.

`verify_complete_joint_gram_midpoint_control.py` has two declared
primary exact check groups. The first proves the polynomial
rank-one identity, the determinant of (5), the no-inverse identity
(6), the optimal upper factor, the exact reciprocal threshold, and
the factorized two-sided threshold algebra. The second constructs
finite rational spectra and complete complex four-spinor arrays at
\(N=36,39,42,45\). It checks the raw contractions against (3)–(18)'s
finite identities and inequalities, both determinant signs, both
thermal arcs, ordered equal-gap current, different common momenta,
and the complete independent-history products. It keeps a nonzero
electric row at zero full current in the residual norm. Negative
controls detect deletion of the reverse arc, ordered equal-gap
current, independent off-diagonal histories, and the signed cross
term; decreasing the optimal matrix factor violates its first
diagonal inequality. An auxiliary full-spinor residual saturates
the Cauchy–Schwarz threshold and changes sign when enlarged, which
checks that coefficient control alone supplies no source margin.

These arrays are algebraic fixtures. They are not a physical Haar
integral, a calculation of interacting transfer eigenvalues, or a
mass-selection construction. They verify finite algebra; the
all-spectrum and limiting assertions use the proofs and pinned
inputs stated above. No formal proof-assistant verification is
claimed. The finite fixture groups receive no completion credit.

[numerator]: ../../b08_bv_current_bridge_20261201/signed/full_spinor_endpoint_margin.md
[determinant]: ../../b08_bv_current_bridge_20261201/signed/full_spinor_determinant_margin.md
[midpoint]: ../thermal/complete_midpoint_thermal_control.md
[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
