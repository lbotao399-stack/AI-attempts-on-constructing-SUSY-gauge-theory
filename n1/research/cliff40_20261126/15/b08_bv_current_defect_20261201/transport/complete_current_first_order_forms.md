# Gauge-dependent first-order forms in the complete current norm

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Calculation: ChatGPT, GPT-6 Astra Pro, `/root`.
Issue 149, cliff40-15, original Wilson–Majorana B08.3, PR239.
Input: `38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`.

The result below extends the inherited complete-current logarithmic
energy estimate to a signed first-order Haar form with coefficients
that depend on the differentiated link. All four current outputs and
the complete original current divisor remain. The statement concerns
the kinetic presentation and an explicitly ordered quadratic form;
identification of the complete physical Ward insertion with that form
is still required. Neither endpoint criterion is declared complete.

## 1. The exact inherited energy and the first-order domain

Keep the original family and source normalization:

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le\frac1{2592},\quad \beta_N=4\log N,\quad
g_N^2=\frac1{\log N},
\]
\[
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}
 T^{(N-t-2)/2}\right\|_2^2=N^3Z_Nc_2(t).
\tag{1}
\]

The kinetic presentation and the entire transformed current in (1)
are the ones in the [complete-current energy theorem][energy]. Its
equations (4) and (7), in its original normalization, give

\[
\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
 \left[-\log\frac{K_e}{\lambda_0}\right]^{1/2}
 T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
 {N^3Z_Nc_2(t)}
 \le2414+\frac{2093}{30}\log\beta,\\
&h_n=-\log\frac{\lambda_n}{\lambda_0}
 \ge\frac{n(n+1)}{2(\beta+n)},\qquad
 \lambda_n=\frac{2e^{-\beta}}\beta I_{n+1}(\beta),\qquad n\ge0.
\end{aligned}
\tag{2}
\]

Here `e` is one original spatial bond, `a` is the original spinor
output, and `n` is the complete SU(2) representation degree used in
that input. The exact input blob is
`3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7`.

Let \(X_j\), \(j=1,2,3\), be the original skew Haar derivatives on
that bond, with generator \(-i\sigma_j/2\). Either left derivatives
or right derivatives may be used throughout. Their complete Casimir
identity is

\[
-4\sum_{j=1}^3X_j^2=n(n+2)I
\tag{3}
\]

on the entire degree-\(n\) space. Thus
\((1-4\sum_jX_j^2)^{1/2}\) has eigenvalue \(n+1\).
No square-integrable second derivative of the physical column is
assumed below. Its needed domain is the quadratic-form domain of
this positive square-root operator.

The first inequality in (2) proves that domain inclusion directly.
Solving its scalar quadratic inequality gives, at every degree,

\[
n+1\le h_n+\frac12+
 \sqrt{h_n^2+(2\beta-1)h_n+\frac14}.
\tag{4}
\]

For \(h\ge0\), \(\beta\ge1\), the right side is increasing, and
the second derivative of its square-root term is exactly

\[
-\frac{\beta(\beta-1)}{
 [h^2+(2\beta-1)h+1/4]^{3/2}}\le0.
\tag{5}
\]

Apply the concave Jensen inequality to the complete positive
Hilbert–Schmidt spectral measure in (1), summed over all original
outputs. Equations (2)–(5) give

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
 (1-4\sum_jX_j^2)^{1/4}
 T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
 {N^3Z_Nc_2(t)}\\
&\quad\le2414+\frac{2093}{30}\log\beta+\frac12\\
&\qquad+\sqrt{
 \left(2414+\frac{2093}{30}\log\beta\right)^2
 +(2\beta-1)\left(2414+\frac{2093}{30}\log\beta\right)
 +\frac14}.
\end{aligned}}
\tag{6}
\]

The spectral measure here contains every representation degree.
Equation (6) is an inequality for the full actual current, not a
bound for a normalized conditional link density.

## 2. Link-dependent coefficients and their derivative cost

For this form calculation, `Q` denotes one complete column with any
coefficient Hilbert space; direct sums include all four physical
columns in (1). Let \(H_j\) be bounded multiplication operators on
that space, allowed to depend on this link and every other original
link. The essential supremum of an operator norm over those links
is denoted by \(\|\cdot\|_\infty\). No physical source is replaced
by \(H_j\). These are only coefficients of the ordered form below.

For every bounded differentiable multiplier \(H_j\), the product
rule and the triangle inequality in the direct sum of the function
and its three derivatives give

\[
\begin{aligned}
\left\|(1-4\sum_kX_k^2)^{1/2}H_jQ\right\|
&\le\|H_j\|_\infty
 \left\|(1-4\sum_kX_k^2)^{1/2}Q\right\|\\
&\quad+2\left(\sum_k\|X_kH_j\|_\infty^2\right)^{1/2}\|Q\|\\
&\le\left[\|H_j\|_\infty+
 2\left(\sum_k\|X_kH_j\|_\infty^2\right)^{1/2}\right]
 \left\|(1-4\sum_kX_k^2)^{1/2}Q\right\|.
\end{aligned}
\tag{7}
\]

Interpolation between the ordinary Hilbert norm and the norm in (7)
gives the following positive quadratic-form inequality:

\[
\boxed{\begin{aligned}
H_j^\dagger(1-4\sum_kX_k^2)^{1/2}H_j
&\le\|H_j\|_\infty
 \left[\|H_j\|_\infty+
 2\left(\sum_k\|X_kH_j\|_\infty^2\right)^{1/2}\right]
 (1-4\sum_kX_k^2)^{1/2}.
\end{aligned}}
\tag{8}
\]

For completeness, apply the three-lines inequality to
\((1-4\sum_kX_k^2)^{z/2}H_j
(1-4\sum_kX_k^2)^{-z/2}\), \(0\le\operatorname{Re}z\le1\).
On the left edge its norm is at most \(\|H_j\|_\infty\).
On the right edge (7) gives the second bracket in (8).
At \(z=1/2\) the squared norm gives (8).
One may first use smooth complete columns and the usual bounded
analytic regularization of these positive powers; closure gives the
stated full form domain. The same proof applies to \(H_j^\dagger\),
because \(X_k(H_j^\dagger)=(X_kH_j)^\dagger\).

The complete Casimir commutes with each of the three derivatives.
Consequently, as a form on that domain,

\[
\begin{aligned}
\sum_j\left\|
 (1-4\sum_kX_k^2)^{-1/4}(-iX_j)Q\right\|^2
&=\frac14\left\langle Q,
 \left[(1-4\sum_kX_k^2)^{1/2}
 -(1-4\sum_kX_k^2)^{-1/2}\right]Q\right\rangle\\
&\le\frac14\left\|
 (1-4\sum_kX_k^2)^{1/4}Q\right\|^2.
\end{aligned}
\tag{9}
\]

Use (8) for \(H_j^\dagger\), then apply Cauchy to the sum over all
three derivatives and every coefficient output in

\[
\sum_j\langle Q,H_j(-iX_j)Q\rangle
=\sum_j\left\langle
 (1-4\sum_kX_k^2)^{1/4}H_j^\dagger Q,
 (1-4\sum_kX_k^2)^{-1/4}(-iX_j)Q\right\rangle.
\tag{10}
\]

This proves the exact signed form bound

\[
\boxed{\begin{aligned}
\left|\sum_j\langle Q,H_j(-iX_j)Q\rangle\right|
&\le\frac12\left\{\sum_j\|H_j\|_\infty
 \left[\|H_j\|_\infty+
 2\left(\sum_k\|X_kH_j\|_\infty^2\right)^{1/2}\right]
 \right\}^{1/2}\\
&\hspace{8mm}\cdot
 \left\|(1-4\sum_kX_k^2)^{1/4}Q\right\|^2.
\end{aligned}}
\tag{11}
\]

The pairing on the left is defined by (10) and continuous extension
from smooth complete columns when the ordinary vector \(X_jQ\)
does not exist in the original Hilbert norm. Equations (8)–(10)
prove independence of that extension. No bound for
\(\sum_j\|X_jQ\|^2\) is asserted.

## 3. Actual-current specialization and its exact scope

Take the direct sum of precisely the original columns in (1) for
`Q` in (11). One half times the square root of the coefficient factor
in braces in (11), times

\[
\boxed{\begin{aligned}
\frac1\beta\Bigg[2414+\frac{2093}{30}\log\beta+\frac12
&+\sqrt{
 \left(2414+\frac{2093}{30}\log\beta\right)^2
 +(2\beta-1)\left(2414+\frac{2093}{30}\log\beta\right)
 +\frac14}\Bigg]
\end{aligned}}
\tag{12}
\]

bounds the absolute value of the complete ordered first-derivative
form divided by \(\beta N^3Z_Nc_2(t)\).
When the three coefficient norms and their displayed derivatives
have a uniform bound across the original cutoff family, (12)
tends to zero at \(\beta_N=4\log N\).
Indeed \((2414+(2093/30)\log\beta)/\beta\to0\), and the
quantity under the square root in (12), divided by \(\beta^2\),
also tends to zero. This is a full-current relative form estimate
with gauge-dependent coefficients.

An arbitrary physical marked source cannot be substituted for this
ordered form. In the original hopping presentation the scalar
transfer factor is \((2\kappa)^{-6N^3}\) and its two-step marked
source factor is \((2\kappa)^{-12N^3}\). The inherited current in
(1) includes their complete transformation and both thermal arcs.
The polar unitary need not commute with a bare multiplier or Haar
derivative. Applying (11) to a physical Ward insertion still requires
an equality in this same presentation, its actual ordered columns,
controlled coefficient derivatives, and the exact spatial sums.

In particular the full insertion \(\Phi\) in the inside-clover
recurrence is not identified here with a finite sum of the forms
(10) on the same `Q`. A pair involving an elementary gluino source
or only an electric source needs its own relative source comparison.
No inverse clover, selected spinor output, altered current divisor,
or restriction of the admitted cutoffs is used to supply that step.
Neither the finite endpoint signs nor the sign for every sufficiently
large original cutoff follows from (11) alone.

## 4. Exact independent algebra checks

`verify_complete_current_first_order_forms.py` checks two primary
groups, with exact rational and Gaussian-rational arithmetic:

1. The scalar quadratic bound, its exact concavity derivative, the
   three complete Haar Casimir identities, and the constants in (6).
2. The complete degree-at-most-two polynomial function space on the
   unit three-sphere with all four spinor outputs, three noncommuting
   link-dependent unitary coefficients, the full multiplication
   energy matrices, and the inverse-energy derivative identity (9).

These finite algebra fixtures verify identities and form constants;
they do not replace the physical gauge integral. Every homogeneous
harmonic term in each fixture is retained. Exact Haar integration
uses all four quaternion coordinates. Multiplication is evaluated
in its entire degree-at-most-three target space. The countercheck
with all four constant columns proves that omitting the coefficient
derivative cost from (8) gives a false inequality: its two sides
have traces eight and four respectively.

[energy]: ../../b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md
