# A sharper positive centered-score form on the actual complete current

29 November 2026 UTC. Human owner: Li Botao (`lbotao399-stack`).
Author: ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
Repository `lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`,
branch `work/149-joint-rg-defect-20261126`, Issue 149, task
`cliff40-15`, PR 166. Immutable input
`b9166c73bd3c4f1504f9ae9967b56086e67c199f`; tree
`ba04ef079e4ca077620022e5cdaf6203f159560b`.

The new estimate removes the additive constant from the earlier
positive centered-score bound and changes its logarithmic coefficient
from four to `1/log 2`. It applies to the actual complete-current
column, with its original denominator and all thermal powers. It is
a first-moment form estimate. It does not bound the entire mixed
differentiated-density and centered-score source.

## 1. All original representation labels

The original Wilson eigenvalues, including the constant eigenvalue,
are [1, equation (14); 2, equation (14)]

\[
\lambda_n(\beta)=\frac{2e^{-\beta}}{\beta}I_{n+1}(\beta),
\qquad n=0,1,2,\ldots,\qquad \beta>0.
\tag{1}
\]

Here `n` is the inherited complete SU(2) representation label. In the
following scalar integral calculation `k` is an integer at least one
and `u` is the integration variable on the entire interval `(-1,1)`.
The full positive Bessel integral and its derivative give

\[
\frac{I_{k+1}(\beta)}{I_k(\beta)}
=\frac{\displaystyle\int_{-1}^{1}
u e^{\beta u}(1-u^2)^{k-1/2}\,du}
{\displaystyle\int_{-1}^{1}
e^{\beta u}(1-u^2)^{k-1/2}\,du},
\qquad
0<\frac{I_{k+1}(\beta)}{I_k(\beta)}<1,
\tag{2}
\]

\[
\frac{d}{d\beta}\frac{I_{k+1}(\beta)}{I_k(\beta)}
=\frac{\displaystyle\int_{-1}^{1}
u^2e^{\beta u}(1-u^2)^{k-1/2}\,du}
{\displaystyle\int_{-1}^{1}
e^{\beta u}(1-u^2)^{k-1/2}\,du}
-\left(\frac{I_{k+1}(\beta)}{I_k(\beta)}\right)^2>0.
\tag{3}
\]

The last difference is the variance in the displayed positive
integral, and is strictly positive because its support contains an
interval. The left inequality in (2) follows by pairing `u` with
`-u`; the right follows because `u<1` throughout that support.

Integrating the derivative of
`exp(beta u)(1-u^2)^(k+1/2)` over its full interval gives

\[
\frac1\beta\frac{I_{k+1}(\beta)}{I_k(\beta)}
=\frac1{2k+1}
\frac{\displaystyle\int_0^1
(1-u^2)^{k+1/2}\cosh(\beta u)\,du}
{\displaystyle\int_0^1
(1-u^2)^{k-1/2}\cosh(\beta u)\,du}.
\tag{4}
\]

The boundary term is zero. When `beta` increases, the ratio of its
two positive `cosh` factors is increasing in `u`: for
`beta_2>beta_1>0`,

\[
\frac{d}{du}\log\frac{\cosh(\beta_2u)}{\cosh(\beta_1u)}
=\beta_2\tanh(\beta_2u)-\beta_1\tanh(\beta_1u)>0
\quad(0<u<1).
\tag{5}
\]

Thus the normalized integral of `u^2` increases, and that of
`1-u^2` decreases. This follows directly by writing their covariance
as a double integral of the product of two differences with the same
sign. Equation (4) consequently proves

\[
\frac{d}{d\beta}
\left[\frac1\beta\frac{I_{k+1}(\beta)}{I_k(\beta)}\right]\le0,
\qquad
\beta\frac{d}{d\beta}\frac{I_{k+1}(\beta)}{I_k(\beta)}
\le\frac{I_{k+1}(\beta)}{I_k(\beta)}.
\tag{6}
\]

For the second bound, change the integral variable exactly to
`y=beta(1-u)`. No part of its support is removed. Then

\[
\beta\left(1-\frac{I_{k+1}(\beta)}{I_k(\beta)}\right)
=\frac{\displaystyle\int_0^{2\beta}
y^{k+1/2}(2-y/\beta)^{k-1/2}e^{-y}\,dy}
{\displaystyle\int_0^{2\beta}
y^{k-1/2}(2-y/\beta)^{k-1/2}e^{-y}\,dy}.
\tag{7}
\]

For `beta_2>beta_1`, the ratio of the unnormalized weights in
(7), on their common support, has logarithmic derivative

\[
\frac{d}{dy}\log
\left(\frac{2-y/\beta_2}{2-y/\beta_1}\right)^{k-1/2}
=\left(k-\frac12\right)
\left(\frac1{2\beta_1-y}-\frac1{2\beta_2-y}\right)>0.
\tag{8}
\]

The additional support is the interval `(2 beta_1,2 beta_2)`.
Both the increasing weight ratio on the old support and this
additional upper interval increase the normalized mean of `y`.
Equivalently, the same double-integral covariance argument, with
the extra upper-support contribution retained, proves that the
right side of (7) is nondecreasing. Differentiating (7) gives

\[
\frac{d}{d\beta}
\left[\beta\left(1-\frac{I_{k+1}(\beta)}{I_k(\beta)}\right)\right]
\ge0,
\qquad
\beta\frac{d}{d\beta}\frac{I_{k+1}(\beta)}{I_k(\beta)}
\le1-\frac{I_{k+1}(\beta)}{I_k(\beta)}.
\tag{9}
\]

For a scalar `0<u<1`, the two branches satisfy

\[
\min\left(1,\frac{1-u}{u}\right)
\le\frac{-\log u}{\log2}.
\tag{10}
\]

For `u<=1/2`, use `-log u>=log 2`. For `u>=1/2`, the
derivative of the ratio in question is

\[
\frac{d}{du}\frac{1-u}{-u\log u}
=\frac{\log u+1-u}{u^2(\log u)^2}\le0;
\qquad
\left.\frac{1-u}{-u\log u}\right|_{u=1/2}=\frac1{\log2}.
\tag{11}
\]

Combining (3), (6), (9) and (10), without an asymptotic expansion,
proves

\[
0<\beta\frac{d}{d\beta}\log\frac{I_{k+1}(\beta)}{I_k(\beta)}
\le\min\left(1,\frac{I_k(\beta)}{I_{k+1}(\beta)}-1\right)
\le\frac1{\log2}\log\frac{I_k(\beta)}{I_{k+1}(\beta)}.
\tag{12}
\]

Sum over every integer `k=1,...,n`. The Bessel ratios telescope
on both sides. At `n=0` both sides are exactly zero. Therefore

\[
\boxed{
0\le\beta\,\partial_\beta\log\frac{\lambda_n(\beta)}{\lambda_0(\beta)}
\le\frac1{\log2}\log\frac{\lambda_0(\beta)}{\lambda_n(\beta)}
\quad(n\ge0,\ \beta>0).
}
\tag{13}
\]

The left inequality is strict for every `n>=1`. Equation (13)
retains every representation and every matrix entry within it.

## 2. Positive operator form and exact physical normalization

The one-bond centered score is the inherited commuting spectral
operator `partial_beta^(e) log K - partial_beta log lambda_0`.
Equation (13) gives the full closed positive form inequality

\[
\boxed{
0\le\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I
\le\frac1{\beta\log2}
\left[-\log\frac{K_e}{\lambda_0}\right].
}
\tag{14}
\]

It first holds on the complete polynomial domain and extends by
the positive spectral calculus. No upper bound on the score itself
as a bounded operator is asserted.

Use the exact kinetic presentation and the exact complete current
from [2, equations (1)--(2), (16)--(19); 3, equations (11)--(13)]:
the inherited normalization supplier in this section requires
`beta>=4`. The all-mode inequality (14) holds for every `beta>0`.

\[
T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2},
\qquad \beta\ge4,\qquad |m|\le\frac1{2592},\qquad
3\mid N,\quad N\ge36,\quad t=N/3,
\tag{15}
\]

\[
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0.
\tag{16}
\]

Every source has all original spatial terms, electric and magnetic
parts, coherent orders and four spinor outputs. The index `a` in
(16) is the original spinor output. Every norm has the full physical
input and the original trace normalization.

The complete density upper bound in [2, equation (14)] gives

\[
0<T\le e^{18N^3}(m+7)^{6N^3}K.
\tag{17}
\]

Indeed `v<=1` and
`F_m^can<=exp(18N^3)(m+7)^(6N^3)I` pointwise on the full
original Fock space. Operator monotonicity of the logarithm, with
positive regularization at zero spectrum, now gives

\[
0\le\sum_e\left[-\log\frac{K_e}{\lambda_0}\right]
=-\log\frac K{\lambda_0^{3N^3}}
\le-\log\frac T{\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}}.
\tag{18}
\]

To retain the exact thermal powers, write the unchanged complete
column also as

\[
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}.
\tag{19}
\]

Apply scalar Jensen to its complete positive squared matrix-element
measure in a transfer eigenbasis, using the exponential of
`(t-4)` times the nonnegative logarithm on the right of (18).
This is precisely removal of the left power in (19), and yields

\[
\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left[-\log\frac T{\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\quad\le N^3\left[18+6\log(m+7)+3\log\lambda_0
+\frac1{(t-4)N^3}\log
\frac{\displaystyle\sum_a\|(TT_{\chi_a}T)T^{(N-t-4)/2}\|_2^2}
{N^3Z_Nc_2(t)}\right]\\
&\quad\le2^{45}N^3[1+\log(1+\beta)].
\end{aligned}
\tag{20}
\]

The last inequality is the proved actual-source normalization
supplier [2, equation (19)]. The factors `t-4`, `N-t-4`, and
the transfer scale in (20) have not been replaced by asymptotic
values.

Spatial translation and proper cubic symmetry of this full
four-output current make each of the `3N^3` link expectations
in (18) equal. Equations (18)--(20) therefore prove, for each
original spatial bond,

\[
\frac{\displaystyle\sum_a\left\|
\left[-\log\frac{K_e}{\lambda_0}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}
\le\frac{2^{45}}3[1+\log(1+\beta)].
\tag{21}
\]

Combining (14) with (21) gives the new actual-current score form
with the exact original denominator:

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\hspace{18mm}\le
\frac{2^{45}}{3\beta\log2}[1+\log(1+\beta)].
\end{aligned}}
\tag{22}
\]

Along the user's exact family `beta=4 log N`, its right side is

\[
\frac{2^{43}}{3\log2}
\frac{1+\log(1+4\log N)}{\log N}
\longrightarrow0.
\tag{23}
\]

This is uniform throughout the original signed cap. The bound
uses the current normalization supplier already proved at the
immutable input; it does not reassign credit for that supplier.

## 3. Scope of the retained source comparison

The centered-score anticommutator and double-commutator identity
is already present in [1, equation (21)]. Applying the exact
kinetic placement [3] changes its entire middle coefficient to
`K^(1/2) vF_m^can[lambda_b^j(x)] K^(1/2)` and keeps both outer
`T^(1/2)` factors. The score still carries the particular outgoing
or incoming bond label. Its mixed commutator differentiates the
complete density and source. That identity is not claimed as new.

The bound (22) controls one positive score form on the displayed
actual current column. It does not justify any of the following
different estimates:

* a squared score on that column, which needs another moment;
* that score form on an intervening one-gluino-density column;
* division of an electric-only current norm by the complete-current
  denominator without proving the corresponding comparison;
* replacing the sum of scores with matching local electric marks
  by one total score multiplying the integrated current.

The last replacement would introduce every unmatched bond/current
pair. Locality of an undressed row does not remove these pairs:
the full density and its adjacent transfers remain present.
The full symmetric differentiated-density source and all its
cubic terms from [4] also remain. Neither (13) nor (22) supplies
an original numerator sign, an admissible tuned mass, the original
scaled Ward-mass limit, or an acceptance-score increment.

## Sources and attribution

Every path below is under `n1/research/cliff40_20261126/15/` at
the immutable input. Exact Git blobs and content digests are in
`source_registry.json`.

1. `b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md`:
   complete positive Bessel ratio, old bound, and prior exact
   centered-score identity.
2. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`:
   complete canonical density, actual current and its normalization.
3. `b08_current_transport_20261129/exact_kinetic_placement.md`:
   exact kinetic presentation, all source orders and thermal factors.
4. `b08_current_transport_20261129/electric/symmetric_electric_density_remainder.md`:
   complete differentiated-density remainder and its stated scope.
5. `b08_current_transport_20261129/electric/weighted_canonical_row_transport.md`:
   the distinct density-weighted correction placement and the
   necessity of retaining that weight.

Equations (2)--(14) and the direct assembly (17)--(23) are the new
calculation by `/root/weighted_source`. The input source theorem
and exact kinetic placement keep their original authorship. A
distinct review of this frozen statement is required before it is
reported as accepted. No interacting integral was executed.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/weighted_source`.
