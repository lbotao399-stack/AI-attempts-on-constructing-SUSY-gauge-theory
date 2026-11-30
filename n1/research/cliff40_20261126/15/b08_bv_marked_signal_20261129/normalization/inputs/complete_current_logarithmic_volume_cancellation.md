# Exact spatial-volume cancellation in the actual complete-current kinetic bound

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/full_differential_4050`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Exact input commit `a539cdbd386742764ec36ba1e963eb8bededdca7`,
tree `b35ef6f10718326a06236506beaf14146032525e`.
This is a new actual-source inequality. It is not a physical endpoint-sign
or admissible-mass theorem and proposes no score change.

The coordinating author `/root` proposed retaining the small-
and large-representation bounds together, comparing their square to the
logarithm of the exact Wilson kinetic operator, and using the full spatial
symmetry to divide its extensive density bound by the spatial volume.
The present author proved the coefficient 9 and the operator/domain
statement below. The original Bessel ratios, tail, physical current norm,
and common polar unitary are inherited from the pinned packet.

## 1. Exact original operators

Retain the original `3|N`, `N>=36`, `t=N/3`,
`|m|<=1/2592`, all `3N^3` spatial links,
all original `6N^3` canonical modes and all four spinor outputs.
The kinetic-centered presentation is exactly

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad \beta=4/g^2>0.
\tag{1}
\]

Every complete source and the transfer are transformed by the same
unitary polar factor specified in the input paper, equation (15b).
No physical insertion or field is replaced. The symbols
`T_(chi_a)` below denote these entire transformed original marks.
The original complete source identity is

\[
\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2
=N^3Z_Nc_2(t)>0.
\tag{2}
\]

The norm is the Hilbert–Schmidt norm on the complete physical Hilbert
space. The positivity and nonzero statement are imported exact results.

For one spatial link e, the full Wilson convolution eigenvalue at
highest-weight label n is

\[
\lambda_n=\frac{2e^{-\beta}}{\beta}I_{n+1}(\beta),\qquad
I_n(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{2k+n}}{k!(k+n)!}.
\tag{3}
\]

Here `n=0,1,2,...` includes every representation and all its
magnetic labels. In particular the largest eigenvalue is
`lambda_0=2 exp(-beta) I_1(beta)/beta`.
It lies strictly between zero and one. The product operator
`K/lambda_0^(3N^3)` is a positive injective contraction.
Its negative logarithm means its complete nonnegative spectral
function; it is not a finite representation sum.

## 2. The exact logarithmic coefficient

The input joint-Casimir calculation gives the following bound for
each squared singular value of either half-conjugation difference
`K^(-1/2) U_e K^(1/2)-U_e` or its opposite half powers.
The link orientation may independently be reversed:

\[
\begin{aligned}
\left(\sqrt{1+\frac{2(n+2)}{\beta}}-1\right)^2
&=\frac{4(n+2)^2}
{\beta^2\left(\sqrt{1+2(n+2)/\beta}+1\right)^2}\\
&\le \frac{2(n+2)^2}{\beta(2\beta+n+2)}.
\end{aligned}
\tag{4}
\]

The inverse-ratio branch obeys the same upper bound, because
`1-r^(-1/2)<=r^(1/2)-1` for `r>=1`.
Both branches and their full degeneracies remain.

For every integer `n>=1` and every `beta>0`,

\[
\frac{2(n+2)^2}{\beta(2\beta+n+2)}
\le
\frac9\beta\frac{n(n+1)}{2(\beta+n)}.
\tag{5}
\]

Indeed, after multiplication by the positive denominators, the
right side minus the left side is

\[
\begin{aligned}
&9n(n+1)(2\beta+n+2)-4(n+2)^2(\beta+n)\\
&\quad=(n-1)(14n+16)\beta+n(n+2)(5n+1)\ge0.
\end{aligned}
\tag{6}
\]

The inherited complete Wilson tail is

\[
-\log\frac{I_{n+1}(\beta)}{I_1(\beta)}
\ge\frac{n(n+1)}{2(\beta+n)}.
\tag{7}
\]

For n=0, equation (4) is at most `4/beta^2`.
Combining all cases gives the complete form inequality

\[
\boxed{
\begin{aligned}
&\left(K^{-1/2}U_eK^{1/2}-U_e\right)^\dagger
 \left(K^{-1/2}U_eK^{1/2}-U_e\right)\\
&\qquad\le
\frac4{\beta^2}I+
\frac9\beta
\left[-\log\left(\frac{K_e}{\lambda_0}\right)\right]\otimes I_2 .
\end{aligned}}
\tag{8}
\]

The other links and complete Fock factors are unchanged. The factor
`I_2` carries the original auxiliary fundamental matrix index of
the link multiplier; it is not an additional physical field.
Equation (8) applies equally to both link orientations and either
half-conjugation. The constant 9 is proved sufficient; no claim that
it is optimal is needed.

Each original one-link convolution is central and commutes with the
independent gauge actions at its two endpoints. Its logarithm therefore
preserves the original physical space. The colored multiplier itself
need not preserve that space: the norm on the left of (8), when applied
to a physical input, is taken in the full gauge-function space with its
open fundamental index. The input physical states and complete source
are unchanged.

The derivation first holds on the dense complete polynomial domain.
The positive spectral form on the right then controls the closure
of the left difference on its form domain. All representations are
retained in this extension.

## 3. Summing the complete spatial kinetic energy

The logarithms of the commuting one-link convolutions add exactly:

\[
\sum_e-\log\left(\frac{K_e}{\lambda_0}\right)
=-\log\left(\frac{K}{\lambda_0^{3N^3}}\right).
\tag{9}
\]

Apply (8) to every full column in (2), tensored with `I_2`.
Its squared Hilbert–Schmidt norm is twice the original squared norm.
Summing over the `3N^3` links and then dividing by that
number gives

\[
\begin{aligned}
&\frac1{3N^3}
\sum_e
\frac{\displaystyle\sum_a
\left\|
(K^{-1/2}U_eK^{1/2}-U_e)
\left[T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}
\\
&\quad\le\frac4{\beta^2}
+\frac3{\beta N^3}
\frac{\displaystyle\sum_a
\left\|
\left[-\log\left(\frac{K}{\lambda_0^{3N^3}}\right)\right]^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}
{N^3Z_Nc_2(t)}.
\end{aligned}
\tag{10}
\]

No statistical independence between the links or between a current
and a gauge mark is used.

The original spatially summed current, complete spinor square sum,
periodic spatial boundary conditions and cubic spatial rotations
make the logarithmic energy moment of every spatial link equal.
The common polar unitary is equivariant under these symmetries:
both positive factors in its polar decomposition are equivariant.
Conjugation permutes the link energies, while the four current
outputs transform by their complete unitary spinor matrix.
The Hilbert–Schmidt square sum is invariant. Therefore for any
single link, application of (8) bounds its normalized difference by
the same right side of (10), even without needing a separate
equality assertion for every oriented difference on the left.

If a later source breaks these spatial symmetries, (10) still holds
as the link average. Its single-link form is then not inferred.

## 4. Operator logarithm and the actual thermal source ratio

The inherited complete density estimate gives

\[
0<T\le e^{18N^3}(m+7)^{6N^3}K.
\tag{11}
\]

Consequently, by the monotonicity of the operator logarithm,

\[
\boxed{
0\le-\log\left(\frac K{\lambda_0^{3N^3}}\right)
\le
-\log\left(
\frac{T}
{\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}}
\right).}
\tag{12}
\]

Both logarithms are defined as nonnegative quadratic forms. For
strictly positive but not boundedly invertible operators, (12)
follows by replacing the negative logarithm of each normalized
contraction by its nonnegative regularization
`log[(1+epsilon)/(contraction+epsilon)]`. Operator logarithm
monotonicity gives the displayed order at every positive epsilon.
These positive forms increase as epsilon decreases to zero, yielding
the displayed form order and its exact form-domain inclusion.
No integer-power monotonicity or commutativity between T and K
is assumed.

For completeness, the remaining logarithmic expectation is bounded
by the complete actual source ratio. Take the positive spectral
measure of T with weights equal to the full squared source-column
matrix elements in (2), divided by their positive total. Jensen's
inequality for the scalar exponential gives

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|
(-\log T+\log[\lambda_0^{3N^3}e^{18N^3}(m+7)^{6N^3}])^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}
{N^3Z_Nc_2(t)}
\\
&\quad\le
18N^3+6N^3\log(m+7)+3N^3\log\lambda_0\\
&\qquad+
\frac1{t-4}
\log\frac{\displaystyle\sum_a
\left\|(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}.
\end{aligned}
\tag{13}
\]

To verify the coefficient, the expectation of the exponential of
`(t-4)(-log T)` against that measure is exactly the numerator
on the last line divided by the denominator: it removes precisely
the squared left factor `T^((t-4)/2)`.
The right factor and every complete marked source remain.
The right side of (13) is nonnegative, even if the last logarithm
alone is negative.

All quantities in (13) are finite at each allowed fixed parameter.
The inherited transfer/source theorem gives the finite short norm.
The original `(t-4)/2>=4` leaves positive propagation;
`x^(t-4)|log x|` is bounded near zero. Thus its spectral
logarithmic moment is finite. Equation (12) then also proves the
kinetic logarithmic moment finite. These statements apply to the
complete Hilbert space without a representation regulator.

## 5. The resulting exact original-current inequality

Combining (10)–(13), for each original spatial link e,

\[
\boxed{
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|
(K^{-1/2}U_eK^{1/2}-U_e)
\left[T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}
\\
&\quad\le\frac4{\beta^2}+\frac3\beta\left[
18+6\log(m+7)+3\log\lambda_0\right.\\
&\hspace{42mm}\left.+
\frac1{(t-4)N^3}
\log\frac{\displaystyle\sum_a
\left\|(TT_{\chi_a}T)T^{(N-t-4)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
\right].
\end{aligned}}
\tag{14}
\]

The bracket is nonnegative by (13). Since `lambda_0<1`, deleting
only the term `3 log lambda_0` gives a weaker valid upper bound.

Every extensive factor from (11) has cancelled against the exact
spatial average. In particular the upper bound contains no standalone
`N^3` loss. This is the improvement over equation (28) of the
previous packet; it follows from a different complete kinetic weight,
not a better estimate of the old squared Casimir moment.

Substituting the unchanged prescribed family is exact:

\[
\frac4{\beta_N^2}
=\frac{K_0^2}{4(\log N)^2},\qquad
\frac3{\beta_N}=\frac{3K_0}{4\log N}.
\tag{15}
\]

The actual remaining logarithmic ratio in (14) has not been bounded
here at the required cutoff rate. For example, a sufficient additional
statement for the left side to tend to zero would be that the
positive part of that logarithm, divided by
`(t-4)N^3 log N`, tends to zero. This is a sufficient
hypothesis, not an asserted property of the physical theory.

## 6. Exact scope for the full physical Ward problem

The multiplier in (14) is the bare link multiplier in the
kinetic-centered presentation. It is not silently identified with
the polar transform of an arbitrary original composite insertion.
The complete physical source has been transformed, but the
auxiliary coefficient multiplier is the one explicitly displayed.

The source-relative estimate is an inequality for the actual
complete current column, not a reference denominator. It neither
deletes the remaining original differential and kinetic-score terms
nor proves that the entire Ward defect is one link difference.
For a complete endpoint-sign proof, all original ordered marked
products, all source derivatives, contacts, cubic terms and physical
normalization derivatives must still be controlled on the same
family. In particular a derivative of the polar representation
would have to differentiate its unitary.

No actual N=36 physical integral, numerator sign, common-zero
exclusion, critical mass, or score increment is claimed.

## Sources

All repository sources below are read at the exact input commit.

1. `n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/weighted_wilson_source_transport.md`, equations (2), (6)–(12), (15a)–(16), (23b)–(24), and section 6. It supplies the complete joint-Casimir ratios, the Bessel tail, the common unitary, density comparison, and actual source norm.
2. `n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/sources/physical_current_discrete_wronskian.md`, the complete actual current and spatially summed norm.
3. `n1/research/cliff40_20261126/15/b08_actual_admissibility_20261128/relative/sources/current_and_ward.md`, the unchanged full source and Ward definitions.
4. `n1/research/cliff40_20261126/15/b08_physical_sign_search_20261128/acceptance/complete_temporal_clover_commutator.md`, for the original differential/kinetic terms whose complete comparison is still required.

