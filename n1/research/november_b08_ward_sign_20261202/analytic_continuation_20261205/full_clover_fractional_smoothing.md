# Complete clover and mass-frame bounds through the full fractional convolution

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/majorana`.
Issue #150, task `cliff40-16`, Wilson–Majorana B08.3.3 supplier;
existing PR #292. Instruction main:
`35deed1870084fb8284d09dd254b9b13c4f57685`.
Physical-source input: `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.

The root identified the excessive exponent in the previous one-link
Jensen bound and suggested a complete-spectrum commutator. The author
derived the square-root logarithm increment, the fractional-convolution
argument, and its explicit constants. The root proposed extending the
commutator through the complete inverse-square-root mass frame.
The complete-clover uncertainty bound is the separately authored and
reviewed contribution of `/root/analytic_bridge`.

The result improves the lower bound through one original link
convolution, including its full nonpolynomial mass-frame coefficient.
Every representation and every original column coordinate is retained.
The actual spatially contracted magnetic current, its polar transport,
and the two separated thermal arcs remain distinct objects.

## 1. Complete-spectrum square-root logarithm increment

Use the original `K_e`, `lambda_j`, `lambda_0`, `beta>=1`,
`U_e`, and `T_a=-i sigma_a/2`. The complete spectral calculation
in [the uncertainty proof](full_clover_uncertainty.md), equations
(2)–(4), and [the original smoothing proof](full_clover_kinetic_smoothing.md),
equations (1)–(2), gives, for every integer `nu>=1`,

\[
\operatorname{arsinh}(\nu/\beta)
<
-\log\frac{I_{\nu+1}(\beta)}{I_\nu(\beta)}
<
\operatorname{arsinh}((\nu+1)/\beta).
\tag{1}
\]

For every half-integer `j>=1/2`, at least `j` of the `2j`
summands have index at least `j`. Monotonicity and concavity of
`arsinh` therefore give

\[
-\log\frac{\lambda_j}{\lambda_0}
\ge j\,\operatorname{arsinh}(j/\beta)
\ge\frac j2\,\operatorname{arsinh}(2j/\beta).
\tag{2}
\]

The next increment satisfies, using `2j+2<=6j`,

\[
\begin{aligned}
-\log\frac{\lambda_{j+1/2}}{\lambda_0}
 +\log\frac{\lambda_j}{\lambda_0}
&\le\operatorname{arsinh}((2j+2)/\beta)\\
&\le3\operatorname{arsinh}(2j/\beta).
\end{aligned}
\tag{3}
\]

Divide the square of (3) by (2). The identity for a difference of
square roots and the inequality `arsinh(2j/beta)<=2j/beta` prove

\[
\begin{aligned}
&\left[
\left(-\log\frac{\lambda_{j+1/2}}{\lambda_0}\right)^{1/2}
-
\left(-\log\frac{\lambda_j}{\lambda_0}\right)^{1/2}
\right]^2\\
&\quad\le
\frac{
\left[-\log(\lambda_{j+1/2}/\lambda_0)
       +\log(\lambda_j/\lambda_0)\right]^2
}{
-\log(\lambda_j/\lambda_0)
}\\
&\quad\le\frac{18}{j}\operatorname{arsinh}(2j/\beta)
\le\frac{36}{\beta}.
\end{aligned}
\tag{4}
\]

At `j=0`, the square in (4) is
`-log(lambda_(1/2)/lambda_0)<=arsinh(2/beta)<=2/beta`.
The downward increment is the same difference with its order reversed.
Thus (4) covers every adjacent pair, including the trivial representation.

## 2. Full multiplication-operator commutator

Right Haar differentiation has the exact full-matrix product rule
`U_e^dagger R_e^a U_e=R_e^a+T_a`. The original right Casimir
commutes with the total Casimir, because it commutes with every original
right generator and with the constant fundamental matrices. Their
complete joint eigenspaces have original spin `j` and total spins
`j+1/2` and, when present, `j-1/2`.

Consequently (4) bounds the full operator norm of the difference of the
two square-root logarithms by `6/sqrt(beta)`. The bound is a
single supremum over the complete joint spectrum. It does not add
the two branches or select either branch. Both ordinary fundamental
matrix columns and every spectator Hilbert space remain.

In this proof `s>0` is the exponent of the original normalized
convolution. As a scalar function of the nonnegative square-root
logarithm, its derivative has maximum
`sqrt(2s/exp(1))<=sqrt(s)`. The two commuting square-root
logarithms therefore give

\[
\boxed{
\left\|[(K_e/\lambda_0)^s,U_e]\right\|
\le6\sqrt{\frac{s}{\beta}}.
}
\tag{5}
\]

For the inverse orientation, use
`U_e L_e^a U_e^(-1)=L_e^a-T_a`.
The generators `-L_e^a` have the same normalization as `T_a`;
their complete tensor product has the same two spins. Centrality of the
original convolution identifies its left and right functional calculus.
Thus (5) holds for `U_e^(-1)` as well. Multiplication on either side
by a matrix depending only on other links commutes with the convolution.
It follows that (5) also holds for the actual varied plaquette leaf.

The link `e=(x+j,i)` appears in exactly one of the four original
clover leaves. The other three leaves commute with this convolution.
The original coefficient is `-1/2`. The scalar trace together with
the three Pauli traces has squared norm equal to one half of the
full matrix Hilbert–Schmidt squared norm. Apply (5) to both complete
matrix columns and retain the original three-color output. This gives,
for every full column,

\[
\boxed{
\left\{
\sum_{a=1}^{3}
\left\|[(K_e/\lambda_0)^s,F_{ij}^{a}]\psi\right\|^2
\right\}^{1/2}
\le3\sqrt{\frac{s}{\beta}}\|\psi\|.
}
\tag{6}
\]

This computation keeps the complete four-leaf multiplier. The exact
commutation of three leaves is the reason that only the fourth
contributes to its commutator.

## 3. Uncertainty after a fractional convolution

Normalize the full original column `psi` to one. Angular brackets
denote its positive quadratic form, as in the uncertainty proof.
Assume only that its original logarithmic kinetic moment is finite.
Spectral Jensen gives

\[
\|(K_e/\lambda_0)^s\psi\|
\ge
\exp\!\left\{-s\left\langle-\log(K_e/\lambda_0)\right\rangle\right\}.
\tag{7}
\]

The normalized kinetic moment after applying this full convolution
cannot increase:

\[
\frac{
\left\langle(K_e/\lambda_0)^{2s}
             [-\log(K_e/\lambda_0)]\right\rangle
}{
\left\langle(K_e/\lambda_0)^{2s}\right\rangle
}
\le
\left\langle-\log(K_e/\lambda_0)\right\rangle.
\tag{8}
\]

For positive `s`, the derivative of the left side is minus twice
the variance under its full normalized spectral measure. All moments
in that derivative are finite because of the exponential factor.
The limit at zero follows from the assumed finite first moment.
This proves (8) without a finite-spectrum assumption.

Apply the complete-clover uncertainty bound to the normalized column
`(K_e/lambda_0)^s psi` and use (7)–(8). Equation (6) then implies

\[
\begin{aligned}
&\left\{
\sum_a\left\|(K_e/\lambda_0)^sF_{ij}^a\psi\right\|^2
\right\}^{1/2}\\
&\quad\ge
\frac{
\exp\!\left\{-s\left\langle-\log(K_e/\lambda_0)\right\rangle\right\}
}{
\left\{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
\right\}^{1/2}
}
-3\sqrt{\frac{s}{\beta}}.
\end{aligned}
\tag{9}
\]

Choose the original convolution exponent explicitly:

\[
s=
\frac{\beta}{
2\beta+
144\left\{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
\right\}}.
\tag{10}
\]

This satisfies `0<s<1/2`. Its two required estimates are

\[
\begin{aligned}
s\left\langle-\log(K_e/\lambda_0)\right\rangle
&\le\frac1{2073600}<\frac14,\\
3\sqrt{\frac{s}{\beta}}
&\le
\frac1{
4\left\{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
\right\}^{1/2}}.
\end{aligned}
\tag{11}
\]

Using `exp(-s < -log(K_e/lambda_0) >)>=1-s < -log(K_e/lambda_0) > >=3/4`
in (9) therefore proves

\[
\sum_a\left\|(K_e/\lambda_0)^sF_{ij}^a\psi\right\|^2
\ge
\frac1{
4\left\{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
\right\}}.
\tag{12}
\]

The pointwise norm of the complete four-leaf, three-color clover is at
most two. Hölder's inequality for the full direct-sum spectral measure,
with `0<2s<1`, gives the correctly directed interpolation

\[
\begin{aligned}
&\sum_a\left\|(K_e/\lambda_0)^sF_{ij}^a\psi\right\|^2\\
&\quad\le
\left\{\sum_a
\left\|(K_e/\lambda_0)^{1/2}F_{ij}^a\psi\right\|^2
\right\}^{2s}
\left\{\sum_a\|F_{ij}^a\psi\|^2\right\}^{1-2s}\\
&\quad\le
4^{1-2s}
\left\{\sum_a
\left\|(K_e/\lambda_0)^{1/2}F_{ij}^a\psi\right\|^2
\right\}^{2s}.
\end{aligned}
\tag{13}
\]

Solving (12)–(13), and substituting (10), proves the improved full
one-link lower bound

\[
\boxed{
\begin{aligned}
&\sum_a\left\|(K_e/\lambda_0)^{1/2}F_{ij}^a\psi\right\|^2\\
&\quad\ge
4\left\{
16\left[
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left(\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right)+288
\right]\right\}^{\displaystyle
-1-\frac{72}{\beta}\left[
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left(\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right)+288
\right]}.
\end{aligned}
}
\tag{14}
\]

The base and the magnitude of the exponent in (14), expanded without
undetermined constants, are respectively

\[
\begin{aligned}
&230400\beta\left\langle-\log(K_e/\lambda_0)\right\rangle
+16588800\left\langle-\log(K_e/\lambda_0)\right\rangle^2+4608,\\
&1+1036800\left\langle-\log(K_e/\lambda_0)\right\rangle
+\frac{74649600}{\beta}
 \left\langle-\log(K_e/\lambda_0)\right\rangle^2
+\frac{20736}{\beta}.
\end{aligned}
\tag{15}
\]

Unlike the previous Jensen exponent, the moment-squared term now
has coefficient `74649600/beta`. This is an exact statement,
not a large-volume replacement for the original bound.

## 4. Complete nonpolynomial mass-frame commutator

This section uses the already established full operator-valued
Fourier expansion of `B_(-1/2)^(-1/2)` in
[the mass-frame proof](full_mass_frame_kinetic_domain.md), equations
(7), (11)–(14). Its sixth ordered derivatives give the uniform
third-Laplacian norm bound `886653 sqrt(2)`. Thus every
spin-`r>0` Fourier coefficient has operator norm at most
`886653 sqrt(2)/[r(r+1)]^3`. The coefficients are full original
one-particle operators, independent of the varied link; they commute
with its convolution. No one-particle dimension factor occurs.

For the complete spin-`r` link multiplication matrix, the total
Casimir contains every spin from `|j-r|` to `j+r`.
Its distance from `j` is at most `r`.
Telescoping (4) over at most `2r` half-steps, and using the
commuting-Casimir argument of Section 2, gives the full matrix
commutator bound `12r sqrt(s/beta)`. Each scalar matrix entry
obeys the same bound by retaining its full input column and taking
the norm of one output coordinate.

Fourier inversion has factor `2r+1` and exactly `(2r+1)^2`
matrix entries. The complete positive sum required for the
commutator satisfies

\[
\begin{aligned}
\sum_{r=1/2,1,\ldots}
\frac{(2r+1)^3\,12r}{[r(r+1)]^3}
&=
\sum_{r=1/2,1,\ldots}
\frac{384(2r+1)^3}{(2r)^2(2r+2)^3}\\
&\le
384\sum_{r=1/2,1,\ldots}\frac1{(2r)(2r+1)}
=384.
\end{aligned}
\tag{16}
\]

The termwise inequality is exactly

\[
(2r)(2r+2)^3-(2r+1)^4
=16r^3+24r^2+8r-1\ge11
\qquad(r\ge1/2).
\tag{17}
\]

The original Fourier series converges absolutely in operator norm;
(16) also makes its commutator series absolutely convergent. Its sum
is consequently the commutator of the complete original inverse square
root, rather than a truncated replacement. Since
`384*886653=340474752`, the result is

\[
\boxed{
\left\|[(K_e/\lambda_0)^s,B_{-1/2}^{-1/2}]\right\|
\le340474752\sqrt{\frac{2s}{\beta}}.
}
\tag{18}
\]

This acts on the full original coefficient space tensored with all
column coordinates. Tensoring with the remaining Hilbert spaces leaves
the norm estimate unchanged.

## 5. Complete mass-frame clover coefficient through one convolution

The original matrix satisfies `(1/2)I<=B_(-1/2)<=(13/2)I`.
For all three original clover colors, the product commutator identity,
(6), (18), and the complete clover norm bound give

\[
\begin{aligned}
&\left\{\sum_a
\left\|[(K_e/\lambda_0)^s,B_{-1/2}^{-1/2}F_{ij}^a]\psi\right\|^2
\right\}^{1/2}\\
&\quad\le
\left(2\cdot340474752+3\right)
\sqrt{\frac{2s}{\beta}}\|\psi\|\\
&\quad=
680949507\sqrt{\frac{2s}{\beta}}\|\psi\|.
\end{aligned}
\tag{19}
\]

The first term uses the norm bound for the full family
`F_ij^a psi`, and the second uses the full operator norm
`||B_(-1/2)^(-1/2)||<=sqrt(2)`. At the unsmoothed end,

\[
\sum_a\|B_{-1/2}^{-1/2}F_{ij}^a\psi\|^2\le8.
\tag{20}
\]

At the fractionally smoothed input, the opposite mass-metric bound
`B_(-1/2)^(-1)>=2I/13` and (7)–(8) give

\[
\begin{aligned}
&\left\{\sum_a
\|B_{-1/2}^{-1/2}F_{ij}^a(K_e/\lambda_0)^s\psi\|^2
\right\}^{1/2}\\
&\quad\ge
\sqrt{\frac2{13}}\,
\frac{
\exp\!\left\{-s\left\langle-\log(K_e/\lambda_0)\right\rangle\right\}
}{
\left\{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
\right\}^{1/2}}.
\end{aligned}
\tag{21}
\]

For this second conclusion choose

\[
s=
\frac{\beta}{
2\beta+
96447984065376954192\left\{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
\right\}}.
\tag{22}
\]

The exact constants are

\[
\begin{aligned}
680949507^2&=463692231083543049,\\
208\cdot680949507^2&=96447984065376954192,\\
104\cdot680949507^2&=48223992032688477096.
\end{aligned}
\tag{23}
\]

Equation (22) gives `0<s<1/2`,

\[
s\left\langle-\log(K_e/\lambda_0)\right\rangle
\le\frac1{1388850970541428140364800}<\frac14,
\tag{24}
\]

and the right side of (19) is at most one quarter of the
square-root lower denominator in (21), including its factor
`sqrt(2/13)`. Consequently subtracting (19) from (21) gives

\[
\sum_a\left\|
(K_e/\lambda_0)^s B_{-1/2}^{-1/2}F_{ij}^a\psi
\right\|^2
\ge
\frac1{
26\left\{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
\right\}}.
\tag{25}
\]

Apply the full direct-sum spectral interpolation (13), now with the
upper squared norm eight from (20). Equations (22)–(25) prove

\[
\boxed{
\begin{aligned}
&\sum_a\left\|
(K_e/\lambda_0)^{1/2} B_{-1/2}^{-1/2}F_{ij}^a\psi
\right\|^2\\
&\quad\ge
8\left\{
208\left[
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left(\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right)+288
\right]\right\}^{\displaystyle
-1-\frac{48223992032688477096}{\beta}\left[
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left(\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right)+288
\right]}.
\end{aligned}
}
\tag{26}
\]

The coefficient index on which the complete original `B` acts is
retained. When the original full column has no open one-particle
coefficient index, it may be tensored with a fixed unit vector in that
original coefficient space; the original kinetic moment is unchanged.
Equation (26) is a theorem for this complete coefficient leg. It does
not identify it with the spatially contracted canonical CAR row.

## 6. Original source moment, scope, and verification

Both lower bounds (14) and (26) decrease with the nonnegative original
moment. For a fixed positive `beta`, this follows because both their
bases and their positive exponent magnitudes increase with the moment,
and their bases exceed one. Therefore the complete source-plane bound
in [the uncertainty proof](full_clover_uncertainty.md), equation (15),
may be substituted at that same kinetic cut. That source input includes
the native-reader correction at the immutable physical-source pin
above. Its existing four output spinors, all occupations, both arcs,
and original running coupling are retained.

The conclusions cross exactly one original link-convolution half
factor. For `K_e^(1/2)` rather than its original eigenvalue
normalization, multiply either squared lower bound by `lambda_0`.
No Pfaffian, vacuum normalization, physical current, Ward weight,
or coupling family is changed.

Neither a product of all link convolutions nor the complete
two-arc reader follows by iterating these bounds without further
control. The actual canonical CAR row and its exact polar transport
must still be connected to a same-frame estimate with both arcs
retained. In particular, the original B08.3.3 signed numerator and
every score gate remain unproved by this note.

`check_full_clover_fractional_smoothing.py` checks the complete
finite tensor-product multiplicities and both spin bounds, complex
Pauli trace normalization, the exact rational convolution choices,
the direction of spectral interpolation, the entire positive-series
majorant, and every stated integer constant. Its finite checks
support these identities; the all-representation conclusions follow
from the written full-spectrum and complete-series arguments.

The proof imports these reviewed companion bytes:

- `full_clover_uncertainty.md`, SHA-256
  `0292ee0051a26ce1678337a5514ade858a8c4177d4709bc5f4f1fb8ede25bbf5`.
- `full_clover_kinetic_smoothing.md`, SHA-256
  `a4007a33fc9a96f4c4a9182438f0a7e80c15cb60358d6d5e9e20838b8145dcd4`.
- `full_mass_frame_kinetic_domain.md`, SHA-256
  `9e31d152c2324e043c9fc466d1bd082fe90b8718682b65a6ebe13233e5932634`.
