# Complete-clover uncertainty without a plaquette-smallness hypothesis

5 December 2026 (Asia/Shanghai). Issue #150, task `cliff40-16`,
Wilson–Majorana B08.3.3 supplier; existing PR #292. Human operator:
Li Botao. Author: ChatGPT GPT-6 Astra Pro, `/root/analytic_bridge`.
Instruction main: `35deed1870084fb8284d09dd254b9b13c4f57685`.
Physical source input: `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.

The result is an unconditional lower bound for the **literal complete
clover multiplier at the kinetic cut**, in the original complete source
columns. It replaces the additional plaquette expectation premise in the
earlier unpublished local diagnostic `bounded_haar_translation.md`,
Section 4. That diagnostic motivates the question only. The full spectral
argument is included below and no unpublished local file is a premise.
The original canonical magnetic mark is not identified with this multiplier
after a polar change of frame. The long-time Ward sign remains open.

## 1. Statement in the existing kinetic variables

Use the one-link Wilson convolution `K_e`, its trivial-representation
eigenvalue `lambda_0`, and the original normalization
`T_a=-i sigma_a/2`. The full four-leaf clover is `F_ij^a(x)`.
The column `psi` can include all remaining gauge coordinates, every Fock
occupation, every original output spinor, and the Hilbert–Schmidt
spectator space. Normalize its full direct-sum norm to one. Angular
brackets denote its positive quadratic form, without introducing a
probability law for the signed four-dimensional Pfaffian.

Choose the original link `e=(x+j,i)`, which occurs in the positive
`(i,j)` clover leaf and in none of the other three leaves. For every
`beta>=1` and finite original one-link logarithmic kinetic moment,

\[
\boxed{
\sum_{a=1}^{3}\left\langle(F_{ij}^a(x))^2\right\rangle
\ge
\frac{1}{
14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288}.
}
\tag{1}
\]

The three other clover leaves may cancel the varied leaf pointwise.
The bound holds on all fields; it assumes no small plaquette, flatness,
admissibility restriction, occupation selection, or representation cutoff.

## 2. All-representation bound for smaller Haar translations

On spin `j=0,1/2,1,...`, direct character integration gives

\[
\lambda_j=\frac{2e^{-\beta}}{\beta}I_{2j+1}(\beta),\qquad
\frac{\lambda_j}{\lambda_0}=\frac{I_{2j+1}(\beta)}{I_1(\beta)}.
\tag{2}
\]

Here `I_n` is the modified Bessel function. The [Neumann product][neumann],
its [imaginary-argument connection][connection], and the
[exact recurrence][recurrence] give

\[
\begin{aligned}
I_\nu(\beta)^2-I_{\nu-1}(\beta)I_{\nu+1}(\beta)
 &=\frac4\pi\int_0^{\pi/2}
 I_{2\nu}(2\beta\cos\theta)\sin^2\theta\,d\theta>0,\\
I_{\nu-1}(\beta)-I_{\nu+1}(\beta)
 &=\frac{2\nu}{\beta}I_\nu(\beta),\\
\frac{I_{\nu+1}(\beta)}{I_\nu(\beta)}
 &<\exp[-\operatorname{arsinh}(\nu/\beta)].
\end{aligned}
\tag{3}
\]

For positive integer `nu`, positivity of the first integrand follows
from the positive defining series. Since `arsinh u>=u/(1+u)`, summing
the factors in (2) proves

\[
-\log\frac{\lambda_j}{\lambda_0}
\ge\frac{j(2j+1)}{\beta+2j}
\ge\frac23\min\{j^2/\beta,j\}.
\tag{4}
\]

In the remainder of the proof `s` is a real argument of the original
Haar translation exponential, with `0<s<=1/beta`. The original generator
has spectrum in `[-ij,ij]` on spin `j`. For `j<=beta`, for
`beta<=j<=2/s`, and for `j>=2/s`, respectively,

\[
\begin{aligned}
\frac{\min\{4,s^2j^2\}}{(2/3)j^2/\beta}
 &\le\frac32\beta s^2\le3s,\\
\frac{\min\{4,s^2j^2\}}{(2/3)j}
 &\le\frac32s^2j\le3s,\\
\frac{\min\{4,s^2j^2\}}{(2/3)j}
 &\le\frac6j\le3s.
\end{aligned}
\tag{5}
\]

The trivial representation has both sides zero. Thus the spectral
theorem on the complete Hilbert space proves

\[
\left\|(e^{\pm sL_e^b}-1)\psi\right\|^2
\le3s\left\langle-\log(K_e/\lambda_0)\right\rangle.
\tag{6}
\]

The same statement holds when the unit generator is transported by a
matrix depending on the other links only. Conditional on those links,
centrality of `K_e` leaves (2)–(6) unchanged. The inverse translation
has the same error norm as the forward translation.

## 3. The six full-clover differences have a field-independent floor

Transport the three original generators to `e` with `U_j(x)^{-1}`,
as in the original four-leaf geometry. The positive leaf is right
multiplied by `exp(-sigma s T_b)`, for each `b=1,2,3` and each
`sigma=+1,-1`. The other three leaves remain exactly unchanged.
Below, `F_ij^a circ e^(sigma s L_e^b)` means the original clover
multiplier evaluated on that translated full gauge field.

The original coefficient `1/8` gives

\[
F_{ij}^a(x)=-\frac12\sum_{\text{four original leaves}}
\operatorname{tr}(T_aU_p).
\tag{7}
\]

For the positive leaf `U_p`, the complete three-colour trace identity is

\[
\begin{aligned}
&\sum_{b=1}^{3}\sum_{\sigma=\pm1}\sum_{a=1}^{3}
\left|F_{ij}^a\circ e^{\sigma sL_e^b}-F_{ij}^a\right|^2\\
&\quad=\sin^2(s/2)
+\frac12\sin^2(s/2)
       \left(\frac12\operatorname{tr}U_p\right)^2\\
&\qquad\quad
+\frac32[1-\cos(s/2)]^2
       \left[1-\left(\frac12\operatorname{tr}U_p\right)^2\right]
\ge\sin^2(s/2).
\end{aligned}
\tag{8}
\]

It follows directly from `T_a=-i sigma_a/2`, the Pauli trace identity,
and `U_p^dagger U_p=1`. Both nonconstant terms displayed in (8) are
nonnegative. No expectation of `tr U_p` occurs. The separate exact
chord and second-difference bounds are

\[
\begin{aligned}
\sum_a\left|F_{ij}^a\circ e^{\sigma sL_e^b}-F_{ij}^a\right|^2
 &\le\sin^2(s/4),\\
\left[\sum_a\left|
2F_{ij}^a-F_{ij}^a\circ e^{sL_e^b}
             -F_{ij}^a\circ e^{-sL_e^b}\right|^2\right]^{1/2}
 &\le2\sin^2(s/4).
\end{aligned}
\tag{9}
\]

The second expression cancels the three unchanged clover leaves
exactly. These are identities and inequalities for the original
clover, not a one-leaf substitute for the source.

## 4. Weighted commutator, retaining all six shifts

Multiply each commutator `[e^(sigma s L_e^b),F_ij^a]` by its own
real multiplier `F_ij^a circ e^(sigma s L_e^b)-F_ij^a`. For each
term this is exactly the square of that multiplier followed by
the full translation. Summing and replacing only the translated
column by its original column gives, using (8)–(9),

\[
\begin{aligned}
&\left|\sum_{b,\sigma,a}
\left\langle
(F_{ij}^a\circ e^{\sigma sL_e^b}-F_{ij}^a)
[e^{\sigma sL_e^b},F_{ij}^a]
\right\rangle\right|\\
&\quad\ge\sin^2(s/2)
-\sqrt6\sin^2(s/4)
 \left[\sum_{b,\sigma}
 \|(e^{\sigma sL_e^b}-1)\psi\|^2\right]^{1/2}.
\end{aligned}
\tag{10}
\]

For the upper bound, subtract the identity in both translation
terms of the commutator. In the first term move the inverse
translation onto the product of the difference multiplier and
the column. Its action on the multiplier produces precisely the
second difference in (9). Cauchy on the three complete colours
and then on the six translations yields

\[
\begin{aligned}
&\left|\sum_{b,\sigma,a}
\left\langle
(F_{ij}^a\circ e^{\sigma sL_e^b}-F_{ij}^a)
[e^{\sigma sL_e^b},F_{ij}^a]
\right\rangle\right|\\
&\quad\le
\left\{2\sqrt6\sin(s/4)
 \left[\sum_{b,\sigma}
 \|(e^{\sigma sL_e^b}-1)\psi\|^2\right]^{1/2}
 +12\sin^2(s/4)\right\}
\left[\sum_a\|F_{ij}^a\psi\|^2\right]^{1/2}.
\end{aligned}
\tag{11}
\]

For clarity, the `12` is `6 times 2` from the second line of (9).
Each of the two remaining errors contributes
`sqrt(6) sin(s/4)` times the direct-sum translation error.
Thus (11) does not assert that an unbounded Haar derivative of
the column is controlled by its logarithmic kinetic moment.

Choose the actual translation argument

\[
s=\frac1{\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle}.
\tag{12}
\]

It satisfies `0<s<=1/beta<=1`, and (6) proves

\[
\sum_{b,\sigma}\|(e^{\sigma sL_e^b}-1)\psi\|^2
\le18s\left\langle-\log(K_e/\lambda_0)\right\rangle
\le\frac14.
\tag{13}
\]

For `0<s<=1`, `sin(s/4)>=s/8`, `sin(s/4)<=s/4`,
`cos^2(s/4)>=15/16`, and `sqrt(6)<=5/2`. Consequently

\[
4\cos^2(s/4)-\sqrt6
\left[\sum_{b,\sigma}\|(e^{\sigma sL_e^b}-1)\psi\|^2\right]^{1/2}
\ge\frac{15}{4}-\frac54=\frac52\ge2.
\]

Equations (10)–(11) imply

\[
\begin{aligned}
\left[\sum_a\|F_{ij}^a\psi\|^2\right]^{1/2}
&\ge
\frac{s}{4\left\{
5\left[\sum_{b,\sigma}\|(e^{\sigma sL_e^b}-1)\psi\|^2\right]^{1/2}
+3s\right\}},\\
\sum_a\|F_{ij}^a\psi\|^2
&\ge\frac{s^2}{
800\sum_{b,\sigma}\|(e^{\sigma sL_e^b}-1)\psi\|^2+288s^2}\\
&\ge\frac{s}{14400\left\langle-\log(K_e/\lambda_0)\right\rangle+288s}.
\end{aligned}
\tag{14}
\]

The first passage to squared norms uses
`(5 sqrt(sum)+3s)^2<=50 sum+18s^2`.
Substitution of (12) proves (1). This also covers a zero kinetic
moment: its right side is `1/288`, and the argument uses no division
by that moment.

## 5. Actual complete-current application and its remaining frame boundary

Use the published [complete source-plane theorem][plane], equation (28),
with its [native spin-frame correction][corrected], Sections 3–5, at
the same immutable PR #292 input. The correction replaces the historical
mixed filled-state coefficient while preserving the numerical Gram floor,
inverse moments, and one-link energy estimates used here. The corrected
result applies to every nonzero original `Phi=v_1 chi^E+v_2 chi^B`, with
all four spinor outputs and both thermal arcs in their common
kinetic-centred representation. On its declared domain it proves

\[
\left\langle-\log(K_e/\lambda_0)\right\rangle
\le
\log\frac{54\pi\sqrt e}{25}
+\frac{6\pi}{1+m}+\frac32\log(1+4\beta)
+\frac{16}{15}(2640+80\log\beta).
\tag{15}
\]

The right side is positive. Since the denominator in (1) increases
with this nonnegative moment, inserting (15) gives the explicit
lower bound for every original source-plane column. In particular,
at `m=-1/2`, `beta=4 log N`, `t=N/3`, all `3|N`, `N>=36`, it is

\[
\boxed{
\begin{aligned}
\sum_a\left\langle(F_{ij}^a)^2\right\rangle
\ge\Bigg\{288
&+14400\left[
\log\frac{54\pi\sqrt e}{25}+12\pi
+\frac32\log(1+16\log N)
+\frac{16}{15}(2640+80\log(4\log N))\right]\\
&\quad\times\left[4\log N+72\left(
\log\frac{54\pi\sqrt e}{25}+12\pi
+\frac32\log(1+16\log N)
+\frac{16}{15}(2640+80\log(4\log N))\right)\right]
\Bigg\}^{-1}.
\end{aligned}}
\tag{16}
\]

All finite periods in that family are covered. The probability of
a same-cut small-plaquette event is no longer a hypothesis of this
curvature lower bound. For one unit translation direction depending
on the other links, the logarithmic moment in (15) is unchanged,
as required by the transported one-leaf construction.

The original canonical magnetic CAR identity involves its exact
canonical frame and the complete coefficient `B_m^{-1}`. A polar
unitary transforms that entire operator together with the state;
it does not preserve the literal clover multiplier by assertion.
Consequently (16) supplies a real kinetic-cut estimate but does not
yet give the physical separated magnetic mark divided by the Ward
current norm. The two arcs, differentiated-density terms, cubic
terms, transported-curvature terms, signed reader and negative
numerator still require their correctly placed joint comparison.
No B08.3.3 completion or score change is requested.

## 6. Exact checks

`check_full_clover_uncertainty.py` checks the complete SU(2) trace
identity (8), all three clover colours, both translations, the
second difference, arbitrary noncommuting spectator leaves, the
single varied-link incidence, and the rational constants in
(5), (12)–(14). It also checks the weighted-commutator identity on
complete finite translation spaces with nonconstant multipliers.
The complete-spectrum estimate and arbitrary-column theorem are
proved above; finite checks do not evaluate the interacting gauge
integral or prove the missing Ward sign.

[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[corrected]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/native_reader_frame_correction.md
[neumann]: https://dlmf.nist.gov/10.9.E26
[connection]: https://dlmf.nist.gov/10.27.E6
[recurrence]: https://dlmf.nist.gov/10.29.E1
