# Exact complete-source staple norm: the scalar remainder margin fails at every original period

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/current_margin_audit`. Input: PR #229,
`de25a119e610177b1b97456b57e6f7380c62cc61`.

This note strengthens Section 5 of the existing
[old_current_margin_obstruction.md](old_current_margin_obstruction.md). Its earlier restriction
`beta_N >= 1024` is removed: the stated grouped scalar Haar-error budget
cannot certify the current margin at **any** original period. This does
not give a lower bound on the actual signed error. A complete
source-contracted remainder can be smaller than this scalar budget.

The calculation retains the complete original source polynomial. It uses
its entire finite one-link polynomial space and exact Haar contractions.
No source coefficient, spinor output, Pfaffian term, thermal arc, or
independent physical history is removed.

## 1. Fixed input and the complete one-link integration functional

The unchanged domain and inherited character cutoff are

\[
3\mid N,\qquad N\ge36,\qquad |m|\le1/2592,\qquad
\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The quantities `q`, `a_6`, and `S` have precisely the meanings of the
companion [contracted_gauge_remainder.md](../tail/contracted_gauge_remainder.md):

\[
N^{-276}<q=q_{N,J}<N^{-128},\qquad
a_6^2=e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N},
\qquad S=N^4/3.
\tag{2}
\]

The lower tail bound in (2) is proved in the existing obstruction,
equation (14); it concerns the same actual positive character tail.
The complete current polynomial has degree at most thirteen in each
link, by PR #229's character theorem, Section 2. Its actual second
moment is positive because the original integrated current has the
strict positive bound cited in Section 1 of the existing obstruction.

Fix every link outside the exact selected temporal batch. A selected
link's six original plaquette kernels combine into

\[
e^{-6\beta_N}e^{v_e\cdot q_e},\qquad |v_e|\le6\beta_N.
\tag{3}
\]

Here `q_e` is its unit quaternion and `v_e` is the original staple
argument. Neither contains another selected link. Write `r=|v_e|`
only when evaluating the radial integral. A left quaternion change
of variable rotates `v_e` to its scalar direction. It preserves Haar
measure and the complete degree-thirteen polynomial space.

The restrictions to SU(2) of all degree-at-most-thirteen polynomials
are spanned by the matrix coefficients of all representations with
labels `0,...,13`. All of those coefficients are retained. Haar
orthogonality gives the exact norm of the linear functional that
integrates such a polynomial against `e^{r q_0}`:

\[
\left[\sum_{n=1}^{14}
\left(\frac{2nI_n(r)}r\right)^2\right]^{1/2}.
\tag{4}
\]

To verify the normalization, the full kernel's character expansion is

\[
e^{rq_0}=\sum_{n=1}^{\infty}
\frac{2nI_n(r)}r\operatorname{tr}_{(n-1)/2}(U_e).
\tag{5}
\]

Distinct complete characters in (5) have Haar inner product zero, and
each has squared Haar norm one. Within the full matrix-coefficient
space the central kernel acts only through its character, and Haar
orthogonality evaluates every other matrix coefficient to zero.
Cauchy--Schwarz on the entire degree-thirteen coefficient vector proves
(4); equality holds for its complete character sum. This is an exact
calculation of an integration functional on the full source space.
It changes neither the source nor the physical measure.

Every term `I_n(r)/r` in (4) is increasing for `r>=0`, by its positive
series `sum_{k>=0} r^{2k+n-1}/(2^{2k+n} k!(k+n)!)`.
The value at zero is continuous. Applying (4), then this monotonicity,
gives the uniform conditional bound

\[
\begin{aligned}
&\left|\int dH(U_e)\,e^{-6\beta_N}e^{v_e\cdot q_e}
\widehat c_2(U,m)\right|\\
&\quad\le e^{-6\beta_N}
\left[\sum_{n=1}^{14}
\left(\frac{2nI_n(6\beta_N)}{6\beta_N}\right)^2\right]^{1/2}
\left[\int dH(U_e)|\widehat c_2(U,m)|^2\right]^{1/2}.
\end{aligned}
\tag{6}
\]

The comparison in (6) uses monotonicity of the **finite functional
norm**, before comparing it with the uniform full-kernel norm at
`6 beta_N`. No estimate below asserts a fixed loss in the ratio of
finite to full norms when the actual staple tends to zero.

## 2. Uniform strict loss in the exact finite-degree functional

Parseval applied to the complete expansion (5) gives

\[
\sum_{n=1}^{\infty}\left(\frac{2nI_n(r)}r\right)^2
=\int dH(U_e)e^{2rq_0}=\frac{2I_1(2r)}{2r}.
\tag{7}
\]

The ratio of the finite sum in (4) squared to (7) is strictly decreasing
for `r>0`. Here is a direct proof, including the order dependence.
For each positive integer `n`, the Bessel integral is

\[
I_n(r)=\frac{2^n n!\,r^n}{\pi(2n)!}
\int_{-1}^{1}e^{rx}(1-x^2)^{n-1/2}\,dx.
\tag{8}
\]

The positive series verifies `I_n'=I_{n+1}+nI_n/r`. Thus

\[
\frac{I_{n+1}(r)}{I_n(r)}
=\frac{\int_{-1}^{1}x e^{rx}(1-x^2)^{n-1/2}\,dx}
{\int_{-1}^{1}e^{rx}(1-x^2)^{n-1/2}\,dx}.
\tag{9}
\]

Differentiating this quotient yields its strictly positive variance:

\[
\begin{aligned}
\frac{d}{dr}\frac{I_{n+1}(r)}{I_n(r)}
={}&\frac{\int_{-1}^{1}x^2e^{rx}(1-x^2)^{n-1/2}\,dx}
{\int_{-1}^{1}e^{rx}(1-x^2)^{n-1/2}\,dx}\\
&-\left[
\frac{\int_{-1}^{1}x e^{rx}(1-x^2)^{n-1/2}\,dx}
{\int_{-1}^{1}e^{rx}(1-x^2)^{n-1/2}\,dx}\right]^2>0.
\end{aligned}
\tag{10}
\]

The strict inequality holds because the positive measure has the entire
interval `(-1,1)` as its support. Consequently `I_n/I_m`, the product
of the ratios in (9) from `m` through `n-1`, is strictly increasing
whenever `n>m`. Each squared coefficient with `n>=15`, divided by
each squared coefficient with `1<=m<=14`, therefore increases with
`r`. Differentiating the quotient of the sum over `n>=15` by the sum
over `1<=m<=14` gives a sum of these positive cross-products.
The series and its derivative converge locally uniformly by the
positive Bessel series. This proves the asserted decreasing finite/full
fraction in (7).

The positive logarithm series gives

\[
\log36=4\log2+2\log(3/2)
>4\frac{56}{81}+2\frac25
=\frac{1444}{405}>\frac72.
\tag{11}
\]

Thus `6 beta_N>84`. At the fixed rational argument `r=84`, exact
rational Bessel-series enclosures give

\[
\begin{aligned}
\frac{829428305570219195560332}{10^{24}}
&<\frac{\displaystyle\sum_{n=1}^{14}(2nI_n(84)/84)^2}
{I_1(168)/84}\\
&<\frac{829428305570219195560333}{10^{24}}
<\frac{121}{144}.
\end{aligned}
\tag{12}
\]

The accompanying exact script `verify_full_degree_staple_norm.py` proves
(12) with 256 positive terms for each Bessel function and rational
geometric bounds on its remaining terms. It uses no floating-point
operation. The numerator uses upper endpoints and the denominator
uses a lower endpoint for the final strict upper bound.

Combining (7)--(12), then taking positive square roots, proves

\[
e^{-6\beta_N}
\left[\sum_{n=1}^{14}
\left(\frac{2nI_n(6\beta_N)}{6\beta_N}\right)^2\right]^{1/2}
<\frac{11}{12}a_6
\quad\text{for every original }N.
\tag{13}
\]

## 3. Complete finite-character source contraction over the batch

The product of six original plaquette factors differs from its complete
finite-character product by at most `6q` in uniform norm. The induced
linear functional on the complete polynomial space therefore differs
by norm at most `6q`, since normalized Haar measure has mass one.
Equations (2) and the original radial series give `a_6>=N^{-24}`.
Hence the finite-character functional on each selected link obeys

\[
\frac{11}{12}a_6+6q
<\left(\frac{11}{12}+6N^{-104}\right)a_6
<\left(\frac{11}{12}+\frac1{48}\right)a_6
=\frac{15}{16}a_6.
\tag{14}
\]

At fixed unselected links, the complete source belongs to the tensor
product of the full degree-thirteen spaces on the selected links.
Its coefficients can couple all these variables. The selected-link
integration functional is the tensor product of the separate
functionals, because no plaquette contains two selected links.
Its norm is bounded by the product of (14). This assertion requires
no factorization of the source coefficients or Pfaffian.
The finite weight on the `4N^4` remaining plaquettes has modulus at
most `(1-q)^{4N^4}<=1`. Integrating the remaining links, and applying
Cauchy--Schwarz only after the complete conditional contraction, gives

\[
\boxed{
\frac{|\widehat c_2^{\mathrm{char},J}(m)|}
{\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\rm Haar}}}
<\left(\frac{15}{16}\right)^{N^4/3}a_6^{N^4/3}.}
\tag{15}
\]

The strict inequality follows from the strict factor bounds and the
strictly positive actual source second moment. Every coherent clover
corner, complementary Pfaffian coefficient, and spinor output remains
inside that moment and the finite character center.

## 4. All-period comparison with the actual grouped scalar budget

For the same actual tail, the first nonnegative term in the grouped
budget, equation (8) of
[contracted_gauge_remainder.md](../tail/contracted_gauge_remainder.md), is

\[
\big[1-(1-q)^{4N^4}\big]a_6^{N^4/3}
\ge q\,a_6^{N^4/3}.
\tag{16}
\]

The elementary integral for the logarithm gives
`log(16/15)>1/16`. Also `log N<N` and
`N^3/48>=36^3/48=972>276`. Therefore

\[
\frac{N^4}{3}\log\frac{16}{15}
>\frac{N^4}{48}>276\log N,
\qquad
\left(\frac{15}{16}\right)^{N^4/3}<N^{-276}<q.
\tag{17}
\]

Combining (15)--(17) proves, for every original mass and period,

\[
\boxed{
\widehat c_2^{\mathrm{char},J}(m)
-\big[1-(1-q)^{4N^4}\big]a_6^{N^4/3}
\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\rm Haar}}<0.}
\tag{18}
\]

The entire grouped budget has a further nonnegative term. Thus its
proposed lower current margin is also strictly negative, uniformly
on the prescribed mass window and all `3|N`, `N>=36`.

Equation (16) is a lower bound on a displayed **upper error budget**,
not on the actual signed character integration error. This distinction
is necessary: the complete signed remainder, including its mixed
terms, may have much smaller contractions with the actual source.
No sign or nonvanishing conclusion for the physical numerator or
determinant follows from (18). Nor does (18) exclude a larger cutoff,
a different valid error bound, or a complete source-matched contraction.

## 5. Scope and remaining task

The extension proves that both the original uniform scalar-tail test
and its grouped scalar Haar-norm improvement fail at the inherited
cutoff for every original period. The latter previously had only an
asymptotic obstruction at `beta_N>=1024`.

It does not compute the original character center or the actual Haar
source second moment. It does not lower-bound the true signed error,
establish a same-mass numerator bracket, exclude a determinant zero,
or construct an admissible small-ratio family. The unweighted
error-Gram cancellation supplies no physical mixed-center identity.
The two independent physical histories remain independent, and their
exact normalization remains `(Z_N c_2)^2`.

A useful next calculation must retain the complete source dependence
of the remainder before bounding it. In particular the exact
source-sector contractions and the three signed terms of the
source-weighted error square are unaffected by this obstruction.
No completion increment is justified. The direct Ward branch and
ledger remain unchanged at reviewed score `1011/25=40.44`.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_audit`.
