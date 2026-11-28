# A finite relative-shape target for the original massive Ward endpoints

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, /root.
27 November 2026, America/Los_Angeles. Issue 149, task cliff40-15,
original Wilson–Majorana B08.3. Input:
47c86c54fef029f2fd68d024d02c39a605bd7459.

This is a conditional certificate with explicit rational margins.
The complete fixed-mass reference limits used to choose its target are
proved separately in [the reference calculation](reference/fixed_mass_reference_endpoints.md).
No physical current is replaced by a reference current, and no
positive-coupling comparison is asserted.

## 1. The original quantities and the choice of normalization

Use exactly the original complete readouts c1,c2,tau1,tau2,s1,s2, with
the original full probe, centered time difference, all clover leaves,
one adjoint Majorana field, and signed physical normalization. Their
physical Ward determinant and mass are

\[
\delta=c_1\tau_2-c_2\tau_1,\qquad
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{\delta}
            =\frac{P}{\widehat\delta}.
\tag{1}
\]

The last equality uses precisely the original independent products of
integrated amplitudes, with
\(\widehat\delta=Z_N^2\delta\). No two histories are identified.
The accepted complete-current theorem supplies \(c_2>0\) on the
original signed cap.

Fix \(0<|m|\le1/2592\), \(t=N/3\), \(3\mid N\), and \(N\ge36\).
The positive number \(\sinh|\log(1+m)|\) is explicit:

\[
\sinh|\log(1+m)|
=\left|\frac{m(2+m)}{2(1+m)}\right|>0.
\tag{2}
\]

In the next display \(q=|x|\), with the complete nonzero spatial lattice
\(x\in2\pi\mathbb Z^3\setminus\{0\}\). The function G is the same
periodic boson kernel as in the source proof, evaluated at \(u=1/3\):

\[
G=\frac{e^{-q/3}+e^{-2q/3}}{2q(1-e^{-q})}.
\tag{3}
\]

Every sum below means this entire lattice sum. It converges and is
strictly positive. The ordered complete reference theorem gives

\[
\lim_{N\to\infty}\lim_{g\downarrow0}
\begin{pmatrix}
c_1/c_2\\
\tau_1/[c_2\sinh|\log(1+m)|]\\
\tau_2/[c_2\sinh|\log(1+m)|]\\
s_1/[c_2\sinh|\log(1+m)|]\\
s_2/[c_2\sinh|\log(1+m)|]
\end{pmatrix}
=
\begin{pmatrix}
-\dfrac{m}{|m|}\dfrac{6}{18+24\sum_xq^2G}\\[3pt]
-\dfrac{12+12\sum_xq^2G}{18+24\sum_xq^2G}\\[3pt]
\dfrac{m}{|m|}\dfrac{12+12\sum_xq^2G}{18+24\sum_xq^2G}\\[3pt]
\dfrac{6}{18+24\sum_xq^2G}\\[3pt]
-\dfrac{m}{|m|}
\end{pmatrix}.
\tag{4}
\]

These are the existing scalar readouts after full spinor contraction,
not a change of the spinor source. Division by the actual \(c_2>0\)
removes one common amplitude factor and leaves (1) unchanged.
It does not assert that the interacting signal has the bare
reference exponential \(e^{-N|\log(1+m)|/3}\). In particular an additive
interaction correction to the decay rate need not be small after
multiplication by N for this certificate to apply.

## 2. Explicit hypothesis at an actual physical point

Suppose that at an actual complete original point \((N,m,g)\), each
of the five entries on the left of (4) differs from the corresponding
right entry by at most \(1/32\). The hypotheses are applied to the
actual fully integrated ratios. They are not inferred from absolute
source upper bounds.

For either sign of m, the conclusion is

\[
\boxed{
\frac{\delta}{c_2^2\sinh|\log(1+m)|}
\ge\frac{3511}{9216}>0,
\qquad
\frac{m}{|m|}
\frac{s_2\tau_1-s_1\tau_2}{c_2^2\sinh^2|\log(1+m)|}
\ge\frac{1655}{4608}>0.}
\tag{5}
\]

More usefully, the original mass satisfies the simple two-sided bound

\[
\boxed{
\frac12\sinh|\log(1+m)|
\le\frac{m}{|m|}\mathfrak m
\le2\sinh|\log(1+m)|.}
\tag{6}
\]

Thus the hypothesis proves the sign and regularity of the original
mass at that physical point. It does not assume a bound on the
unnormalized determinant or on its possibly very small signal.

## 3. Complete error calculation

The reference determinant after division by
\(c_2^2\sinh|\log(1+m)|\), and the correspondingly signed reference
numerator after division by
\(c_2^2\sinh^2|\log(1+m)|\), both equal

\[
\frac12\left[1-
\left(\frac6{18+24\sum_xq^2G}\right)^2\right].
\tag{7}
\]

Because the full sum is positive,

\[
0<\frac6{18+24\sum_xq^2G}<\frac13,\qquad
\frac49\le
\frac12\left[1-
\left(\frac6{18+24\sum_xq^2G}\right)^2\right]
\le\frac12.
\tag{8}
\]

The non-strict endpoints in (8) are used to keep every bound rational
and independent of the value of the convergent sum.
The exact identity

\[
\frac{12+12\sum_xq^2G}{18+24\sum_xq^2G}
=\frac12\left(1+\frac6{18+24\sum_xq^2G}\right)
\tag{9}
\]

keeps all reference coefficients in the error bound.

The determinant is the product of the first and third normalized
entries minus the second. Each of its two linear error contributions
from the product, its quadratic contribution, and the error in the
second entry are retained. Their sum is at most

\[
\frac1{32}\left[
\frac12\left(1+\frac6{18+24\sum_xq^2G}\right)
+\frac6{18+24\sum_xq^2G}+1\right]
+\frac1{32^2}
\le\frac1{16}+\frac1{1024}
=\frac{65}{1024}.
\tag{10}
\]

The signed numerator is the fifth entry times the second minus
the fourth times the third, followed by the original sign \(m/|m|\).
Keeping all four linear and both quadratic errors gives

\[
\begin{aligned}
&\frac1{32}\left[
1+\frac12\left(1+\frac6{18+24\sum_xq^2G}\right)
+\frac6{18+24\sum_xq^2G}
+\frac12\left(1+\frac6{18+24\sum_xq^2G}\right)\right]
+\frac2{32^2}\\
&\hspace{20pt}\le
\frac1{12}+\frac1{512}
=\frac{131}{1536}.
\end{aligned}
\tag{11}
\]

Equations (8)--(11) prove (5) through the exact subtractions

\[
\frac49-\frac{65}{1024}=\frac{3511}{9216},\qquad
\frac49-\frac{131}{1536}=\frac{1655}{4608}.
\tag{12}
\]

To prove (6), twice the signed numerator minus the determinant is,
in the same normalized units, at least

\[
\frac49-2\frac{131}{1536}-\frac{65}{1024}
=\frac{1939}{9216}>0.
\tag{13}
\]

Twice the determinant minus the signed numerator is at least

\[
\frac49-2\frac{65}{1024}-\frac{131}{1536}
=\frac{535}{2304}>0.
\tag{14}
\]

Division by the strictly positive determinant in (5) yields exactly
the lower and upper bounds (6).

## 4. Rational margins at the original cap endpoints

At the two original endpoints the complete reference mass limits are

\[
\frac{(1/2592)(2+1/2592)}{2(1+1/2592)}
=\frac{5185}{13442112},\qquad
\frac{(-1/2592)(2-1/2592)}{2(1-1/2592)}
=-\frac{5183}{13431744}.
\tag{15}
\]

Thus if the actual ratio hypotheses hold at these endpoints,

\[
\boxed{
\mathfrak m_N(1/2592,g)
\ge\frac{5185}{26884224}>0,\qquad
\mathfrak m_N(-1/2592,g)
\le-\frac{5183}{26863488}<0.}
\tag{16}
\]

Their precision is independent of \(1/N\).
The ordered reference theorem ensures that its five ratios are within
\(1/64\) of (4), at both endpoints, for all sufficiently large N.
An actual-to-reference ratio comparison within \(1/64\), at those same
N and the prescribed coupling, would then imply the displayed
\(1/32\) hypothesis by the ordinary triangle inequality.
No such actual comparison is proved here.

The positive endpoint determinant signs also give opposite endpoint
signs for the complete unnormalized numerator P. Its continuity then
gives a zero of P inside the cap. An admissible original root still
requires \(\widehat\delta\ne0\) there. The preceding common-zero theorem
identifies the exact remaining test:

\[
P=0,\quad \widehat\delta\ne0
\quad\Longleftrightarrow\quad
P=0,\quad(\tau_1,\tau_2)\ne(0,0).
\tag{17}
\]

Endpoint signs alone do not exclude an inadmissible common zero.
The two original identities, all complete source terms and the
cubic Ward defect remain in (17). No new bounded-mixing or uniqueness
requirement is imposed on B08.3.

## 5. Scope

The reference limits and finite reference determinant bound are
unconditional statements within their stated ordered/reference scope.
Equations (5), (6), and (16) are conditional, explicit actual-model
certificates. They do not prove their actual ratio hypotheses.

What remains for B08.3 is an actual comparison or another source of
signs/residual witnesses at \(g_N^2=1/\log N\), together with admissibility
of a crossing or the allowed nearby small-residual alternative.
The whole interacting current signal need not stay close to its
bare reference magnitude; only the stated ratios enter this route.
The full N=36 interacting integral has not been evaluated.
No score, criterion, source normalization, or regulator is changed.
