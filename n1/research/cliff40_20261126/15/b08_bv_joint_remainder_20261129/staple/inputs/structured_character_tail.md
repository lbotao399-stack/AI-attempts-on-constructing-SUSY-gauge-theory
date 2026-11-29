# Contracted SU(2) characters and a tail at the actual current

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Author: `/root/character_tail_39`. Frozen input: PR 228,
`0325a3c896573496f97788d120467392999c42d0`.

This is an exact gauge-integration method and error theorem. The complete
physical thirteen bilinears, signed endpoint centers, and determinant margin
have not been evaluated. The representation cutoff below is not a physical
mode restriction: the displayed remainder retains every omitted gauge term.
No completion increment is claimed.

## 1. The original kernel has a probability-normalized character expansion

Keep the original `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and
`beta_N=4 log N`. The complete unweighted Berezin polynomials and the thirteen
Haar bilinears have precisely the meanings in the frozen
[complete gauge error](inputs/remaining_gauge_cubature.md), Section 5.
The fine factors are recombined into those polynomials before contraction;
no inverse of a retained matrix is required.

For a nonnegative integer `n`, `tr_{n/2}(U)` means the trace of the
spin-`n/2` SU(2) representation, whose dimension is `n+1`. If
`x=tr_2(U)/2`, it is the polynomial determined by

\[
\operatorname{tr}_0(U)=1,\qquad
\operatorname{tr}_{1/2}(U)=2x,\qquad
\operatorname{tr}_{(n+1)/2}(U)
=2x\operatorname{tr}_{n/2}(U)-\operatorname{tr}_{(n-1)/2}(U).
\tag{1}
\]

The integer-order modified Bessel function used here is defined by its
convergent positive series, rather than by an asymptotic estimate:

\[
I_k(\beta)=\sum_{r=0}^{\infty}
\frac{(\beta/2)^{2r+k}}{r!(r+k)!},\qquad k=0,1,2,\ldots.
\tag{2}
\]

The exact one-plaquette Wilson kernel is

\[
e^{-\beta(1-x)}
=\sum_{n=0}^{\infty}
\frac{2(n+1)^2e^{-\beta}I_{n+1}(\beta)}{\beta}
\frac{\operatorname{tr}_{n/2}(U)}{n+1}.
\tag{3}
\]

To verify (3), write `x=cos(theta)`. Haar integration of a class function
is `2/pi` times its integral against `sin(theta)^2 dtheta` on `[0,pi]`.
The polynomial in (1) equals `sin((n+1)theta)/sin(theta)`. The coefficient
of this orthonormal character is therefore

\[
e^{-\beta}\bigl(I_n(\beta)-I_{n+2}(\beta)\bigr)
=\frac{2(n+1)e^{-\beta}}{\beta}I_{n+1}(\beta).
\tag{4}
\]

Both the Fourier integral and the last recurrence follow by expanding
`exp[(beta/2)(z+z^{-1})]`; equivalently they follow term by term from (2).
All coefficients multiplying the normalized characters in (3) are
positive and their sum is one. The sum at the identity follows either
from (3) or by telescoping (4), using
`I_0+2 sum_{k>=1} I_k=exp(beta)`. Since the absolute value of a normalized
unitary character is at most one, (3) converges uniformly and absolutely.

In this section only, `q_{N,J}` denotes the explicitly known one-plaquette
omitted coefficient mass:

\[
q_{N,J}=\sum_{n=J+1}^{\infty}
\frac{2(n+1)^2N^{-4}I_{n+1}(4\log N)}{4\log N},
\qquad 0<q_{N,J}<1.
\tag{5}
\]

Here `J` is a nonnegative representation cutoff and `e^{-beta_N}=N^{-4}`
is exact. Superscript `char,J` on an integrated readout means that the
sum in (3) is cut at `n=J` on every original plaquette. The omitted sum
is always carried as an error. The finite kernel need not be positive;
no positive-measure or positive-Pfaffian inference is made from it.

## 2. Combine the complete tensor contractions before taking absolute values

For each assignment of representation labels to the `6N^4` plaquettes,
multiply all its normalized characters by the **complete** original
Pfaffian/source polynomial and perform each original link Haar integral.
Every integrand at this stage is a finite polynomial. Quaternion moments,
or SU(2) invariant tensor contractions, calculate it exactly. The source
sum, the two spinor readouts, and the signs of the character coefficients
inside each such integral are combined before an absolute value is used.

The one-readout polynomial has degree at most thirteen in each link.
The thirteen complete Haar bilinears have degree at most twenty-six.
These are bounds on the recombined complementary Pfaffian polynomial,
including every singular retained chart. They are not bounds on a
separate rational Schur factor. A bilinear has two complete fermion copies
sharing its one auxiliary Haar history; the physical numerator and
determinant continue to have their two independent full histories.

There are useful exact local zeros. At a link, a character with label
larger than the sum of the other five incident plaquette labels plus
thirteen cannot contribute to a one-readout integral. For a full Haar
bilinear replace thirteen by twenty-six. To see this, realize the label
`n` representation as the symmetric tensor of `n` fundamental factors.
The original degree bound supplies at most thirteen, or twenty-six,
further factors. An invariant contraction must pair every factor in the
largest symmetric tensor with another tensor: contracting two of its own
indices with the invariant antisymmetric pairing is zero. The stated
inequality is necessary. A term with an odd total number of fundamental
factors on a link is likewise zero under `U -> -U`.

These zeros are applied to the **full** finite source sum. They do not
authorize deleting an adjoint current, an off-diagonal pairing, or a
thermal history. They also do not imply a global representation cutoff:
large labels can propagate around closed plaquette surfaces. In
particular a finite source polynomial does not terminate the full Wilson
gauge expansion.

The infinite character contraction is absolutely convergent before the
source-dependent signs are used: a complete finite source polynomial is
bounded on the compact link space, and the positive coefficient masses
sum to one. Thus interchange of the original Haar integrations and the
character sum is justified. No universal cubature degree enters this
construction.

## 3. Shared signed error at the original actual-current normalization

The finite one-history weight has absolute value at most
`(1-q_{N,J})^(6N^4)`. Its difference from the full weight has absolute
value at most `1-(1-q_{N,J})^(6N^4)`, because these are respectively the
retained and omitted positive **coefficient** masses in (3). The same
argument with the two independent histories gives

\[
\left|w(U_1)w(U_2)-w^{\mathrm{char},J}(U_1)
w^{\mathrm{char},J}(U_2)\right|
\le 1-(1-q_{N,J})^{12N^4}.
\tag{6}
\]

Here the second term on the left is the product of the two finite
weights. The finite centers are products of their separate integrals,
not a same-history replacement. Applying ordinary Haar Cauchy–Schwarz
to this weight difference and to the complete two-history source
polynomials proves

\[
\begin{pmatrix}
(P-P^{\mathrm{char},J})/(Z_Nc_2)^2\\
(\widehat\delta-\widehat\delta^{\mathrm{char},J})/(Z_Nc_2)^2
\end{pmatrix}
\begin{pmatrix}
(P-P^{\mathrm{char},J})/(Z_Nc_2)^2&
(\widehat\delta-\widehat\delta^{\mathrm{char},J})/(Z_Nc_2)^2
\end{pmatrix}
\preceq
\frac{[1-(1-q_{N,J})^{12N^4}]^2}{(Z_Nc_2)^4}
\mathcal K^{\mathrm{Haar}}.
\tag{7}
\]

The complete signed matrix `mathcal K^{Haar}` is exactly (12b)–(12d) of
the pinned input. Its thirteen reusable bilinears and its signed
off-diagonal are unchanged. Neither a positive finite kernel nor
positivity of the physical Pfaffian is needed in (7).
The two-history character remainder is invariant under exchanging its
histories. Therefore the companion exact
[history-pairing identity](../orientation/pointwise_reality_and_history_pairing.md)
allows its fully contracted `mathcal K^{Haar,paired}` in place of
`mathcal K^{Haar}` throughout (7). Its off-diagonal cancellation is proved
from the original source center charges before this bound is applied;
it is not an absolute-value replacement or a diagonal-positivity claim.

The actual-current normalization can be certified from the **same**
thirteen bilinears. One of their six diagonal entries gives

\[
\left|\widehat c_2-\widehat c_2^{\mathrm{char},J}\right|
\le[1-(1-q_{N,J})^{6N^4}]
\sqrt{\langle|\widehat c_2(U)|^2\rangle_{\mathrm{Haar}}}.
\tag{8}
\]

Consequently, if the calculated real current center minus the right
side of (8) is positive, it is a certified lower bound for the original
`Z_N c_2`. Substituting this lower bound only on the right side of (7)
closes a numerical normalized enclosure. The original exact denominator
on the left does not change. This uses no inherited absolute lower bound.
For the numerator-zero determinant test one can equivalently multiply
(7) by `(Z_Nc_2)^4` and use the two raw centers and their shared error
matrix; the common exact positive denominator cancels.

Equations (7) and (8) state an actual stopping test, not its successful
execution on the original lattice. Without their thirteen integrated
bilinears and the signed centers, a small value of the scalar character
tail does not prove a small normalized error.

## 4. A rigorously small scalar tail on the prescribed trajectory

For `n=J+2`, positivity of (2) gives

\[
\frac{I_{n+1}(\beta)}{I_n(\beta)}
\le\frac{\beta}{2(n+1)},\qquad
I_n(\beta)\le\frac{(\beta/2)^n}{n!}
\exp\!\left(\frac{\beta^2}{4(n+1)}\right).
\tag{9}
\]

The second inequality uses `(n+r)! >= n!(n+1)^r` term by term.
The ratio of successive omitted coefficient masses in (5) is at most
`beta(n+1)/(2n^2)`, and this bound decreases as `n` increases. If it is
less than one, the exact scalar tail obeys

\[
q_{N,J}\le
\frac{2n^2 N^{-4}}{\beta_N}
\frac{(\beta_N/2)^n}{n!}
\frac{\exp[\beta_N^2/(4(n+1))]}
 {1-\beta_N(n+1)/(2n^2)},\qquad n=J+2.
\tag{10}
\]

Take the explicitly trajectory-dependent cutoff

\[
J=\lceil64\log N\rceil-2.
\tag{11}
\]

Then `16 beta_N <= n <= 17 beta_N`, and
`beta_N(n+1)/(2n^2) <= 17/512 < 1/16`. Since `e<3`,
`n! >= (n/e)^n`, `log 8>2`, and `beta_N<=N` for `N>=36`,

\[
\begin{aligned}
q_{N,J}
&<\frac{32\cdot289}{15}\,\beta_N\,
 N^{-4}N^{1/16}8^{-n}\\
&<\frac{9248}{15}\,N\,N^{-63/16}N^{-128}\\
&\le N^{-2063/16}<N^{-128}.
\end{aligned}
\tag{12}
\]

The last weak inequality uses `9248/15 <= N^2`, valid for `N>=36`.
Bernoulli's inequality now gives the completely uniform raw bound

\[
1-(1-q_{N,J})^{12N^4}
\le12N^4q_{N,J}<12N^{-124}\le N^{-123}.
\tag{13}
\]

At the first permitted period `N=36`, (11) is exactly `J=228`.
The proof does not use a small-coupling expansion or a generic value of
`K_0`. It is an actual `beta_N=4 log N` bound. Its consequence for (7) is
still multiplied by the **actual**
`mathcal K^{Haar}/(Z_N c_2)^4`; no uniform control of that matrix is proved
here. The full tensor contraction remains large, and neither the cutoff
nor the finite method check below constitutes a speedup claim.

## 5. The finite character force defect is an explicit boundary term

Write the finite single-plaquette kernel explicitly as

\[
\sum_{n=0}^J\frac{2(n+1)e^{-\beta}I_{n+1}(\beta)}{\beta}
\operatorname{tr}_{n/2}(U).
\]

Its derivative with respect to `x=tr_2(U)/2`, minus `beta` times itself,
is exactly

\[
-e^{-\beta}\left[
 I_{J+1}(\beta)\frac{d}{dx}\operatorname{tr}_{(J+1)/2}(U)
+I_{J+2}(\beta)\frac{d}{dx}\operatorname{tr}_{J/2}(U)
\right].
\tag{14}
\]

Indeed, differentiating (1) gives
`d tr_{n/2}/dx = 2 sum_{r=n-1,n-3,...>=0}(r+1) tr_{r/2}`.
Inserting (4), the resulting Bessel differences telescope. The two
unpaired boundary terms are precisely (14).

For an original left-invariant link derivative `X`, multiply (14) by
`Xx_p`, multiply by all other finite plaquette kernels, and sum over the
six plaquettes containing that link. This is the **complete**
`Xw^{char,J}-beta sum_p(Xx_p)w^{char,J}`. It must be included in the
finite Ward integration by parts. The full source derivatives, the
point-split cubic insertion, and the Pfaffian derivatives remain in
addition to this gauge-weight term.

For a unit original color generator, `|Xx_p|<=1/2`. Equation (1), or
its trigonometric form, gives

\[
\left|\frac{d}{dx}\operatorname{tr}_{n/2}(U)\right|
\le\frac{n(n+1)(n+2)}3.
\tag{15}
\]

Thus the first-derivative error in the full one-history weight is at
most

\[
\begin{aligned}
3\beta_N[1-(1-q_{N,J})^{6N^4}]
&+N^{-4}(1-q_{N,J})^{6N^4-1}\bigl[
(J+1)(J+2)(J+3)I_{J+1}(\beta_N)\\
&\hspace{42mm}+J(J+1)(J+2)I_{J+2}(\beta_N)\bigr].
\end{aligned}
\tag{16}
\]

For the first term use the exact full-weight force identity and (6)
with one history. For the second use (14), (15), six incident
plaquettes, and the retained coefficient mass for every other factor.
Further ordered gauge contacts are obtained by differentiating the
displayed finite expression itself; they are not silently dropped.

The character coefficients are independent of the bare mass. Therefore
all mass derivatives insert the original full even source `Sigma`
before integration. They retain the complete four- and six-fermion
contact families. Their gauge degree bounds are unchanged. If derivative
error norms are needed, their additional complete bilinears must actually
be contracted; their cost is not counted as free reuse of the thirteen
zeroth-order bilinears. Normalization derivatives retain, for example,

\[
\partial_m\frac{P}{\widehat c_2^2}
=\frac{\partial_m P}{\widehat c_2^2}
-\frac{2P\,\partial_m\widehat c_2}{\widehat c_2^3}.
\tag{17}
\]

## 6. An executed complete local-polynomial check

The companion [exact tensor fixture](../tensor/structured_haar.py) keeps
all twelve fine Majorana coordinates, the complete Pfaffian, all four
spinor outputs and the full four-leaf clover-form boundary rows. Its
boundary holonomies are assigned auxiliary data; they are **not** an
embedding of the original separated thermal lattice. In the following
table the row labels refer exclusively to its six `fixture_` outputs.
No physical source readout is replaced by them.

After exact Haar contraction, the only nonzero class-character
coefficients of these complete polynomials are the following. Column
`n` means the integral of the full displayed fixture polynomial times
`tr_{n/2}(U)`.

| Complete fixture output | `n=0` | `n=2` | `n=4` | `n=6` |
| --- | ---: | ---: | ---: | ---: |
| `fixture_c1` | `2020/3` | `-4114/15` | `346/15` | `512/105` |
| `fixture_c2` | `8609/3` | `-19351/15` | `203` | `-31/15` |
| `fixture_s1` | `305/6` | `-2313/10` | `3697/30` | `-1251/70` |
| `fixture_s2` | `-11417/6` | `55967/30` | `-6563/10` | `14989/210` |
| `fixture_tau1` | `-1193/12` | `1387/20` | `-29/20` | `-1523/420` |
| `fixture_tau2` | `4357/4` | `3421/20` | `-14141/60` | `15601/420` |

All higher character coefficients vanish exactly. Averaging a degree-six
quaternion polynomial over rotations of its three spatial coordinates
gives a polynomial in `q_0` of degree at most six: each even transverse
moment supplies a power of `1-q_0^2`. The orthogonal character polynomials
in (1) then give the stated finite support. This is exact one-link Haar
integration, not a numerical tail estimate. Weighting the same fixture by
`exp[-beta_36(1-q_0)]`, each row is evaluated by multiplying column `n`
by `2(n+1)36^-4 I_{n+1}(beta_36)/beta_36` and summing its four signed
entries. For example its complete second current integral is exactly

\[
\frac{2\,36^{-4}}{4\log36}
\left[
\frac{8609}{3}I_1(4\log36)
-\frac{19351}{5}I_3(4\log36)
+1015I_5(4\log36)
-\frac{217}{15}I_7(4\log36)
\right].
\tag{18}
\]

The same calculation evaluates **all thirteen** complete local
bilinears. Each has exactly seven nonzero class coefficients, at
`n=0,2,4,6,8,10,12`. Thus their 91 signed rational coefficients and the
24 source coefficients reuse seven Bessel coefficients. The complete
91 coefficients, all nineteen weighted interval results, and the input
fixture hash are retained in
[the exact certificate](structured_character_certificate.json).
There is no cubature evaluation. The finite local work does not establish
a speedup for the full lattice.

The interval arithmetic uses only rational numbers. The identity
`4 log36 = 16 log2 + 8 log(3/2)` is enclosed by the positive `atanh`
series with its geometric remainder. Equation (2) is then bounded
term by term at the two rational endpoints, with its omitted positive
series bounded by the decreasing term ratio. All signs below are
therefore certified. With the common denominator `10^18`, the six
weighted source results lie in the following intervals:

| Complete fixture output | Integer lower endpoint | Integer upper endpoint |
| --- | ---: | ---: |
| `fixture_c1` | 1598289613218870249 | 1598289613218870250 |
| `fixture_c2` | 5669057519323773448 | 5669057519323773449 |
| `fixture_s1` | -3305330057459482307 | -3305330057459482306 |
| `fixture_s2` | 14205550884194561773 | 14205550884194561774 |
| `fixture_tau1` | 698546086063892085 | 698546086063892086 |
| `fixture_tau2` | 14622580094982163779 | 14622580094982163780 |

The auxiliary two-history numerator lies in
`[58255685476088850300,58255685476088850301]/10^18`; its auxiliary
determinant lies in
`[19411019942476294331,19411019942476294332]/10^18`. These are products
of separate complete one-link integrals. The source and bilinear
contractions retain their signed cancellations; for example both the
`s2,s1` and `tau1,tau2` weighted bilinears are strictly negative.
Their auxiliary numerator-to-determinant ratio is strictly between three
and four; even this auxiliary calculation is not a small-residual result.

The actual-current stopping test also succeeds for this **one-link**
auxiliary measure: cutoff `J=15` and its full `c2,c2` Haar bilinear give
a lower bound `3395058227371511712/10^18` for that same auxiliary current.
The physical exponent `6N^4` is not replaced by one: this check concerns
the explicitly declared one-kernel fixture. Conversely the finite
bandwidth in this fixture cannot be applied to the coupled physical
plaquette network, where adjacent characters can carry arbitrarily
large labels through a link. No physical endpoint evidence or small
physical ratio is inferred from these numbers.

## 7. Scope

The new results are the exact character tensor organization, the shared
actual-current stopping test (7)–(8), the trajectory-specific scalar tail
(11)–(13), and the two-boundary-term force identity (14). The original
Pfaffian polynomial, all source contacts, both independent histories and
the signed off-diagonal remain present.

An actual same-mass physical signed center, determinant exclusion, or
bound forcing `N |P/hat delta| -> 0` has not been obtained. The representation
tail alone does not supply the missing full current-normalized matrix.
The reviewed score remains `40.44`.
