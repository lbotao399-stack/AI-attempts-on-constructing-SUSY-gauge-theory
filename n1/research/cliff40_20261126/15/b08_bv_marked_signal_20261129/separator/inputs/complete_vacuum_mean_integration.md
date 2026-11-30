# Exact source-invariant center sums before the squared remainder

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input: PR #231, `a00e789ab1062eeca85dc33fa8f1c42cccb71fce`,
tree `dd2d335aa89241f018e3f607e496b88f7d113a50`.

The complete selected-sign contraction identifies a large conditional
variance in the original source-weighted squared remainder. Exact
integration of source-invariant signs **before** squaring removes this
variance. The physical signed centers are unchanged. This gives a
constructive improvement of the original error bound, but does not
evaluate a physical origin-exclusion margin or numerator endpoint.

## 1. The same complete sources and the same selected batch

Retain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\qquad \beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

Use exactly the `vac` and `mark` factors and normalized sign averages
defined in [the complete contraction](../contractions/complete_electric_center_contraction.md),
equations (5)--(9). Every selected temporal link has starting spatial
coordinate sum zero modulo three. No plaquette contains two selected
links. The `mark` set contains all selected links at the four sink cuts
\(t-2,t-1,t,t+1\), and the two probe edges at times \(N-1,0\).
The remaining source-invariant signs number

\[
\frac{N^4}{3}-\frac{4N^3}{3}-2.
\tag{2}
\]

This same set is source-invariant for all six original readouts
\(\widehat c_1,\widehat c_2,\widehat s_1,\widehat s_2,
\widehat\tau_1,\widehat\tau_2\), before their gauge integrals.
The unshifted current sink uses only cuts \(t-1,t\); the complete
centered sinks use only the four displayed cuts. The complete probe
uses only the two displayed selected edges. Magnetic plaquettes contain
no temporal selected link. Every original adjoint Wilson matrix and
every complementary Pfaffian polynomial are invariant under these
center changes, also on singular retained charts. The full mass
insertions are invariant for the same reason. No leaf or spinor
contraction is replaced by a chosen numerical coefficient.

The original partition-function Pfaffian is invariant as well. Thus
the following change of integration order applies to the actual
partition function and all six complete readouts, preserving their
physical normalization. No statement of small source support is made
for an additional gauge-force or Ward-contact insertion: such an
insertion must be fully formed first, and either its exact support
must be checked or its complete source-weighted sign sum must be used.

## 2. Exact amplitudes after the finite sums

All brackets below are finite normalized sums over the `vac` signs;
they retain dependence on every remaining original link. Their exact
factorizations are

\[
\begin{aligned}
\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}
 &=\prod_{e\in\mathrm{vac}}\frac{w_e(1)+w_e(-1)}2,\\
\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}
 &=\prod_{e\in\mathrm{vac}}\frac{w_{J,e}(1)+w_{J,e}(-1)}2.
\end{aligned}
\tag{3}
\]

The factors are the six-plaquette stars of the original Wilson and
finite character weights. Formula (3) performs all signs exactly;
both sign patterns and all finite character labels remain.
Normalized product Haar is invariant under each center change, so
the complete electric amplitudes satisfy

\[
\begin{aligned}
\widehat\tau_i(m)
 &=\int dU\,\widehat\tau_i(U,m)
 \langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}w_{\mathrm{mark}},\\
\widehat\tau_i^{\mathrm{char},J}(m)
 &=\int dU\,\widehat\tau_i(U,m)
 \langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}w_{J,\mathrm{mark}},
 \qquad i=1,2.
\end{aligned}
\tag{4}
\]

The outer integral can still be written over the full original Haar
domain: its integrand is constant along the already summed finite
orbits, and the measure remains normalized. This introduces no
measure renormalization and fixes no link to the identity.

Subtracting the two exact lines in (4) gives

\[
\widehat\tau_i-\widehat\tau_i^{\mathrm{char},J}
=\int dU\,\widehat\tau_i(U,m)
\left[
\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}w_{\mathrm{mark}}
-\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}w_{J,\mathrm{mark}}
\right].
\tag{5}
\]

Every real linear combination of the two equations obeys the ordinary
Cauchy inequality on normalized Haar. The error outer product is
therefore bounded by the complete matrix

\[
\boxed{
\left[\int dU\,\widehat\tau_i(U,m)\widehat\tau_j(U,m)
\left(
\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}w_{\mathrm{mark}}
-\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}w_{J,\mathrm{mark}}
\right)^2\right]_{i,j=1,2}.}
\tag{6}
\]

This retains the three complete source products and the complete
weighted mixed coefficient \(-2\). The finite signed centers in the
inherited origin-exclusion tests are exactly the original centers.

## 3. The exact removed covariance, including its mixed term

The original nine-family matrix minus (6) is exactly

\[
\boxed{\begin{aligned}
\Bigg[\int dU\,\widehat\tau_i\widehat\tau_j\Big\{
&w_{\mathrm{mark}}^2
\big(\langle w_{\mathrm{vac}}^2\rangle_{\mathrm{vac}}
 -\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}^2\big)\\
&-2w_{\mathrm{mark}}w_{J,\mathrm{mark}}
\big(\langle w_{\mathrm{vac}}w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}
 -\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}
  \langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}\big)\\
&+w_{J,\mathrm{mark}}^2
\big(\langle w_{J,\mathrm{vac}}^2\rangle_{\mathrm{vac}}
 -\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}^2\big)
\Big\}\Bigg]_{i,j=1,2}\succeq0.
\end{aligned}}
\tag{7}
\]

The source arguments in (7) are the original \((U,m)\). For fixed
remaining links, the scalar in braces equals the finite average of

\[
\left[
(w_{\mathrm{vac}}-\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}})
 w_{\mathrm{mark}}
-(w_{J,\mathrm{vac}}-\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}})
 w_{J,\mathrm{mark}}
\right]^2.
\tag{8}
\]

It is nonnegative before the outer integration. Multiplication by the
complete two-source outer product proves (7), including the mixed
source entry. The two mixed weight averages in (7) are not equated.
Their difference is precisely part of the removed variance.

The conditional Schur lower coefficient in the contraction note
belongs to the matrix **before** this exact variance subtraction.
It therefore does not supply a lower obstruction for (6). Conversely,
(7) supplies no numerical upper bound for the remaining matrix (6).

## 4. Compatibility with the complete electric center pairing

Evaluation bars in this section mean the two-slice link change of
[the complete electric pairing](../analytic/complete_electric_center_pairing.md),
equation (2). It reverses both complete electric sources. Its changed
temporal plaquettes lie in the four marked cuts. Every `vac` star
and both factors in (3) are unchanged; the finite sign sums commute
with this link change.

Consequently (5) can equivalently be written

\[
\begin{aligned}
\widehat\tau_i-\widehat\tau_i^{\mathrm{char},J}
=\frac12\int dU\,\widehat\tau_i(U,m)\Big[
&\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}
 (w_{\mathrm{mark}}-\left.w_{\mathrm{mark}}\right|_{(2)})\\
-&\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}
 (w_{J,\mathrm{mark}}-\left.w_{J,\mathrm{mark}}\right|_{(2)})
\Big].
\end{aligned}
\tag{9}
\]

Square the entire bracket in (9), multiply by the full source-product
matrix, integrate, and divide by four. This bounds the same error
outer product. It is no larger than (6), by the exact even/odd square
identity in the pairing note. It is also no larger than that note's
paired error matrix before the `vac` sums, by (7) with
\(w_{\mathrm{mark}}\) and \(w_{J,\mathrm{mark}}\) replaced by
their respective complete odd differences and with the factor one
quarter. These comparisons retain every cross weight and every
off-diagonal source product.

The substitutions inside these error integrals are auxiliary changes
of integration variables. Products defining the physical numerator
and determinant still use two independently integrated gauge histories.
Both thermal arcs, both electric finite-character boundary terms,
all mass, force and source contacts remain. In particular the terms
with \(I_{J+1}\partial\operatorname{tr}_{(J+1)/2}\) and
\(I_{J+2}\partial\operatorname{tr}_{J/2}\) are neither equated nor
dropped. For a contact which changes source support, the exact full
conditional source-weighted amplitude must be summed before its square.

## 5. An actual finite-cutoff conditional interval

At the compatible aligned vacuum stars, each original full star has
center values \((1,36^{-48})\), and each finite star has center
values \((k_{228}(1)^6,k_{228}(-1)^6)\). There are exactly 497662
vacuum signs. Hence the ratio of the two entire vacuum means is

\[
\frac{\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}}
 {\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}}
=\left[\frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right]^{497662}.
\tag{10}
\]

The frozen 4096-bit outward endpoint intervals from the full retained
character contraction prove the following exact rational bounds:

\[
\begin{aligned}
\frac{1677341674}{10^9}
&<2^{830}\left[1-
 \frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right]
<\frac{1677341675}{10^9},\\
\frac{1592157769}{10^9}
&<2^{811}\left[1-
 \left\{\frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right\}^{497662}
 \right]
<\frac{1592157770}{10^9}.
\end{aligned}
\tag{11}
\]

For the second enclosure it is unnecessary to form the enormous exact
integer power. Bernoulli's inequality applied to the positive
single-star ratio and its inverse gives

\[
\begin{aligned}
\frac{497662\left[1-
 \frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right]}
 {1+497662\left[1-
 \frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right]}
&<1-\left[\frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right]^{497662}\\
&<497662\left[1-
 \frac{k_{228}(1)^6+k_{228}(-1)^6}{1+36^{-48}}\right].
\end{aligned}
\tag{12}
\]

Substitute the lower endpoint of the single-star deficit on the left
and its upper endpoint on the right. Exact rational
arithmetic gives the second line of (11), and therefore

\[
\boxed{2^{-811}<1-
\frac{\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}}
 {\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}}<2^{-810}.}
\tag{13}
\]

The square of this conditional relative deficit lies strictly between
\(2^{-1622}\) and \(2^{-1620}\). This replaces the large conditional
variance contribution only for the already integrated vacuum factor.
It is not the full source-weighted physical relative error. The exact
remaining amplitude difference is

\[
\begin{aligned}
&\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}w_{\mathrm{mark}}
-\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}w_{J,\mathrm{mark}}\\
&=\big(\langle w_{\mathrm{vac}}\rangle_{\mathrm{vac}}
-\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}\big)w_{\mathrm{mark}}
+\langle w_{J,\mathrm{vac}}\rangle_{\mathrm{vac}}
 (w_{\mathrm{mark}}-w_{J,\mathrm{mark}}).
\end{aligned}
\tag{14}
\]

The second term on the right of (14), its mixed product with the first
term, the complete sources and the remaining continuous gauge integration
must still be controlled. The means in (3) depend on the remaining links and cannot
be taken out of that integral or canceled against a current divisor.

## 6. Physical acceptance and executable scope

The inherited strict Wronskian still reduces a common numerator and
determinant zero to simultaneous zeros of the two complete electric
responses. Replace only the error upper matrix in that inherited test
by (6) or the fully combined matrix from (9). To exclude the origin
requires actual integrated finite signed centers and a strict negative
direction after subtracting their outer product. These values have
not been supplied here, even at \(N=36\).

The original normalized numerator and determinant remain
\(P/\widehat c_2^2\) and \(\widehat\delta/\widehat c_2^2\).
Their complete two-history error matrix still has divisor
\(\widehat c_2^4=(Z_Nc_2)^4\), with the actual full physical current.
No conditional mean or character current replaces it. All normalization
mass contacts remain. No same-mass numerator endpoint sign, determinant
margin, or original admissible small-ratio sequence is certified.
Reviewed score remains \(1011/25=40.44\); new completion credit is zero.
Direct Ward and the ledger are unchanged.

`verify_complete_vacuum_mean_integration.py` checks one primary exact
method group: the full covariance and paired covariance identities,
all three source products and all three weight coefficients, and the
actual finite-cutoff interval (11). Its endpoint input is bound to the
separately reviewed full-character receipt. It performs no remaining
gauge integral and assigns no artificial values to the source
polynomials. The read-only replay checks the frozen receipt.
