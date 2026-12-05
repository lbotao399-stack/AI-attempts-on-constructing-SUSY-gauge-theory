# Complete magnetic CAR bounds for the differentiated canonical density

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/vacuum_margin`.
The root supplied the instruction to use the complete four-output CAR square;
`/root/overlap_audit` identified its immutable source. This is authorship
coordination, not independent review.

The new conclusions are the relative equal-cut bounds (5), (8), and (10).
They use the original Wilson measure and every original Fock coordinate.
The canonical factor, source map, connection bound, and magnetic CAR square
are inherited inputs, explicitly identified below. No score claim is made.

## 1. Full original factor and magnetic source

Use the notation and entire canonical frame of
[the original colour–fermion contraction][car], equations (2), (3), and (6).
At the actual endpoint,

\[
m=-\frac12,\qquad \frac12 I\le B_m\le\frac{13}{2}I,
\qquad
F_m^{\mathrm{can}}=LL^\dagger,
\qquad
L=e^{-c^TA_{\mathrm{can}}c/2}
       (\det B_m)^{1/2}\Gamma(B_m^{-1/2}).                 \tag{1}
\]

The column `c` contains all `6N^3` canonical annihilators and `Gamma`
contains every exterior degree. The original output index `a` remains
the complete four-spinor index. The original complete magnetic polynomial
is `chi^B_a`; its balanced image is

\[
\widehat{\chi^B}_a
 =L^{-1}F_m^{\mathrm{can}}[\chi^B_a]L^{-\dagger},
\qquad
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
 =\sum_a\widehat{\chi^B}_a(\widehat{\chi^B}_a)^\dagger
 =2\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\,I.                 \tag{2}
\]

The right side is scalar on the full Fock space. It retains all offsite
and off-diagonal colour entries of `B_m^{-1}`. It is not the coherent
image of a product of separately mapped Grassmann sources.

Let `D` be one original two-incident Haar derivative. The
[canonical electric connection][connection], equations (2)–(10), proves

\[
\begin{aligned}
L^{-1}(DL)
={}&\frac12\operatorname{tr}(B_m^{-1}DB_m)I
 +c^\dagger B_m^{1/2}(DB_m^{-1/2})c\\
&-\frac12c^TB_m^{-T/2}(DA_{\mathrm{can}})B_m^{-1/2}c,
\\
\|DB_m\|_1&\le8,\qquad \|DA_{\mathrm{can}}\|_1\le8,
\\
\left\|\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}\right\|
&\le8.                                                   \tag{3}
\end{aligned}
\]

The norm with subscript one is the sum of the singular values on the
complete one-particle space. The un-subscripted norms are operator norms
on their displayed full spaces. The last line is the entire quadratic
Fock connection, including its number and pairing terms.

## 2. Complete connection products at the same cut

The following elementary argument applies to every full Fock multiplication
operator whose norm is at most eight, including the last line of (3).
For that operator, denoted by its already explicit expression rather than
an additional source coordinate, (2) gives

\[
\begin{aligned}
&\sum_a
 \left(\widehat{\chi^B}_a
       \frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}\right)^\dagger
 \left(\widehat{\chi^B}_a
       \frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}\right)
\\
&\qquad\le64\sum_a(\widehat{\chi^B}_a)^\dagger
                         \widehat{\chi^B}_a .             \tag{4}
\end{aligned}
\]

Indeed the sum between the two connection factors is exactly the scalar
in (2), so it commutes with the connection. With the connection on the
left, use its positive square bounded by `64 I` first. Both arguments
also apply to the adjoint products. The triangle inequality on the
direct sum of all four outputs therefore proves

\[
\begin{aligned}
&\sum_a\left|
 \frac1\beta\left[
 \frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}
                       \widehat{\chi^B}_a
 \ \mathbin{\pm}\ 
 \widehat{\chi^B}_a
 \frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}
 \right]\right|^2
\\
&\qquad\le\frac{256}{\beta^2}
                 \sum_a(\widehat{\chi^B}_a)^\dagger
                              \widehat{\chi^B}_a.          \tag{5}
\end{aligned}
\]

Here `|operator|^2` means its adjoint times itself. The same bound holds
for twice either ordered product divided by `beta`, and for the reversed
adjoint products. The plus case retains its complete cubic terms. No
identity for a single output row was assumed.

## 3. Differentiate the entire density before estimating

The exact Sylvester formula in the connection input is

\[
B_m^{1/2}(DB_m^{-1/2})
=-\int_0^\infty e^{-sB_m^{1/2}}(DB_m)
               B_m^{-1/2}e^{-sB_m^{1/2}}\,ds.
\]

It gives both

\[
\|B_m^{1/2}(DB_m^{-1/2})\|\le\|DB_m\|\le8,
\qquad
\|B_m^{1/2}(DB_m^{-1/2})\|_1\le\|DB_m\|_1\le8.       \tag{6}
\]

The scalar, number, and pairing terms in (3) consequently have norms
at most eight each. For the pairing term, the full two-mode pairing
normal form bounds its norm by one half of the coefficient trace norm;
`||B_m^{-1/2}||^2<=2`. Thus

\[
\|L^{-1}(DL)\|\le24.                                    \tag{7}
\]

In the derivative of the balanced linear source, first hold the actual
clover coefficient fixed. Its only frame derivative replaces
`B_m^{-1/2}` by `DB_m^{-1/2}` in both original coherent orders.
The same complete spinor CAR calculation as in (2) then yields

\[
\begin{aligned}
\sum_a\left|(D\widehat{\chi^B}_a)_{F_{ij}\,\mathrm{fixed}}\right|^2
&=2\sum_{i<j}F_{ij}^T
 (DB_m^{-1/2})(DB_m^{-1/2})^TF_{ij}\,I\\
&\le64\left[2\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\right]I.
                                                               \tag{8}
\end{aligned}
\]

The last step follows by inserting `B_m^{-1/2}B_m^{1/2}` before
`DB_m^{-1/2}` and using (6). The source-frame derivative has not been
substituted for the derivative of the complete density.

For that complete derivative, let `D chi^B_a` mean differentiation of
its original curvature coefficient with the original Grassmann field
held fixed. Direct differentiation of
`F_m^{can}[chi^B_a]=L widehat(chi^B)_a L^dagger` gives the exact ordered
identity

\[
\begin{aligned}
&L^{-1}\left\{
 D\bigl(F_m^{\mathrm{can}}[\chi^B_a]\bigr)
       -F_m^{\mathrm{can}}[D\chi^B_a]\right\}L^{-\dagger}\\
&\quad=(L^{-1}DL)\widehat{\chi^B}_a
 +(D\widehat{\chi^B}_a)_{F_{ij}\,\mathrm{fixed}}
 +\widehat{\chi^B}_a(L^{-1}DL)^\dagger .                  \tag{9}
\end{aligned}
\]

The first and last terms contain the full scalar, number, and pairing
derivatives. Their products with the linear source include every cubic
term. Equations (2), (7), and (8), followed by the four-output triangle
inequality, now prove

\[
\boxed{\begin{aligned}
&\sum_a\left|
 L^{-1}\left\{
 D\bigl(F_m^{\mathrm{can}}[\chi^B_a]\bigr)
       -F_m^{\mathrm{can}}[D\chi^B_a]\right\}L^{-\dagger}
 \right|^2\\
&\qquad\le(24+8+24)^2
             \sum_a(\widehat{\chi^B}_a)^\dagger
                          \widehat{\chi^B}_a
 =3136\sum_a(\widehat{\chi^B}_a)^\dagger
                          \widehat{\chi^B}_a .
\end{aligned}}                                                \tag{10}
\]

The reversed adjoint-product bound is identical. For one original bond,
the inherited trace-norm budgets are four rather than eight. Every
constant in (7)–(9) is halved and (10) becomes `784`.

Inserting the original `1/beta` multiplies (10) by `1/beta^2`.
On `beta=4 log N`, (5) and (10) have the exact factors
`16/(log N)^2` and `196/(log N)^2`. All constants are independent of
the original volume. Zero clover configurations are included: both
sides of these density-only bounds then vanish.

## 4. Original normalization and the precise remaining placement

All preceding statements are positive full-space operator inequalities
at the same gauge and temporal cut. Taking their expectation in the
original positive normalized physical thermal state preserves them.
This does not require a pointwise positive signed Wilson Pfaffian.
An individually charged Haar derivative can be evaluated into the full
kinematic space for these squared forms. A physical marked operator
requires its complete original invariant contraction.

The original separated magnetic mark is
`T_(chi^B_a)=T widehat(chi^B)_a T`. Its reading contains an intervening
`T^t`. None of (4)–(10) commutes a connection through that transfer.
The source input's contact-to-two-arc interpolation can bound a fully
invariant daughter by its two actual contact endpoints, but those
endpoints have not been compared to the long-distance full-current
Ward weight. Different Haar derivatives attached to different source
terms also retain their complete coefficient sum; they are not one
common connection in (4).

The subtracted term in (9) is still present in the actual total
derivative. Its differentiated clover, the electric differential
source, both original thermal arcs, and the complete signed Ward
numerator require their own comparison. Thus (10) pays the complete
same-cut density daughter, including its cubic terms, without claiming
the outstanding separated-current sign or a new gate.

## Verification

`check_complete_car_density_connection.py` uses all 64 states of six
canonical modes, a non-diagonal real number matrix, a noncommuting
number tangent, complex pairing and its independent tangent, both
coherent orders, and all four original magnetic outputs. It checks the
complete Gaussian and its directly differentiated complementary minors
before verifying (9), the scalar CAR identities and the positive bounds.
This is an exact algebra replay, not an interacting gauge quadrature.
The executed replay passes 1,660 exact assertions. Its full magnetic
CAR scalar is `1175257/1312200`, and its complete frame-derivative
CAR scalar is `568092269/537477120000`.

[car]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
[connection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md
