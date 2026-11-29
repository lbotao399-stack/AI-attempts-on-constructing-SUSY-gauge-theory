# Full-transfer source absorption and the exact paired current frame

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/thermal_comparison`.
Task `cliff40-15`, Issue 149, PR 166. Immutable scientific input:
`5e49efec45e599cbc7fc8d06a092b9505f2b8b79`.

This note applies the inherited complete-source conjugation and polar
factorization to the original kinetic transfer. The half-source bound
is already present in [1, equation (17)]; the fixed-density contact is
already present in [2, section 4]. Neither is claimed as a new physical
comparison. The calculation below displays their exact full-transfer
contact and their paired norm on the same complete physical-current
column. It also records the remaining difference from the required
ordered electric-current comparison.

## 1. Complete density and the inherited sharp contact

Use the original kinetic transfer and every canonical row from [2]:

\[
T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2},\qquad
F_m^{\mathrm{can}}=(2\kappa)^{-6N^3}F_\kappa,\qquad
\kappa=\frac1{2(m+4)},\qquad |m|\le\frac1{2592}.
\tag{1}
\]

The original rows `c_r`, `1<=r<=6N^3`, enumerate all complex canonical
annihilators; this does not expand the original output spinor. Their
adjoints, all occupations, all links and all representation labels
remain. The original matrix satisfies

\[
(1+m)I\le B_m\le(m+7)I,
\qquad
\frac1{m+7}I\le B_m^{-1}\le\frac1{1+m}I.
\tag{2}
\]

For the inherited complete conjugation matrix, the upper-left block
of its inverse is exactly `B_m^{-1}` [2, equation (3)]. The complete
canonical anticommutation relations consequently give

\[
\begin{aligned}
&\left\{
(F_m^{\mathrm{can}})^{-1/2}c_r(F_m^{\mathrm{can}})^{1/2},
(F_m^{\mathrm{can}})^{1/2}c_s^\dagger(F_m^{\mathrm{can}})^{-1/2}
\right\}
=(B_m^{-1})_{rs}I,\\
&\left\{
(F_m^{\mathrm{can}})^{-1/2}c_r(F_m^{\mathrm{can}})^{1/2},
(F_m^{\mathrm{can}})^{-1/2}c_s(F_m^{\mathrm{can}})^{1/2}
\right\}=0.
\end{aligned}
\tag{3}
\]

Here the braces denote the sum of the two displayed operator orders.
For `r=s`, each summand of the first line is positive. Hence

\[
\left\|(F_m^{\mathrm{can}})^{-1/2}
c_r(F_m^{\mathrm{can}})^{1/2}\right\|
\le\frac1{\sqrt{1+m}},
\qquad
c_rF_m^{\mathrm{can}}c_r^\dagger
\le\frac{F_m^{\mathrm{can}}}{1+m}.
\tag{4}
\]

The adjoint in (3) is the balanced creator source. The distinct
conjugation `(F_m^{can})^{-1/2}c_r^dagger(F_m^{can})^{1/2}` has the
other diagonal block `B_m^T+PB_m^{-1}P^dagger`; substituting it into
(3) would change the contact. The original coherent map uses the
two orders in (3), with its original normalization and signs [1, 3].

## 2. Bounded closures through the complete transfer

Every original `c_r` commutes with K and v. Congruence of (4) gives

\[
c_rTc_r^\dagger\le\frac{T}{1+m}.
\tag{5}
\]

At fixed N, the full density and v are bounded strictly positive
multipliers on the original compact gauge configuration space. All
Wilson convolution eigenvalues are strictly positive. Thus T and K
are injective and have dense range. The polar decomposition of
`(vF_m^{can})^{1/2}K^{1/2}` has a unitary polar factor. In the
following formulas, inverse-half products initially defined on their
natural dense ranges denote their unique bounded closures. Explicitly,

\[
T^{-1/2}K^{1/2}(vF_m^{\mathrm{can}})^{1/2}
\quad\hbox{and}\quad
(vF_m^{\mathrm{can}})^{1/2}K^{1/2}T^{-1/2}
\tag{6}
\]

are mutually adjoint unitaries. This assertion uses the full kinetic
space; it does not replace a charged output by a physical state.

The exact multiplication giving the source absorption is

\[
\begin{aligned}
T^{-1/2}c_rT^{1/2}
={}&[T^{-1/2}K^{1/2}(vF_m^{\mathrm{can}})^{1/2}]\\
&\quad\cdot[(F_m^{\mathrm{can}})^{-1/2}
c_r(F_m^{\mathrm{can}})^{1/2}]\\
&\quad\cdot[(vF_m^{\mathrm{can}})^{1/2}K^{1/2}T^{-1/2}].
\end{aligned}
\tag{7}
\]

Indeed the right side before closure is
`T^{-1/2}K^{1/2}v c_rF_m^{can}K^{1/2}T^{-1/2}`,
which is `T^{-1/2}c_rTT^{-1/2}`. No factor `c_r` is moved through T.
Equations (4), (6) and (7) prove

\[
\begin{aligned}
&\left\|T^{-1/2}c_rT^{1/2}\right\|
=\left\|T^{1/2}c_r^\dagger T^{-1/2}\right\|
\le\frac1{\sqrt{1+m}}\le\sqrt{\frac{2592}{2591}},\\
&c_rT=T^{1/2}[T^{-1/2}c_rT^{1/2}]T^{1/2},\\
&Tc_r^\dagger=T^{1/2}[T^{1/2}c_r^\dagger T^{-1/2}]T^{1/2}.
\end{aligned}
\tag{8}
\]

Thus both exact coherent primitives in the original electric current
have the same explicit bound. The complete fermion density is
absorbed in its own source sandwich, not discarded or commuted past
a Haar derivative.

More generally, for every complete finite-degree source coefficient
`F_m^{can}[O]`, the identical polar multiplication gives

\[
\begin{aligned}
&T^{-1/2}[K^{1/2}vF_m^{\mathrm{can}}[\mathcal O]K^{1/2}]T^{-1/2}\\
&=[T^{-1/2}K^{1/2}(vF_m^{\mathrm{can}})^{1/2}]\\
&\qquad\cdot[(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\mathcal O](F_m^{\mathrm{can}})^{-1/2}]\\
&\qquad\cdot[(vF_m^{\mathrm{can}})^{1/2}K^{1/2}T^{-1/2}].
\end{aligned}
\tag{9}
\]

The joint source on the right is the original Berezin coefficient,
including every coincident contact, rather than the product of
separately mapped fields. Its inherited degree bounds [3, section 4]
therefore pass unchanged to the full transfer.

## 3. The transported contact and the same-current pair

Conjugating the entire identity (3) by (6), including its gauge
multiplier, yields

\[
\begin{aligned}
&\left\{T^{-1/2}c_rT^{1/2},
T^{1/2}c_s^\dagger T^{-1/2}\right\}\\
&\qquad=T^{-1/2}K^{1/2}v(B_m^{-1})_{rs}
F_m^{\mathrm{can}}K^{1/2}T^{-1/2},\\
&\left\{T^{-1/2}c_rT^{1/2},
T^{-1/2}c_sT^{1/2}\right\}=0.
\end{aligned}
\tag{10}
\]

The first line is an operator-valued contact after integration. It
is not the bare multiplier `(B_m^{-1})_{rs}`. For every original row r,

\[
\boxed{
\frac1{m+7}I
\le\left\{T^{-1/2}c_rT^{1/2},
T^{1/2}c_r^\dagger T^{-1/2}\right\}
\le\frac1{1+m}I.}
\tag{11}
\]

To apply (11), keep the original complete current and both thermal
arcs. Its positive physical normalization is the inherited identity

\[
\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0,
\qquad t=N/3.
\tag{12}
\]

The norm sums a complete physical input basis and the full kinetic
output norm. An additional colored source is allowed to leave the
physical space at the intermediate cut. Apply the two positive terms
of (11) to exactly the same column in (12). The result is

\[
\begin{aligned}
\frac{N^3Z_Nc_2(t)}{m+7}
\le\sum_a\Bigl(&
\left\|[T^{-1/2}c_rT^{1/2}]
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2\\
&+\left\|[T^{1/2}c_r^\dagger T^{-1/2}]
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2
\Bigr)
\le\frac{N^3Z_Nc_2(t)}{1+m}.
\end{aligned}
\tag{13}
\]

The equality before taking the bounds is the physical trace of the
same column's adjoint, the complete right side of (10) with `r=s`,
and that column. There is no unmarked partition ratio, transfer norm,
removed half step or changed current in (13). Uniformly on the entire
signed mass cap, division by the original denominator gives the
explicit interval

\[
\boxed{
\frac{2592}{18145}
\le
\frac{\text{the entire paired sum in (13)}}{N^3Z_Nc_2(t)}
\le\frac{2592}{2591}.}
\tag{14}
\]

The original output spinor index a is retained throughout. Summing
the full inequality over all `6N^3` canonical rows is legitimate,
with those same `6N^3` multiplying both bounds. No selection of
fermion occupations or physical gauge representations occurs.

## 4. Fractional strip and the remaining required comparison

The original `c_r` is a contraction. Operator concavity of the power
between zero and one, followed by monotonicity of that power, applies
to (5). If the real exponent s satisfies `0<s<=1/2`, this gives

\[
c_rT^{2s}c_r^\dagger
\le(c_rTc_r^\dagger)^{2s}
\le(1+m)^{-2s}T^{2s},
\qquad
\left\|T^{-s}c_rT^s\right\|\le(1+m)^{-s}.
\tag{15}
\]

At `s=0` the norm is one. Equation (15) is a strip estimate only.
Repeated conjugation would act on a transformed source instead of
the bare `c_r`; (5) cannot be reapplied without a further proof.

For the actual selected electric score word, (8) gives exactly

\[
\begin{aligned}
&T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]
(c_rT)L_e^jT^{1/2}\\
&\quad=T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]
T^{1/2}[T^{-1/2}c_rT^{1/2}]T^{1/2}L_e^jT^{1/2}.
\end{aligned}
\tag{16}
\]

This is the original ordered source with a bounded middle factor.
The creator order uses the adjoint bracket from (8). The score,
source and Haar derivative retain their original positions.

Equation (13) controls an additional balanced source acting on the
same complete-current column. In (16), by contrast, the source is
inside the electric primitive between the score and derivative.
The original physical current is a sum of electric and magnetic
primitives. Neither (11) nor (13) reverses that sum or bounds its
individual primitives by the complete sum. Its separated thermal
pairing with the remainder therefore remains to be estimated. In
particular, a weighted coefficient bound with `||T||_kin` cannot be
turned into the required current-relative estimate by (13) alone.

No endpoint numerator sign, admissible tuned mass, interacting
residual estimate or extra completion credit is asserted here.

## 5. Complete magnetic coefficients and the separated thermal cuts

The existing coefficient row `h(U)` of [2, section 4] may depend on
every original gauge link. The source coefficient, rather than the
bare row `h(U)c` moved through K, gives the exact bounded insertion

\[
\begin{aligned}
&T^{-1/2}K^{1/2}v(h(U)c)F_m^{\mathrm{can}}K^{1/2}T^{-1/2}\\
&=[T^{-1/2}K^{1/2}(vF_m^{\mathrm{can}})^{1/2}]
h(U)(F_m^{\mathrm{can}})^{-1/2}c(F_m^{\mathrm{can}})^{1/2}
[(vF_m^{\mathrm{can}})^{1/2}K^{1/2}T^{-1/2}].
\end{aligned}
\tag{17}
\]

Its adjoint is the exact creator source with `F_m^{can}(h(U)c)^dagger`
in the original middle. The anticommutator of the entire two sides
of this adjoint pair is

\[
T^{-1/2}K^{1/2}v\,h(U)B_m^{-1}h(U)^\dagger
F_m^{\mathrm{can}}K^{1/2}T^{-1/2}.
\tag{18}
\]

The two bounds of (18) are obtained by replacing
`h(U)B_m^{-1}h(U)^dagger` by `h(U)h(U)^dagger/(m+7)` and
`h(U)h(U)^dagger/(1+m)`, respectively, inside this same ordered
congruence. In particular, (18) does not replace a gauge-dependent
coefficient by a positive constant. If an original Majorana row has
both coherent families, the two diagonal contacts are `B_m^{-1}`
and `(B_m^{-1})^T`; their mixed anticommutators vanish by the second
line of (3). Thus both families and their original spinor dictionary
are retained. The argument applies to the complete original magnetic
coefficient rows. Every magnetic clover is zero when all spatial
links are the identity, so their coefficient contacts have no
pointwise positive scalar lower bound. This observation alone makes
no assertion about their gauge-integrated thermal expectation.

There is a second, independent issue at the original separated cuts.
For the complete physical anchor the exact squared norm is

\[
\sum_a\operatorname{Tr}_{\mathrm{phys}}
\left[T^{N-t-2}T_{\chi_a}^{\dagger}
T^{t-2}T_{\chi_a}\right]=N^3Z_Nc_2(t).
\tag{19}
\]

Cyclicity does not move `T^{t-2}` through either marked current.
For comparison, even the elementary balanced source in (8) has the
following separated paired word:

\[
\begin{aligned}
&\operatorname{Tr}_{\mathrm{phys}}\left[
T^{N-t}(T^{1/2}c_r^\dagger T^{-1/2})
T^t(T^{-1/2}c_rT^{1/2})\right]\\
&\quad+\operatorname{Tr}_{\mathrm{phys}}\left[
T^{N-t}(T^{-1/2}c_rT^{1/2})
T^t(T^{1/2}c_r^\dagger T^{-1/2})\right].
\end{aligned}
\tag{20}
\]

At `t=0`, (20) is precisely the contact (11) traced against `T^N`.
At the required `t=N/3`, it contains the displayed intervening
power `T^t`. The identity (10) has no such factor and supplies no
replacement for it. Both intermediate charged transfers in (20)
are the full kinetic transfer. The distinction persists before any
magnetic coefficient or electric derivative is included.

Consequently the outstanding ratio after an absolute ordered-source
bound,

\[
\frac{\|T\|_{\mathrm{kin}}^2 Z_{N-2}}
{Z_Nc_2(t)},\qquad
Z_{N-2}=\operatorname{Tr}_{\mathrm{phys}}T^{N-2},
\tag{21}
\]

is not cancelled by (13) or (18). Equation (13) starts with the
already normalized complete-current column; (21) requires comparison
of an unmarked physical thermal trace with that complete-current
column at separated cuts. An estimate that inserted (11) at a
coincident cut in place of (19) would change the observable. The
electric rows additionally contain the original Haar derivatives
and full density tangents; (17) does not turn them into multiplier
rows. These are the precise missing steps for this source-frame route.

## Immutable sources and attribution

1. `b08_running_domain/response/polynomial_full_current_response.md`,
   blob `30eacc3a0a63b289689f6081e673376358205ea8`: equations (14)--(17),
   sharp source norm, coherent ordering and the existing polar
   factorization; section 3 retains the complete thermal placement.
2. `b08_current_transport_20261129/physical/full_transfer_canonical_row_inequality.md`,
   blob `ffcab8f902879e06b6bbc01caf63acfb6e30aaf6`: equations (1)--(3),
   full conjugation blocks; section 4, the exact fixed-density CAR
   contact; section 5, the missing corrections for different rows.
3. `b08_actual_admissibility_20261128/relative/sources/source_transfer_theorem.md`,
   blob `75324f1cb1179284b54652d2eb2dc8f16e2087a5`: the complete
   finite-degree Berezin source, its adjoint and coincident contacts,
   half-conjugation and all-mode uniform source bounds.
4. `b08_current_transport_20261129/exact_kinetic_placement.md`,
   equations (11)--(13): exact `cT` and `Tc^dagger` primitives and the
   original complete physical-current denominator.

All four sources are used at the immutable input commit above. The
additional display is the full-transfer contact (10) and its exact
same-current paired application (13); the underlying source and
normalization theorems retain their original attribution.
