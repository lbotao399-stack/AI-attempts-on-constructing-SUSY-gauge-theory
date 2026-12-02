# Original colour–Majorana contraction and spatial transport leakage

2 December 2026. Human operator: 李博滔 / Li Botao. Author: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/transverse_physical_bound`. Task `cliff40-16`,
Issue 150, original Wilson–Majorana B08.3.3, existing PR292. Scientific
input: `4c0b7dd456020c8b721e2b034e493e4e83934808`. Live instruction input:
`496b64b7c802cf87e13431a8b22630ea45a352a2`; the coordinator checks the live
ownership, November source program and unchanged acceptance. The root
independently supplied the contact comparison constants thirteen and
fifty-two and the sharper spatial Wilson comparison below. Distinct
internal AI review is recorded separately.

The [native heavy identity][native], Section 4, already identifies
spatial summation by parts as the source-rewriting route. The full
canonical factor, coherent orders, marked padding and general
log-convexity are also inherited. The new bounds evaluate the actual
colour-contracted CAR square, its spatial transport constants and
the resulting same-period marked endpoints. The root contributed
the sharper derivative endpoint optimization below.

**Proved result.** Spatial summation moves the original shifted gluino
onto its real adjoint curvature coefficient before the complete coherent
source map. The actual colour-contracted, four-output source then has an
exact full-Fock CAR square. This gives contact bounds and an actual
two-arc marked-source bound with the original period and physical
partition. No auxiliary fundamental tensor replaces the colour–fermion
contraction. The final comparison with the original full-current Ward
weight or electric determinant remains explicit and unproved.

## 1. Original source and exact canonical frame

Keep the complete original spatial sum, all `6 N^3` canonical modes,
all four spinor outputs and every original link. At the requested
parameters,

\[
m=-\frac12,\qquad \beta=4\log N,\qquad 3\mid N,\quad N\ge36,
\qquad t=N/3.
\tag{1}
\]

The [canonical factor][connection], equations (1) and (6), and the
[complete source map][source], equations (4), (8), (9), and (22), give

\[
\begin{aligned}
F_m^{\mathrm{can}}&=LL^\dagger,\\
L&=e^{-c^TA_{\mathrm{can}}c/2}
       (\det B_m)^{1/2}\Gamma(B_m^{-1/2}),\\
B_m&=(1+m)I+W_s,\qquad 0\le W_s\le6I,\\
L^{-1}F_m^{\mathrm{can}}[\lambda]L^{-\dagger}
&=\binom{\epsilon[(B_m^{-1/2}c)^\dagger]^T}{B_m^{-1/2}c}.
\end{aligned}
\tag{2}
\]

The last equality uses the exact two orders `c F_m^can` and
`F_m^can c^dagger`. Its transpose forms the creator spinor column;
it does not reverse the Fock order. The annihilation exponential
commutes with the entire annihilator column. Its pairing contribution
therefore disappears from this balanced *linear* source exactly;
the full density and pairing remain in `L`, the transfer, and all arcs.
No derivative of the density has been replaced by a derivative of this
linear row.

The [complete response theorem][response], equations (21)–(23),
pins the same canonical density, number matrix and complete source
normalization; no new mass- or coupling-dependent source factor
is introduced here.

The full unitary frame change is `(F_m^can)^(-1/2)L`. Conjugate the
whole transfer, both arcs and every source by it. In this frame the
original transfer is `sqrt(v)L^dagger K sqrt(v)L`. We keep the existing
letter `T` for this unitarily equivalent full operator. The gauge
constraint, physical trace and scalar readouts are unchanged.

The inherited source symbol `widehat(chi^B)` will mean the original
complete magnetic source in this frame:

\[
\widehat{\chi^B}_a
=L^{-1}F_m^{\mathrm{can}}
 \left[\sum_x\sum_{i<j,k}
       (\gamma^{ij})_{ab}F_{ij}^k(x)\lambda_b^k(x)\right]L^{-\dagger}.
\tag{3}
\]

The curvature in (3) is exactly the four-leaf spatial clover of
[the original current][current], equation (4), with coefficient `1/8`
and both orientations of every leaf. Its real adjoint components are
defined by the original `F_ij=F_ij^k T_k`, `T_k=-i sigma_k/2`.
When a matrix such as `B_m^(-1)` acts on `F_ij` below, the entire
site–colour coefficient vector is used. It is the spin-independent
spatial matrix from (2); no site or colour is selected.

## 2. Move a spatially shifted gluino inside its original contraction

For an original spatial direction `l`, `T_l` is the full real orthogonal
adjoint covariant shift. The periodic spatial sum gives the exact
polynomial equality, with the original output index left open,

\[
\boxed{
\sum_{x,k}[\gamma(F^k(x))\gamma_l]_{ab}
               (T_l\lambda_b)^k(x)
=\sum_{x,k}[\gamma((T_l^\dagger F)^k(x))\gamma_l]_{ab}
               \lambda_b^k(x).}
\tag{4}
\]

Orthogonality of `Ad U_(x,l)` moves that matrix to the curvature,
and the change of variable `x` to `x+l` moves the complete spatial
sum. The fixed Clifford matrix stays in its original order. This is
proved on the full field polynomial before the coherent map; it does
not multiply separately mapped coincident fields.

Thus a single spatial shifted-gluino difference is represented by
the curvature coefficient `(T_l^dagger-I)F` with the same `gamma_l`
on its right. For a spatial two-form,
`gamma(F) gamma_l = gamma_l[gamma_l gamma(F) gamma_l]`.
The conjugation only changes the signs of the spatial planes
containing `l`; it preserves their complete coefficient square. The
remaining left multiplication by `gamma_l` is unitary and interchanges
the two original reader weights because it anticommutes with `gamma_0`.

The original product-rule defect in [current], equation (8), has an
additional exact spatial-sum cancellation. Keeping its fixed Clifford
matrices and both forward and backward terms,

\[
\begin{aligned}
&\sum_{x,k}[\gamma(((T_l-I)F)^k(x))\gamma_l]_{ab}
                          ((T_l-I)\lambda_b)^k(x)\\
&\quad=\sum_{x,k}[\gamma(((T_l^\dagger-I)F)^k(x))\gamma_l]_{ab}
                          ((T_l^\dagger-I)\lambda_b)^k(x),
\end{aligned}
\tag{5}
\]

since both full coefficient products equal `2I-T_l-T_l^dagger`.
Their difference in that defect is therefore exactly zero. This
uses the unweighted whole spatial sum, or zero spatial momentum.
A nonconstant spatial test introduces its own difference terms.

Equation (4) is a polynomial identity for any covariant curvature.
The single-slice application of (2)–(3) below requires its coefficient
to live on that slice. Purely spatial clovers satisfy this requirement.
A temporal clover or a temporal shifted gluino retains its full
multi-slice strip; neither is identified with (3).

## 3. Exact complete colour–fermion CAR square

At each original gauge configuration, both complete coherent orders in
(2) give

\[
\boxed{
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
=\sum_a\widehat{\chi^B}_a(\widehat{\chi^B}_a)^\dagger
=2\sum_{i<j}F_{ij}^T B_m^{-1}F_{ij}\ I.}
\tag{6}
\]

Here the identity acts on the entire original Fock space. This is
the square of the original colour contraction, not the auxiliary
trace of `F tensor chi`.

For completeness, use the native spin frame of [density], equation
(18). Each spatial Clifford plane is `diag(i sigma_l,i sigma_l)`.
The identity `(i sigma_l)epsilon=epsilon overline(i sigma_l)` pairs
the complete creator block with the adjoint of the complete
annihilation block. Summing both blocks gives their CAR
anticommutators. The exact CAR in (2) have coefficient
`B_m^(-1)` in site–colour space and the two-spin identity. The complete
spin trace `tr_2(sigma_l sigma_r)=2 delta_lr` then cancels the
cross-plane terms and proves (6). All offsite and off-diagonal colour
entries of `B_m^(-1)` remain. This calculation holds with nonzero
complex pairing in the original full density.

At (1), `I/2<=B_m<=13I/2`. Consequently (6) gives the pointwise
full-Fock bounds

\[
\frac4{13}\sum_{x,i<j,k}(F_{ij}^k(x))^2I
\le\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
\le4\sum_{x,i<j,k}(F_{ij}^k(x))^2I
=16\sum_{x,i<j}\tfrac12\operatorname{tr}_{\mathbf2}
                     (F_{ij}^\dagger F_{ij})(x)I.
\tag{7}
\]

There is no additional factor nine for summing the three magnetic
planes in (7); their full four-spinor cross terms were evaluated in
(6). All four-leaf clovers remain in each curvature coefficient.

For any real gauge-covariant coefficient in place of `F`, the same
CAR calculation holds. A full orthogonal adjoint spatial coefficient
transport preserves the sum of its squared real components. Thus
the right side of (6), with that transported coefficient, is at most
thirteen times the original right side of (6). The complete forward
difference costs fifty-two; the centered difference costs thirteen:

\[
\begin{aligned}
2\sum_{i<j}(T_lF_{ij})^TB_m^{-1}(T_lF_{ij})
&\le13\left[2\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\right],\\
2\sum_{i<j}((T_l-I)F_{ij})^TB_m^{-1}((T_l-I)F_{ij})
&\le52\left[2\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\right],\\
2\sum_{i<j}(\nabla_l^cF_{ij})^TB_m^{-1}(\nabla_l^cF_{ij})
&\le13\left[2\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\right].
\end{aligned}
\tag{8}
\]

These use the exact norms `||T_l||=1`, `||T_l-I||<=2` and
`||(T_l-T_l^dagger)/2||<=1`, followed by the two spectral endpoints
of `B_m^(-1)`. No commutation of `B_m` with `T_l` is assumed.
For the original spatial Wilson operator, its exact commutation with
`B_m=(1+m)I+W_s` gives the sharper comparison

\[
2\sum_{i<j}(W_sF_{ij})^TB_m^{-1}(W_sF_{ij})
\le36\left[2\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\right].
\tag{9}
\]

Equations (8)–(9) compare complete *contact forms*. They do not claim
the corresponding comparison of sources with a transfer between them.

## 4. Original Ward weight without a hidden conditioning ratio

Freeze the inherited Ward readers at the original `t=N/3`. As in
[the original transverse criterion][null], assume
`G_+>=|partial_0^c c_1|`, `G_+>0`. The full positive semidefinite
reader weight is `G_+I+(partial_0^c c_1)gamma_0`.

For (3), the exact weighted contact operator remains

\[
\begin{aligned}
&\sum_{a,b}(\widehat{\chi^B}_a)^\dagger
 [G_+I+(\partial_0^c c_1)\gamma_0]_{ab}\widehat{\chi^B}_b\\
&\quad=2G_+\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\ I
 +(\partial_0^c c_1)\sum_{a,b}(\widehat{\chi^B}_a)^\dagger
                       (\gamma_0)_{ab}\widehat{\chi^B}_b.
\end{aligned}
\tag{10}
\]

The second term is a complete scalar-plus-number quadratic in the
native magnetic frame. It does not vanish by a colour trace or by
CAR. Its full operator lies between the two explicit bounds

\[
\begin{aligned}
&2(G_+-|\partial_0^c c_1|)
       \sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\ I\\
&\quad\le
\sum_{a,b}(\widehat{\chi^B}_a)^\dagger
 [G_+I+(\partial_0^c c_1)\gamma_0]_{ab}\widehat{\chi^B}_b\\
&\quad\le
2(G_++|\partial_0^c c_1|)
       \sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\ I.
\end{aligned}
\tag{11}
\]

All four outputs occur in (10)–(11). A left `gamma_l` in (4)
changes the sign of the `gamma_0` term exactly. Retaining (10)
requires no division by `G_+-|partial_0^c c_1|`; in particular it
also covers a nonzero semidefinite weight. Comparing two *different*
weighted contact sources solely through (8) would generally require
both endpoints in (11). Such a conditioning ratio is not silently
set to one.

## 5. Actual original marked two-arc bound

The [source-plane theorem][plane], equation (5), fixes the magnetic
mark as `M_g K vF_m^can[sum_x chi^B]K M_g`. In the complete canonical
frame of Section 1 it is therefore exactly

\[
T_{\chi^B_a}=T\widehat{\chi^B}_aT.
\tag{12}
\]

The same identity holds for each real, gauge-invariant spatial
coefficient source identified in (4). There is no intermediate
physical projection between coloured pieces: the contraction is
completed first. That full source preserves the physical Hilbert
space.

Insert (12) into the original two-arc form. Combining only adjacent
transfer powers, then using cyclicity, gives

\[
\begin{aligned}
&\sum_{a,b}Q_{ab}\operatorname{Tr}_{\rm phys}
 [T^{N-t-2}T_{\chi^B_a}^{\dagger}T^{t-2}T_{\chi^B_b}]\\
&\quad=\sum_{a,b}Q_{ab}\operatorname{Tr}_{\rm phys}
 [T^{N-t}(\widehat{\chi^B}_a)^\dagger T^t\widehat{\chi^B}_b],
\qquad Q=G_+I+(\partial_0^c c_1)\gamma_0.
\end{aligned}
\tag{13}
\]

Here `Q` is precisely the existing Ward weight, written only to keep
the two complete source orders legible. All other symbols retain
their original meaning. The two powers in the last line sum to `N`,
and the divisor is the same `N^3 Z_N` as the original current.

The complete original adjunction is
`(widehat(chi^B)_a)^dagger=(-C gamma_0)_(ab)widehat(chi^B)_b`.
Its real unitary row matrix anticommutes with `gamma_0`. Thus the
two endpoint values of (13), at separations zero and `N`, are the
two actual positive contact traces with the plus and minus Ward
weights. The positive transfer spectral sum is log convex in the
separation. Applying the same complete-spectrum argument as
[the temporal transport theorem][transport], now between these
contact endpoints, proves at `t=N/3`

\[
\boxed{\begin{aligned}
&\frac1{N^3Z_N}\sum_{a,b}Q_{ab}\operatorname{Tr}_{\rm phys}
 [T^{N-t-2}T_{\chi^B_a}^{\dagger}T^{t-2}T_{\chi^B_b}]\\
&\quad\le\frac1{N^3Z_N}
\left\{\operatorname{Tr}_{\rm phys}T^N
 \sum_{a,b}(\widehat{\chi^B}_a)^\dagger
 [G_+I+(\partial_0^c c_1)\gamma_0]_{ab}\widehat{\chi^B}_b
\right\}^{2/3}\\
&\qquad\quad\times
\left\{\operatorname{Tr}_{\rm phys}T^N
 \sum_{a,b}(\widehat{\chi^B}_a)^\dagger
 [G_+I-(\partial_0^c c_1)\gamma_0]_{ab}\widehat{\chi^B}_b
\right\}^{1/3}.
\end{aligned}}
\tag{14}
\]

Zero endpoint values follow by continuity. Every term in the complete
spectral sum is retained. Formula (14) never commutes the scalar in
(6) through an intervening transfer. The full-Fock CAR calculation
is performed first; the already invariant result is then inserted
in the original physical trace.

These endpoint products are Hilbert-space operator products. They
are not declared equal to the coherent image of a coincident bare
Grassmann product. The original separated marked sources and their
coherent contact rules remain those of [source], equations (8)–(10).

In the unweighted case, both endpoints equal the same exact CAR
trace. Consequently the actual marked source satisfies

\[
\boxed{
\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\rm phys}
 [T^{N-t-2}T_{\chi^B_a}^{\dagger}T^{t-2}T_{\chi^B_a}]
\le\frac2{N^3Z_N}\operatorname{Tr}_{\rm phys}
 \left[T^N\sum_{i<j}F_{ij}^TB_m^{-1}F_{ij}\right].}
\tag{15}
\]

Replacing its coefficient by the complete forward transport difference
identified in (4) gives an actual marked leakage bound of fifty-two
times the right side of (15). A single transported coefficient costs
thirteen, a centered difference thirteen, and `W_sF` thirty-six.
For the original positive Ward weight, a scalar upper version costs
the additional displayed factor `G_++|partial_0^c c_1|`; alternatively
retain both exact weighted endpoints in (14). The left `gamma_l`
from (4) swaps those endpoints. These are original marked-source
estimates with all four outputs, both arcs and the same physical
partition, not statements about an auxiliary tensor column.

The exact clover normalization gives a numerical bound without any
unknown contact expectation. Each full clover has fundamental norm
at most `(1/8) times 4 times 2=1`. Therefore

\[
\sum_{x,i<j,k}(F_{ij}^k(x))^2\le12N^3.
\tag{16}
\]

The same unweighted interpolation holds at every separation between
zero and `N`. Equations (7), (15), and (16) give the following actual
marked readings, each divided by the unchanged `N^3Z_N`:

| Complete spatial coefficient in the original colour–fermion source | Upper bound for its marked squared norm |
|---|---:|
| Original clover `F` | `48` |
| Orthogonal adjoint coefficient transport `T_l F` | `48` |
| Centered difference `nabla_l^c F` | `48` |
| Full forward difference `(T_l-I)F` | `192` |
| Original spatial Wilson coefficient `W_sF` | `1728/13` |

The first four bounds use respectively the coefficient-square factors
one, one, one and four before the upper bound `B_m^(-1)<=2I`.
For the last bound, the exact scalar function
`2w^2/(1/2+w)` is increasing on `0<=w<=6`; its maximum is `144/13`.
Multiplying by (16) gives `1728N^3/13` before normalization. Each bound
includes all three original spatial planes through the CAR identity,
without a further triangle factor. In the original Ward norm multiply
these scalar bounds by `G_++|partial_0^c c_1|`, or retain (14).

The entire original-clock magnetic heavy residual also has an explicit
bound. The [magnetic residual theorem][magnetic], equation (2), keeps
its actual four-step derivative. On each complete ordered transfer
pair this derivative has multiplier
`sinh(log(lambda_r/lambda_s))`. Substitute the smaller divided by
the larger eigenvalue into the polynomial maximized below.
Since `t>=12` and `N-t>=t`,

\[
\begin{aligned}
&\lambda_r^{\,t}\lambda_s^{\,N-t}
 \sinh^2\!\left(\log\frac{\lambda_r}{\lambda_s}\right)\\
&\quad\le(\lambda_r^N+\lambda_s^N)
       \max_{0\le x\le1}\frac14x^{10}(1-x^2)^2,\\
\max_{0\le x\le1}\frac14x^{10}(1-x^2)^2
&=\frac14\left(\frac57\right)^5\left(\frac27\right)^2
 =\frac{3125}{823543}.
\end{aligned}
\tag{17}
\]

The scalar maximum occurs at `x^2=5/7`; differentiating the displayed
polynomial proves it, including both zero endpoints. Summing every
ordered pair multiplies the maximum by the two exact CAR endpoints,
each at most forty-eight. Hence, in the original normalized forms,

\[
\boxed{\begin{aligned}
\|\partial_0^c\chi^B\|_t^2
&\le96\frac{3125}{823543}
 =\frac{300000}{823543},\\
\left\|\partial_0^c\chi^B-\frac34\gamma_0\chi^B
\right\|_{t,\,G_+I+(\partial_0^c c_1)\gamma_0}^{\,2}
&\le(G_++|\partial_0^c c_1|)
 \left(\sqrt{\frac{300000}{823543}}+3\sqrt3\right)^2.
\end{aligned}}
\tag{18}
\]

The second line uses the full magnetic-source bound forty-eight,
unitarity of `gamma_0`, and the triangle inequality for the two complete
columns. The derivative clock stays `t=N/3`. By the exact magnetic
identity, this is a bound on its *whole* spatial-density and
transported-curvature combination, including their interference;
it is not a separate estimate of either constituent. The bound is
absolute in the original normalized reading. No division by the
full-current signal or electric determinant has been paid.

## 6. Connection to the complete transport residual and remaining gap

The [full-density identity][density], equations (8), (13)–(17), keeps
the differentiated density, spatial Wilson/pairing terms and both
original coherent orders inside the complete colour contraction.
The adjacent spectral-leakage calculation applies its transfer
multiplier only after that contraction. Equations (4), (6) and (14)
do not supply a separate scalar replacement for one differentiated
constituent of that identity. A cubic density term remains the full
mapped cubic term with its original contacts.

In particular the right side of (15) is a contact expectation in the
original period-`N` vacuum state. It has not been bounded by the
long-distance full-current square `W` or by
`det[G_+G+(partial_0^c c_1)H]/W`. Dividing by either denominator
without proving that comparison leaves it explicitly in the bound.
Likewise (8) is not a factor-fifty-two comparison of two different
marked two-arc norms. Such a claim would exchange the order of the
contact interpolation and the desired original-current comparison.

The physical conclusion proved here is the exact original spatial
source identification and its same-period marked bound. Temporal
source placement, the complete differentiated/cubic contributions,
the required reader slope, and the original negative numerator sign
remain separate requirements. No change to the score or criterion
is requested.

## Verification and immutable inputs

The accompanying exact verifier retains the full sixty-four states
of six canonical modes, a non-diagonal real number matrix, complex
pairing, both coherent orders and all four output spinors. It checks
the literal Gaussian factor and source map before the CAR identity,
the complete weighted contact forms, real adjoint coefficient
transport, original spatial summation, marked padding and both
weighted contact endpoints. These finite matrices test the stated
algebra; the proofs above establish the displayed general bounds.
No interacting gauge quadrature, full physical sign or Lean
verification is inferred from them.

From this directory, with the ten immutable inputs under `source-cache`,
the author replay is

```sh
python3 -I -B verify_original_color_fermion_contraction.py --source-cache source-cache --output original_color_fermion_receipt.json
```

It passes **254 exact assertions**, including thirty byte-count,
SHA-256 and Git-blob checks. The receipt binds the final proof,
verifier and source-manifest bytes. The marked derivative bound
is checked both by its exact scalar maximum and by the complete
ordered-pair sums of the finite full-state fixtures.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[connection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[transport]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/temporal_source_transport/complete_current_forward_transport.md
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
[response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_running_domain/response/polynomial_full_current_response.md
[native]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
[magnetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/initial_transverse_clock/original_clock_magnetic_residual.md
