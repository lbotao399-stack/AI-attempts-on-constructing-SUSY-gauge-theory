# Actual normalized October gauge derivatives with all Majorana sources

Task: Issue 119 continuation, `october-route-w5-soul-step`.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`body_soul` agent. Date: 25 November 2026.
Input main: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
Branch coordinated by the root: `work/119-october-conditional-measure`.
This is a written analytic theorem with separate finite controls, not a
Lean proof or an assertion of the complete W5 supplier.

## 1. Inherited objects and the result

Keep the actual W1/W5 law, with all original normalization factors:

\[
 \nu_V(dU)=
 \frac{K^{\rm g}(U,V)\rho_k(U)f_k(U)}{\rho_{k-1}(V)}\,dU,
 \qquad E_{k-1}(V,\chi,\eta,J)=\int\nu_V(dU)R_k(U,\chi,\eta,J).
 \tag{1}
\]

The incoming body `rho_k f_k` is positive almost everywhere and has a
positive finite integral, as required for this normalized step. All claims
about the actual law below use these hypotheses explicitly. Its positivity
is not proved from the bosonic kernel alone. The physical source weights
and complete even-algebra norm are exactly W5 equations (2)--(4):

\[
 |F|_{h,\rho}=\sum_{I,A,\alpha}
 h^{|I|}\rho^{A+\alpha}|F_{I,A,\alpha}|.
 \tag{2}
\]

All twelve Majorana coordinates per site, all original odd source tags,
commuting source tags, contact terms and saturated coefficients are retained.
Finiteness of the complete weighted coefficient integral is required when
the source family is infinite. No norm counting only selected components
is used.

`S`, `likelihood`, `prediction`, `noise`, `penaltyZ`, `price`, `colorMat`,
`increment`, and `leftDerivs` retain their literal October meanings. In
particular, `S.patch.L` can be any admissible patch length. There is no
ratio-three hypothesis in Sections 1--5 and 7. The source defines

\[
\begin{aligned}
 K^{\rm g}(U,V)
 &=\sum_{t:S.\mathrm{Choices}}S.\mathrm{likelihood}(U,t)
       S.\mathrm{noise}_\beta(S.\mathrm{prediction}(U,t),V),\\
 S.\mathrm{noise}_\beta(Q,V)
 &=\prod_b S.\mathrm{penaltyZ}(\beta)^{-1}
       \exp[-\beta S.\mathrm{kernel.penalty}\,
                   G.\mathrm{price}(V_bQ_b^{-1})],\\
 G.\mathrm{price}(g)&=1-\tfrac12\operatorname{Re}\operatorname{tr}g
       \quad\hbox{for the inherited defining representation of }SU(2).
\end{aligned}
\tag{3}
\]

The tag weights are nonnegative and sum to one at every `U`. They include
the actual site and bond choices, unused tags, branch tests and masses.
The strict positivity of `S.kernel.penalty` is the inherited
`KernelChoices.penalty_pos` hypothesis in `YM/RG/Patch.lean`.

The result proved here is that the actual normalized map (1) has explicit
ordered coarse-gauge response formulas, an analytic neighbourhood with a
period-independent radius in the displayed sum of direction norms, and
complete-source derivative bounds. Finite changes on a fixed set of coarse
bonds obey a period-independent comparison. The proof differentiates the
actual normalized law, including its denominator. It does not assume
spatial mixing of that law.

The term *tagged expectation* below denotes only the exact lift of (1):

\[
 \mathbb E^{\rm tag}_{\nu_V}F
 =\frac{1}{\rho_{k-1}(V)}
   \sum_t\int dU\,\rho_k(U)f_k(U)
     S.\mathrm{likelihood}(U,t)
     S.\mathrm{noise}_\beta(S.\mathrm{prediction}(U,t),V)F(U,t).
 \tag{4}
\]

This is a probability expectation whose `U` marginal is exactly (1).
It does not replace the measure, choose new tags, or renormalize sources.
The ordinary cumulant of its arguments is the finite signed partition sum

\[
 \operatorname{cum}^{\rm tag}_{\nu_V}(F_0,\ldots,F_p)
 =\sum_{\pi\vdash\{0,\ldots,p\}}
 (-1)^{|\pi|-1}(|\pi|-1)!
 \prod_{B\in\pi}\mathbb E^{\rm tag}_{\nu_V}
                       \prod_{i\in B}F_i.
 \tag{5}
\]

All arguments are scalar or even elements of the complete joint algebra,
so the products in this formula are defined without discarding their
internal exterior signs. Equation (5) is the same signed cancellation
used by the inherited connected expansion, now for this actual law.

## 2. Exact local score insertions, with the original derivative order

`leftDerivs(F,[A_1,...,A_m],V)` means the recursion in `Masks.lean`:
the first direction differentiates the result for the remaining list.
Consequently the product chart for this ordered derivative is

\[
 V_b(z)=e^{z_m\,G.\mathrm{colorMat}(A_{m,b})}
       \cdots e^{z_1\,G.\mathrm{colorMat}(A_{1,b})}V_b.
 \tag{6}
\]

One mixed derivative in every parameter gives the ordered derivative at
zero. Parameters commute; the matrix factors in (6) are never commuted.
For a nonempty increasing sublist `i_1<...<i_s`, direct differentiation of
(3) gives

\[
\begin{aligned}
 &\mathrm{leftDerivs}\!\left(
     \log S.\mathrm{noise}_\beta(S.\mathrm{prediction}(U,t),\cdot),
     [A_{i_1},\ldots,A_{i_s}],V\right)\\
 &=\frac{\beta S.\mathrm{kernel.penalty}}2
    \sum_b\operatorname{Re}\operatorname{tr}\!\left[
     G.\mathrm{colorMat}(A_{i_s,b})\cdots
     G.\mathrm{colorMat}(A_{i_1,b})
     V_b(S.\mathrm{prediction}(U,t)_b)^{-1}\right].
\end{aligned}
\tag{7}
\]

The sign is positive. The logarithmic noise contains the constant term
`-beta*penalty` and the positive trace term. Its Haar normalizing factor is
independent of `V` and has zero derivative. The factors `rho_k f_k` and
`likelihood` are also independent of `V`; no regularity in `U` is assumed
or introduced by this differentiation.

In the inherited `SU(2)` color metric `-tr(XY)/2`,
`||colorMat(A)||_op=||A||`. Since the remaining matrix in each trace is
unitary, (7) has the exact majorant

\[
 \left|\mathrm{leftDerivs}(\log\mathrm{noise},[A_{i_1},\ldots,A_{i_s}],V)\right|
 \le\beta S.\mathrm{kernel.penalty}
          \sum_b\prod_{r=1}^s\|A_{i_r,b}\|
 \le\beta S.\mathrm{kernel.penalty}
          \prod_{r=1}^s\sum_b\|A_{i_r,b}\|.
 \tag{8}
\]

Here and below `beta>0`; at `beta=0` the law is independent of `V` and all
positive-order responses of `V`-independent amplitudes vanish.

Each summand in (7) has the *actual* prediction dependence. Under the
source's `Branches` hypothesis, `Emblems.choices` in `Reach.lean` proves
that it is unchanged when the two endpoint site tags and the bond tag are
held and `U` agrees in the original parent-distance neighbourhood of
radius `predReach(S.patch)+1` about the bond origin. Its coarse-field read
is just `V_b`. Thus the inserted observable is genuinely local on this
joint configuration/tag space, including the source's full prediction
footprint. This does not assert that its expectation has the same support.

## 3. The normalized denominator cancels disconnected responses exactly

For a `V`-independent complete observable `F(U,t)`, the first derivative is

\[
\begin{aligned}
 \mathrm{leftDerivs}(\mathbb E^{\rm tag}_{\nu_\cdot}F,[A],V)
 ={}&\mathbb E^{\rm tag}_{\nu_V}
             [F\,\mathrm{leftDerivs}(\log\mathrm{noise},[A],V)]\\
 &-\mathbb E^{\rm tag}_{\nu_V}F\,
       \mathbb E^{\rm tag}_{\nu_V}
             \mathrm{leftDerivs}(\log\mathrm{noise},[A],V).
\end{aligned}
\tag{9}
\]

This follows by differentiating both the numerator in (4) and its scalar
denominator. In particular it is not the uncentered first term alone.

For the complete ordered list, the exact formula is

\[
\boxed{\quad
 \mathrm{leftDerivs}(\mathbb E^{\rm tag}_{\nu_\cdot}F,\ell,V)
 =\sum_{\pi\vdash\{1,\ldots,m\}}
  \operatorname{cum}^{\rm tag}_{\nu_V}\!\left(
   F,\bigl(\mathrm{leftDerivs}(\log\mathrm{noise},\ell|_B,V)
                                                \bigr)_{B\in\pi}\right).
 \quad}
\tag{10}
\]

The sublists preserve their original order. Repeated directions and
coincident bonds remain; they are not restricted to distinct insertions.
For an explicitly `V`-dependent amplitude whose ordered derivatives
through order `m` have a common integrable majorant in the complete norm
in a neighbourhood of `V`, the corresponding formula is

\[
 \sum_{I\subseteq\{1,\ldots,m\}}
 \sum_{\pi\vdash I^c}
 \operatorname{cum}^{\rm tag}_{\nu_V}\!\left(
  \mathrm{leftDerivs}(F,\ell|_I,V),
  \bigl(\mathrm{leftDerivs}(\log\mathrm{noise},\ell|_B,V)
                                                    \bigr)_{B\in\pi}\right),
 \tag{11}
\]

where the zero-score cumulant is the expectation of its sole argument.
Thus an extracted `V`-dependent reference factor is differentiated too.

For a direct proof, differentiate the signed partition definition (5).
A derivative can hit an argument, or the common probability density.
The argument terms are cumulants with that argument differentiated.
The density/denominator terms combine into one cumulant with an additional
first score argument: expanding (5), a partition with that score alone
has coefficient opposite to the differentiated denominator contribution.
The remaining partitions place it in each existing moment block. This
gives

\[
 D_A\operatorname{cum}(F_0,\ldots,F_p)
 =\sum_{i=0}^p\operatorname{cum}(F_0,\ldots,D_AF_i,\ldots,F_p)
   +\operatorname{cum}(F_0,\ldots,F_p,D_A\log\mathrm{noise}).
 \tag{12}
\]

Induction inserts the next derivative either in a unique existing block
or in a new singleton block. Those are precisely all partitions in
(10)--(11), once each. This proves the formula without commuting the
left-link derivatives. The analytic domination needed for its use under
the actual integral is proved next.

## 4. An actual period-independent complex neighbourhood and jet bound

For real compact `SU(2)` matrices, the defining trace is real. Its
matrix-polynomial extension `1-tr(g)/2` gives the holomorphic continuation
used in (3); no real-part operation is applied to the complex variables.
For the chart (6), write the noise ratio directly, before any integration:

\[
 \frac{S.\mathrm{noise}_\beta(Q,V(z))}{S.\mathrm{noise}_\beta(Q,V)}
 =\exp\left[\frac{\beta S.\mathrm{kernel.penalty}}2
           \sum_b\operatorname{tr}((V_b(z)-V_b)Q_b^{-1})\right].
 \tag{13}
\]

The exponential series, unitary norm and product expansion give

\[
\begin{aligned}
 \frac12\left|\operatorname{tr}((V_b(z)-V_b)Q_b^{-1})\right|
 &\le e^{\sum_i|z_i|\|A_{i,b}\|}-1,\\
 \sum_b(e^{\sum_i|z_i|\|A_{i,b}\|}-1)
 &\le e^{\sum_i|z_i|\sum_b\|A_{i,b}\|}-1.
\end{aligned}
\tag{14}
\]

The last inequality follows by expanding the product
`prod_b(1+(exp(s_b)-1))`: its nonnegative terms include every single-bond
term. Therefore, whenever

\[
 \sum_i|z_i|\sum_b\|A_{i,b}\|
 \le\log\left(1+
       \frac{\log(3/2)}{\beta S.\mathrm{kernel.penalty}}\right),
 \tag{15}
\]

the ratio in (13) has modulus at most `3/2` and its distance from one is
at most `1/2`, uniformly in `U,t,V` and the lattice period. Average it
under the *actual tagged probability* (4). This proves

\[
 \left|\frac{\rho_{k-1}(V(z))}{\rho_{k-1}(V)}-1\right|\le\frac12,
 \qquad
 \left|\frac{\rho_{k-1}(V)}{\rho_{k-1}(V(z))}\right|\le2.
 \tag{16}
\]

These are local coarse-field comparison bounds about a real base field.
They do not say that the extensive body itself is globally close to one.
No lower bound exponential in the *total* volume was used in this ratio.

For any complete `V`-independent amplitude with
`int nu_V |F|_(h,rho)<infinity`, Tonelli and (13)--(16) imply

\[
 \left|\int\nu_{V(z)}F\right|_{h,\rho}
 \le3\int\nu_V |F|_{h,\rho}.
 \tag{17}
\]

The numerator is a normally convergent Banach-valued analytic integral
on a smaller open polydisc; the denominator is scalar and nonzero there.
This justifies (9)--(10) and the fixed-amplitude instance of (12), and gives
a common analytic germ across every Healthy boundary for these *unmasked*
output coefficients. Equation (11) uses its stated additional domination
for the amplitude derivatives. Measurable fine-field flags and tag
branches were never differentiated.

Choose the Cauchy radius of variable `z_i` to be the right side of (15)
divided by `m sum_b ||A_(i,b)||`. Zero directions give a zero derivative
and can be omitted. The mixed derivative once in each variable is the
ordered derivative, so (17) yields the explicit bound

\[
\boxed{\begin{aligned}
 &|\mathrm{leftDerivs}(\int\nu_\cdot F,\ell,V)|_{h,\rho}\\
 &\le3\left[
 \frac{m}{\log(1+\log(3/2)/(\beta S.\mathrm{kernel.penalty}))}
          \right]^m
       \left(\prod_{i=1}^m\sum_b\|A_{i,b}\|\right)
       \int\nu_V |F|_{h,\rho},\qquad m\ge1.
\end{aligned}}
\tag{18}
\]

There is no coefficient-count, tag-count, fine-site-count or original-source
count in the constant. The incoming complete coefficient integral is
displayed, rather than assumed to have a physical uniform bound.

For `F=R_k`, its joint constant coefficient at `chi=eta=J=0` is one.
The original-source contact at `chi=0` is still present. In (18) one can
replace `F` by `R_k-1`, because all positive-order responses of the
constant are zero. Any fixed
coefficient projection, including the difference between the full source
polynomial and its value at zero sources, commutes with the integral and
obeys the same estimate. Source derivatives multiply by their original
commuting-source factorials or retain their ordered exterior signs.

For directions supported on a fixed finite coarse-bond set `Y` and
obeying the inherited `dirBound(o,A)`, the displayed direction sum is at
most

\[
 \mathrm{threshold}\sum_{b\in Y}
       (1+\mathrm{sep}(b.1,o))^{\mathrm{power}}.
 \tag{19}
\]

At a fixed real base field, apply (18) separately to every coefficient,
take its directional supremum using (19), and then sum the weighted
coefficients. The bound is still the displayed integral of the complete
norm, with no coefficient-count factor.

For the version of W5 (4) which also takes a supremum over the coarse
`Healthy(X)` fields, keep its original ordering: the coefficient sum is
outside that supremum. The sufficient incoming price is then exactly

\[
 \sum_{I,A,\alpha}h^{|I|}\rho^{A+\alpha}
 \sup_{V\in\mathrm{Healthy}(X)}
       \int\nu_V\,|F_{I,A,\alpha}| .
 \tag{19a}
\]

The complete W5 ordered-jet norm with directions restricted to `Y` is
bounded by (19a) multiplied by

\[
 1+3\sum_{m=1}^{\mathrm{order}}\frac1{m!}
 \left[
  \frac{m\,\mathrm{threshold}
          \sum_{b\in Y}(1+\mathrm{sep}(b.1,o))^{\mathrm{power}}}
       {\log(1+\log(3/2)/(\beta S.\mathrm{kernel.penalty}))}
 \right]^m .
 \tag{19b}
\]

The first term pays the zeroth derivative. The same coefficientwise
Cauchy bound proves every other term before the suprema and coefficient
sum are taken. In particular (19a) is not silently replaced by
`sup_V int nu_V |F|_(h,rho)`. A physical uniform bound on (19a) remains
an incoming obligation. The prefactor (19b) is independent of the period
for the fixed finite set and geometry. No new normalization of the
derivative norm is adopted.

## 5. Finite local coarse-field changes and actual joint events

Suppose `V` and `V'` differ only on the finite coarse-bond set `Y`.
The inherited chord in the defining `SU(2)` representation equals the
operator norm of `g-I`. Consequently

\[
 |G.\mathrm{price}(V'_bQ_b^{-1})-
   G.\mathrm{price}(V_bQ_b^{-1})|
 \le G.\mathrm{chord}(V'_bV_b^{-1}).
 \tag{20}
\]

Multiply this bound by `beta*S.kernel.penalty` and sum over `Y`.
Equation (3), with all its nonnegative tag weights, implies

\[
\begin{aligned}
 &\exp\left[-2\beta S.\mathrm{kernel.penalty}
            \sum_{b\in Y}G.\mathrm{chord}(V'_bV_b^{-1})\right]
 \le\frac{d\nu_{V'}}{d\nu_V}(U)\\
 &\hspace{10mm}\le
 \exp\left[2\beta S.\mathrm{kernel.penalty}
            \sum_{b\in Y}G.\mathrm{chord}(V'_bV_b^{-1})\right].
\end{aligned}
\tag{21}
\]

The same inequality holds for the tagged laws. One copy of the exponent
pays the unnormalized noise ratio; one pays its *actual* conditional
normalizer. No oscillation of `rho_k f_k` enters, since that factor is
unchanged in this coarse-field comparison.

In particular every measurable joint warning event `E(U,t)` satisfies
the upper comparison from (21) with its single actual probability
`P_(nu_V)^tag(E)`. An intersection of warnings remains that intersection
inside the probability. No product of marginals is substituted.

There is also the sharper complete-source expectation difference bound

\[
\begin{aligned}
 \left|\int\nu_{V'}F-\int\nu_VF\right|_{h,\rho}
 &\le2\tanh\left[
  \frac{\beta S.\mathrm{kernel.penalty}}2
       \sum_{b\in Y}G.\mathrm{chord}(V'_bV_b^{-1})\right]
       \operatorname*{ess\,sup}_{U}|F(U)|_{h,\rho}.
\end{aligned}
\tag{22}
\]

To verify the constant, let the unnormalized ratio lie in `[a,b]` and
let its expectation be `z`. Convexity on that interval gives
`E|r-z| <= 2(b-z)(z-a)/(b-a)`. Divide by `z`. The resulting expression
is maximal at `z=sqrt(ab)` and equals
`2(sqrt(b)-sqrt(a))/(sqrt(b)+sqrt(a))`. Insert the two symmetric exponential
bounds before normalization. Equation (22) follows by the triangle
inequality in the complete coefficient norm. Constants, including the
body one of `R_k`, may be subtracted before taking that norm.
For a tagged amplitude `F(U,t)`, the same statement has the essential
supremum over `(U,t)`; the displayed `U`-only form is the physical
`R_k(U,chi,eta,J)` specialization.

## 6. The actual Gaussian quadratic/source coefficient

For the following ratio-three application, the joint gauge and fermion
step has `S.patch.L=3`. At `W_k=0`, keep the complete W2 source identity
with `F=I` on the original fine source coordinates:

\[
 R_k(U,\chi,\eta)=\exp\left[
 -\tfrac12\chi^TCD'\chi
 +\sqrt3\eta^TM^{-1}Q^T\chi
 -\tfrac12\eta^TM^{-1}C^{-1}\eta\right],
 \quad M=D_W+Q^TQ,\quad D'=3-3QM^{-1}Q^T.
 \tag{23}
\]

The degree-two part of `-log int nu_V R_k` is exactly

\[
 \tfrac12\chi^TC\left(\int\nu_VD'\right)\chi
 -\sqrt3\eta^T\left(\int\nu_VM^{-1}Q^T\right)\chi
 +\tfrac12\eta^T\left(\int\nu_VM^{-1}C^{-1}\right)\eta.
 \tag{24}
\]

There is no discarded contact or replacement of the same-law denominator.
The first derivative of each matrix coefficient in (24) is its exact
tagged covariance with (7). For example

\[
 D_A\!\left(\int\nu_VD'\right)
 =\operatorname{cum}^{\rm tag}_{\nu_V}\!\left(
   3-3QM^{-1}Q^T,
   \frac{\beta S.\mathrm{kernel.penalty}}2
    \sum_b\operatorname{Re}\operatorname{tr}
       [G.\mathrm{colorMat}(A_b)V_b
                       (S.\mathrm{prediction}(U,t)_b)^{-1}]
                                           \right).
 \tag{25}
\]

This is an identity for the actual modified measure, including the
Pfaffian body in `f_k`. Higher even terms of the output logarithm contain
the same-law connected cumulants of the entire quadratic expression,
and interactions require the original shifted `W_k` as well. Equation
(25) does not identify the output with a fresh bare Wilson operator.

For a general admissible odd `L=S.patch.L`, use the single-block physical
kernel and identity (7) in the companion
`odd_ratio_and_complex_tube.md`. They give, with that same length's `Q`,

\[
 \begin{aligned}
 R_k(U,\chi,\eta)
 &=\exp\left[
 -\frac L2\chi^TC(1-QM^{-1}Q^T)\chi
 +\sqrt L\,\eta^TM^{-1}Q^T\chi
 -\frac12\eta^TM^{-1}C^{-1}\eta\right],\\
 M&=D_W+Q^TQ,\qquad D'=L-LQM^{-1}Q^T .
 \end{aligned}
 \tag{26}
\]

Thus (24)--(25) hold with the displayed `L` and `sqrt(L)` coefficients
and the same actual gauge patch. The physical `D'` in (26) is `L` times
note 15's unrescaled Schur operator. This is the direct length-`L` kernel;
it is not identified with a composition of ratio-three kernels and its
contact is not replaced by their different composed contact matrix.
With nonzero `W_k`, the complete shifted-interaction factor in the
companion identity (7) is required as well.

## 7. What this supplies, and the precise remaining estimate

The result supplies actual normalized coarse-gauge differentiability,
exact denominator cancellation, complete-source derivative bounds for
finitely supported directions, local coarse-field comparisons of actual
joint events, and genuine fine/tag locality of every inserted score.
It holds for the physical modified density `rho_k f_k`, without a bound
on its global oscillation and without new source normalization. Its gauge
kernel part applies to the actual general `S.patch.L`, not only ratio three.

It does **not** supply decay of the cumulants in (10) or (25). October's
full `dirBound` allows directions on every bond with polynomial growth
away from the anchor. The unrestricted sum in (18) then depends on the
period. A local insertion does not by itself make its expectation local.
To pay the full outgoing October jet/cover budget one must prove a
period-uniform spatial sum of the actual connected source/score cumulants
in (10), on the complete prediction footprints, with the same actual body
tilt and correlated warning probabilities. The companion invoice/tilt
analysis concerns precisely that additional obligation.

The incoming complete source integral in (18), and the coefficientwise
supremum price (19a) when the full Healthy-field norm is requested, must
also meet the physical next-input price. Neither these bounds nor kernel
positivity supplies that price,
the effective gap, mass tuning, final Berezin nonvanishing, full
`Calendar.BlockControl`, or the complete representation identity W5 (41).
There is no new whole-milestone completion or score change from this note.

## 8. Exact sources and finite controls

All October files below were read at
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`:

- `YM/RG/Block.lean`: `likelihood`, `prediction`, `penaltyWeight`,
  `penaltyZ`, `noise`, `density`, `chosen`, and `isKernel`.
- `YM/RG/Patch.lean`: `KernelChoices.penalty_pos`.
- `YM/Gauge/MatrixGroup.lean`: `price`, `chord`, and `price_range`.
- `YM/Gauge/Colors.lean`: the original physical color metric and `colorMat`.
- `YM/RG/Masks.lean`: `increment`, `leftDerivs`, and `dirBound`.
- `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Reach.lean`:
  `Emblems.frames_agree` and `Emblems.choices`, including the original
  `predReach+1` dependence neighbourhood and tag reads.
- `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean` and `Batch.lean`:
  the physical invoice chain and actual joint catastrophe probabilities.

The merged W5 input is
`n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md`
at main `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`, especially equations
(1)--(7), (32) and Section 10. The connected Majorana logarithm is inherited,
not re-proved here. The prior W2 physical normalization/source identity
supplies the ratio-three application (23)--(25); the companion's direct
odd-ratio identity supplies the explicitly matched extension (26).

The accompanying exact verifier checks normalized ordered response
coefficients against (10), retains noncommuting `SU(2)` generator order,
tests the missing-denominator negative control, and transports a complete
24-generator retained/original-source polynomial. Its finite tagged
mixture is an algebraic control of the actual kernel formula, not a
finite enumeration of all physical frame/prediction configurations.
The arbitrary-period theorem is the analytic calculation above.
