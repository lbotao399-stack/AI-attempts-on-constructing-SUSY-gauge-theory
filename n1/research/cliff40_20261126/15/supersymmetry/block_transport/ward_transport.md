# Complete Ward transport and its quantitative comparison cost

25 November 2026, America/Los_Angeles. Issue #149, `cliff40-15`, Wilson–Majorana / C15.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`task_map_audit` research worker. Independent review is a separate file.

## 1. Result and original inputs

An exactly normalized block transports the **complete** Ward residual
without creating a new residual when the full transported Ward operator
is retained. For the physical ratio-three Majorana kernel, this transport
has norm at most one in the existing C10 exterior norm, on the real
compact gauge domain. This statement permits the actual signed physical
functional and does not require any conditional physical probability.

Comparison with a prescribed classical coarse supersymmetry variation
has three explicit costs: the gauge-transformation mismatch, the
fermion-transformation mismatch, and the derivative of the complete
normalized gauge/tag/noise law. The fermion term has the exact radius
cost

\[
\frac{1}{2-\sqrt3}=2+\sqrt3.
\tag{1}
\]

The last two statements are useful quantitative additions to the
existing finite-cutoff Ward/Fubini identity. They do not prove smallness
of the initial physical Ward defect, locality of the transported
transformation, the required connected conditional estimates, or C15.

The physical kernel and full source normalization are
[the current-main exact Wilson block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/exact_blocking.md),
with the raw centered average allowed by
[N15, Q1–Q2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md).
We use precisely the exterior decomposition norm in
[C10, equations (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/joint_density_norm.md),
with Majorana radius two and the original external-source radii.
This is **not** the canonical coefficient sum norm: Hilbert
contractivity of the average alone would not justify the latter.

Every field, spinor index, original source and induced interaction is
retained. Gauge-dependent physical rows are differentiated together
with their gauge coefficients. The external Grassmann sources are held
fixed by the odd derivation and retain their original order. The
formulas hold coefficientwise for every finite ordered source family;
an infinite analytic source family needs its additional common-radius
bound.

Write \(Q_\xi\) for the original odd derivation of
[the complete thermal Wilson Ward identity, equation (15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
Its parameter \(\xi_x\) is a commuting full four-component spinor,
antiperiodic in time. It is not a nonzero globally constant spinor on
the thermal torus. The full finite-cutoff defect, including Wilson,
mass, point-split cubic and current/seam terms, remains present.
The same formulas below also permit an already transported odd
variation with nonzero divergence.

## 2. The normalized block on complete observables

For a coarse observable \(\mathcal O(V,\chi;\eta)\), denote its exact
pullback by \(\operatorname{Block}_j\mathcal O\). Here \(j\) labels
one actual step, \(V\) is its coarse gauge field, \(\chi\) its retained
Majorana field, and \(\eta\) denotes the unchanged original source
tags. For a normalized real gauge kernel \(K_j^{\rm g}\ge0\), it is

\[
\begin{aligned}
\operatorname{Block}_j\mathcal O(U,\lambda;\eta)
={}&\int dH(V)\,K_j^{\rm g}(U,V)
  \int d_C\chi\,3^{-6V_c}
  e^{-\frac32(\chi-Q(U)\lambda/\sqrt3)^TC
                     (\chi-Q(U)\lambda/\sqrt3)}
  \mathcal O(V,\chi;\eta),\\
\int dH(V)\,K_j^{\rm g}(U,V)&=1,
\qquad \operatorname{Block}_j1=1.
\end{aligned}
\tag{2}
\]

Here \(d_C\chi=d\chi/\operatorname{Pf}(C)\), \(12V_c\) is the
full coarse Majorana dimension, and
\(\operatorname{Pf}(3C)/\operatorname{Pf}(C)=3^{6V_c}\).
Thus the physical mean is \(Q\lambda/\sqrt3\), the precision is
\(3C\), and the scalar is exactly \(3^{-6V_c}\).
The deterministic three-link gauge block is covered by reading the
gauge integral in (2) as evaluation at that product. It is a separate
special case, not an identification with October's stochastic kernel.

Assume only that the raw average is real, spin independent and
\(\|Q(U)\|\le1\) at every real gauge field. Both the stage30 forest
average and N15's centered raw average obey these assumptions. The
forest coisometry is not needed here. In the centered case the
transports averaged at a fine site have norm at most one; Cauchy–Schwarz
with 81 row weights \(1/9\), followed by the disjoint-cell sum, gives
\(\|Q\lambda\|^2\le\|\lambda\|^2\). The temporal signs have
absolute value one and are retained in those transports.

Let \(\zeta\) be the complete independent coarse fluctuation with
normalized covariance \(C^{-1}/3\). It is an integration variable,
not a replacement for a subset of the Majorana field. C10's full
Pfaffian Gram estimate gives

\[
\begin{aligned}
\left\|\int d\gamma_{1/3}(\zeta)\,
 \mathcal O\left(V,Q\lambda/\sqrt3+\zeta;\eta\right)
 \right\|_{2,\rho}
&\le\|\mathcal O(V,\cdot;\eta)\|_{\sqrt3,\rho}
\le\|\mathcal O(V,\cdot;\eta)\|_{2,\rho},\\
\boxed{\quad
\|\operatorname{Block}_j\mathcal O\|_{2,\rho}
&\le\|\mathcal O\|_{2,\rho}.
\quad}
\end{aligned}
\tag{3}
\]

Indeed the mean row costs at most \(2\|f\|_2/\sqrt3\), while
the complete covariance contribution costs \(\|f\|_2/\sqrt3\).
Their sum is \(\sqrt3\|f\|_2\). The Gram bound is applied to the
entire skew covariance for every selected set of contracted rows, so
no Wick factorial and no omitted contractions occur. The gauge
integral is a contraction by its probability normalization and the
compact supremum. Positivity is used **only for this kinematical gauge
kernel**, never for the interacting physical functional.

For an actual direct odd ratio \(L\ge3\), replace the precision by
\(LC\), the mean by \(Q\lambda/\sqrt L\), and the scalar by
\(L^{-6V_c}\). The same proof gives effective radius
\(3/\sqrt L\le\sqrt3\). This is the direct physical kernel, not
an identification with a composition of ratio-three kernels.

## 3. Transport the complete Ward residual first

Let \(\langle\cdot\rangle_j\) be the exact normalized physical
functional at scale \(j\), with the source-free physical partition
function as denominator. Assume that denominator is nonzero whenever
normalized notation is used. It may be a signed Berezin/Haar
functional. Define its complete Ward residual by its action on every
observable:

\[
\operatorname{Ward}_j[\mathcal O]
  =\langle Q_{\xi,j}\mathcal O\rangle_j.
\tag{4}
\]

Graded integration by parts writes (4) as
\(\langle(Q_{\xi,j}S_j-\operatorname{div}Q_{\xi,j})
\mathcal O\rangle_j\) whenever an action expression is used.
The latter insertion defines its extension to bounded measurable
coefficient polynomials. This extension matters for October's kernel:
`IsKernel` proves measurability and normalization, not smoothness.
The fine identity with \(\langle Q_{\xi,j}\mathcal O\rangle_j\)
is used only on its differentiable integration-by-parts domain.
The density/current formulation below does not require taking a
logarithm of a coarse density. The original Wilson derivation has
zero Haar/Berezin divergence, as proved in the cited Ward note.
Thus (4) is the generally **nonzero physical symmetry-breaking
functional**. It is not the identically zero difference between the
two sides of a Schwinger–Dyson identity.

Define the **complete transported residual** by

\[
\operatorname{Ward}^{\rm transported}_{j+1}[\mathcal O]
 =\operatorname{Ward}_j[\operatorname{Block}_j\mathcal O].
\tag{5}
\]

This is the weak full Ward operator: its induced currents and its
law-derivative insertion are both retained. Section 5 gives those
terms explicitly, so (5) is not an assertion that the old classical
formula is unchanged. The physical functional itself obeys
\(\langle\mathcal O\rangle_{j+1}
=\langle\operatorname{Block}_j\mathcal O\rangle_j\).
Because (2) is unital, the source-free partition function is unchanged
at each step. No successive conditional partition ratios enter (5).

For a linear functional, use the dual of the complete C10 norm.
Equations (3) and (5) prove

\[
\boxed{\quad
\|\operatorname{Ward}^{\rm transported}_{j+1}\|_*
 \le\|\operatorname{Ward}_j\|_*,
\qquad
\|\langle\cdot\rangle_{j+1}\|_*
 \le\|\langle\cdot\rangle_j\|_*.
\quad}
\tag{6}
\]

Iterating the actual kernels gives the same bound at every finite
depth for the fully transported residual. The statement is also
valid for the unnormalized functional when the physical partition
function vanishes. A bounded dual norm is a hypothesis when passing
to a completed infinite source algebra; at a finite cutoff each
smooth polynomial defect has the usual finite bound.

For a complete original source-generating polynomial \(\mathcal P\),
its external odd tags are included so that \(\mathcal P\) is even.
The exact ordered source Ward identity is

\[
\langle\mathcal P\,Q_\xi\mathcal O\rangle
=\langle(Q_\xi S-\operatorname{div}Q_\xi)
                           \mathcal P\mathcal O\rangle
 -\langle(Q_\xi\mathcal P)\mathcal O\rangle.
\tag{6a}
\]

Transport the two signed functionals on the right, including every
tag coefficient, with the same kernel. Equation (3) applies to their
complete difference as well. This retains the variation of every
original physical source row. It does not identify a transported
fine insertion with a bare coarse insertion of the same name. An
individual odd physical insertion can be included with its odd tag;
alternatively its graded product-rule sign is retained explicitly.

Thus exact fine Ward constraints remain exact under full transport;
they do not generate independent symmetry-breaking errors at every
step. An initial nonzero defect is not made zero by (6). Its original
dual norm can be extensive, and neither local support prices nor
renormalized physical powers of the spacing are supplied by (6).
Even the full pullback cannot have norm strictly below one, since it
fixes the unit. This theorem concerns the full algebra throughout.

## 4. Explicit fermion-derivative price

The spare radius in (3) controls one complete fermionic derivative.
Give the fine field radius two and the fluctuation \(\zeta\) radius
\(1/\sqrt3\), with all original external radii unchanged. For a
spinor-valued polynomial use the projective tensor norm obtained from
the C10 polynomial norm and the full spinor/color Hilbert norm. In
particular a finite representation \(\sum_s P_s f_s\) costs
\(\sum_s\|P_s\|\|f_s\|_2\), and the infimum over all such
representations is taken. No spinor component is removed.

For every complete even spinor-valued polynomial \(v\), the full
left fermionic differential obeys

\[
\left\|
 \int d\gamma_{1/3}(\zeta)\,
 D_\chi\mathcal O
       (V,Q\lambda/\sqrt3+\zeta;\eta)[v]
\right\|_{2,\rho}
\le (2+\sqrt3)\|v\|_{\rm spinor}\,
                      \|\mathcal O\|_{2,\rho}.
\tag{7}
\]

The ordering in (7) is the left-derivative ordering of the odd
derivation. The norm estimate is unaffected by its graded signs.
The coefficient \(v\) may contain every fine/fluctuation/source
degree, so (7) is not restricted to a field-independent shift.

Here is a direct proof including mixed original-source rows. For a
wedge decomposition, the size of row \(s\) is
\(2\|f_s\|_2+\sum_r\rho_r|c_{sr}|\). Its substituted size is at
most \(\sqrt3\|f_s\|_2+\sum_r\rho_r|c_{sr}|\). Differentiate
one factor at every position and sum. Put

\[
 t_s=(2-\sqrt3)
 \frac{\|f_s\|_2}{2\|f_s\|_2+\sum_r\rho_r|c_{sr}|}.
\]

Rows of zero size contribute zero and may be omitted from this norm
calculation. All remaining \(t_s\) lie in \([0,1]\), and

\[
 \sum_s t_s\prod_{r\ne s}(1-t_r)\le1.
\tag{8}
\]

The left side is one nonnegative part of the complete product
\(\prod_s[t_s+(1-t_s)]=1\). Dividing (8) by \(2-\sqrt3\),
then taking wedge-decomposition infima, proves (7). At direct ratio
\(L\), the same constant is \((2-3/\sqrt L)^{-1}\).

## 5. The actual kernel commutator, including the October law

First consider a representation of the gauge kernel using its actual
tag and noise variables. Let the coarse gauge configuration at fixed
tag and noise be \(V(U,t,\omega)\), and let
\(d\nu_U(t,\omega)\) be their complete normalized law. The law
can depend on \(U\). No division by a tag weight or noise density
is necessary: \(Q_\xi(d\nu_U)\) means its signed/Grassmann-valued
derivative as a measure. In that notation

\[
\begin{aligned}
Q_\xi\operatorname{Block}_j\mathcal O
={}&\int d\nu_U\,d\gamma_{1/3}(\zeta)\,
 \left\{
 D_V\mathcal O[Q_\xi V]
 +D_\chi\mathcal O\left[
       \frac{(Q_\xi Q)\lambda+Q Q_\xi\lambda}{\sqrt3}
                      \right]\right\}\\
&+\int Q_\xi(d\nu_U)\,d\gamma_{1/3}(\zeta)\,
        \mathcal O(V,Q\lambda/\sqrt3+\zeta;\eta).
\end{aligned}
\tag{9}
\]

All observables and derivatives in the first line are evaluated at
the same displayed fields. Fixed-noise differentiation is legitimate
only for a representation which actually has that noise law; a
field-dependent noise density contributes to the second line.
Normalization gives \(\int Q_\xi(d\nu_U)=0\). It does not make
the second line vanish for a general observable.

For October's exact formula

\[
 K_\beta^{\rm g}(U,V)
  =\sum_t\operatorname{likelihood}(U,t)\,
      \operatorname{noise}_\beta(
                \operatorname{prediction}(U,t),V),
\tag{10}
\]

one may always differentiate directly at fixed \(V\):

\[
\begin{aligned}
Q_\xi K_\beta^{\rm g}(U,V)
=\sum_t\bigl{
 &(Q_\xi\operatorname{likelihood}(U,t))
       \operatorname{noise}_\beta(\operatorname{prediction}(U,t),V)\\
 &+\operatorname{likelihood}(U,t)
   D_{\rm prediction}\operatorname{noise}_\beta[
                         Q_\xi\operatorname{prediction}(U,t)]
                         \bigr}.
\end{aligned}
\tag{11}
\]

The coupling \(\beta\) is held fixed by this field variation.
Equation (11), or its equivalent fixed-noise form (9), retains the
complete normalized law. The tag derivative is not an optional
counterterm. The N15 fermion average has no tag; (10) is not the
stage30 deterministic gauge map. Differentiability and the requisite
measure norm must be established on the actual October domain before
the quantitative derivative estimate is applied.

More explicitly, the primary source is
[October `YM/RG/Block.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean).
Its `noise` is the product of
`penaltyZ(β)⁻¹ penaltyWeight(β, V_b prediction_b⁻¹)`.
Therefore the exact fixed-noise representation is

\[
\begin{aligned}
 V_b(U,t,\omega)&=\omega_b\operatorname{prediction}(U,t)_b,\\
 d\nu_U(t,\omega)&=\operatorname{likelihood}(U,t)
  \prod_b\left[
    \operatorname{penaltyZ}(\beta)^{-1}
    e^{-\beta\,\operatorname{penalty}\,
                        \operatorname{price}(\omega_b)}dH(\omega_b)
          \right].
\end{aligned}
\tag{11a}
\]

At fixed \(\beta\) this noise measure is independent of \(U\),
and the law term in (9) is exactly the derivative of the likelihood.
The induced left tangent of \(V_b\) is
\(\operatorname{Ad}(\omega_b)
[(Q_\xi\operatorname{prediction}_b)
\operatorname{prediction}_b^{-1}]\).
The source declarations `likelihood_pos`, `chosen`, `noise_mass`,
`density_total` and `isKernel` justify the positive normalization
used in (3). They do not assert the derivative bounds in (15).
If a branch is only piecewise smooth, its full weak derivative,
including every interface contribution, must be included in
(9)–(12); no such contribution is set to zero here.

Let \(Q'_{\xi'}\) be a prescribed coarse odd variation. Subtract its
full pullback from (9). The exact commutator is

\[
\begin{aligned}
&(Q_\xi\operatorname{Block}_j
                -\operatorname{Block}_jQ'_{\xi'})\mathcal O\\
={}&\int d\nu_U\,d\gamma_{1/3}(\zeta)\,
 \left\{
 D_V\mathcal O[Q_\xi V-Q'_{\xi'}V]
 +D_\chi\mathcal O\left[
   \frac{(Q_\xi Q)\lambda+Q Q_\xi\lambda}{\sqrt3}
                              -Q'_{\xi'}\chi
                       \right]\right\}\\
&+\int Q_\xi(d\nu_U)\,d\gamma_{1/3}(\zeta)\,\mathcal O.
\end{aligned}
\tag{12}
\]

For the original Wilson variations the full fermion mismatch is

\[
 \frac{(Q_\xi Q(U))\lambda}{\sqrt3}
 -\frac{Q(U)\gamma(F(U))\xi}{g\sqrt3}
 +\frac{\gamma(F(V))\xi'}{g'}.
\tag{13}
\]

The coupling \(g'\) is the actual prescribed coarse coupling. The
cell/physical relation for the spinor parameter is retained; when a
fixed physical parameter is sampled at the block centers,
\(\xi'_{X}=\xi_{3X}/\sqrt3\). No equality between the fine and
coarse curvature expressions, and no replacement of \(g'\) by \(g\),
has been made. The term \((Q_\xi Q)\lambda\) includes every varied
parallel transport and generally has degree two in the gluino.

For a deterministic three-link coarse edge, its fine induced left
tangent is exactly

\[
 v_{x\mu}
 +\operatorname{Ad}(U_{x\mu})v_{x+\hat\mu,\mu}
 +\operatorname{Ad}(U_{x\mu}U_{x+\hat\mu,\mu})
                                      v_{x+2\hat\mu,\mu}.
\tag{14}
\]

Subtract the original coarse endpoint tangent, evaluated on the
entire \(\chi=Q\lambda/\sqrt3+\zeta\). For October, use the actual
derivative of `prediction` and the tag/noise law in (11) instead of
substituting (14).

To price (12), let \(A_{\rm gauge,j}\) be the complete integrated
tangent-tensor norm of its gauge mismatch, let
\(A_{\rm fermion,j}\) be the corresponding full spinor norm of (13),
and let \(A_{\rm law,j}\) be the complete total-variation norm of
\(Q_\xi(d\nu_U)\). Each uses the real compact supremum, fine radius
two, fluctuation radius \(1/\sqrt3\), and original source radii.
The tangent norm is dual to the full gauge differential; it
differentiates every link-dependent source row. These are explicit
budgets for the displayed expressions, not assertions that they are
small. Product submultiplicativity and (7) give

\[
\boxed{\begin{aligned}
\|(Q_\xi\operatorname{Block}_j
       -\operatorname{Block}_jQ'_{\xi'})\mathcal O\|_{2,\rho}
\le{}& A_{\rm gauge,j}\|D_V\mathcal O\|_{2,\rho}\\
&+\bigl[(2+\sqrt3)A_{\rm fermion,j}
                   +A_{\rm law,j}\bigr]
                              \|\mathcal O\|_{2,\rho}.
\end{aligned}}
\tag{15}
\]

An undifferentiated compact supremum does not bound the gauge
differential in (15). A genuine complete derivative or analytic-radius
budget is required. Nor does (15) make the \(g^{-1}\) terms small.
These are precisely quantitative comparison obligations, separate
from the homogeneous transport (6).

## 6. Induced currents, conditional normalization, and zeros

For the deterministic gauge map, extend the fine odd variation to the
retained coarse fermion by

\[
 Q_\xi\chi=Q_\xi(Q\lambda)/\sqrt3.
\tag{16}
\]

Then \(Q_\xi(\chi-Q\lambda/\sqrt3)=0\): the normalized Gaussian
kernel is invariant exactly. Its extra divergence in \(\chi\) is
zero because the right side of (16) is independent of \(\chi\).
This argument uses the full varied average, not a frozen one.

Push forward the gauge and fermion **current densities** obtained by
multiplying the fine density by the two induced tangents in (9).
Their weak divergence is the pushforward of the original full Ward
defect density. This follows by applying the graded integration by
parts identity on the full fine/coarse integral to every coarse test
polynomial. No differentiation at a fixed deterministic Haar fiber
is asserted. This current identity remains polynomial through every
coarse physical zero and retains arbitrary saturation sectors.

Where the complete coarse density has a nonzero scalar body, the
current densities may be divided by that density. This defines an
induced odd derivation \(Q_\xi^{\rm ind}\), with every induced
Grassmann/source coefficient retained. The exact identity is

\[
 Q_\xi^{\rm ind}S_{j+1}
       -\operatorname{div}Q_\xi^{\rm ind}
 =\left\langle
       Q_\xi S_j-\operatorname{div}Q_\xi
   \right\rangle_{j\mid V,\chi}.
\tag{17}
\]

The bracket in (17) is an algebra-valued signed conditional
functional. It is not a positive expectation. The inverse is the
full finite nilpotent inverse about the nonzero body. It is undefined
at a zero body; the undivided current identity, and (5), remain the
statements there. For the actual stochastic law, the current
divergence has the additional law-derivative insertion from (9).
Retaining that insertion in the full quantum Ward operator gives
(5) exactly. It may include a zeroth-order insertion and need not be
an ordinary derivation on coarse observables. No claim of a closed
four-supercharge algebra follows from this one-Ward identity.

The original bare first-step body can be nonzero under N15's proved
lifted gap and Pfaffian orientation. That finite-step fact does not
bound the norm of its inverse uniformly in volume or prove the
corresponding hypothesis after arbitrary interacting steps.

In particular,
[the W2 raw-average gap](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md)
gives \(\operatorname{Re}(D_W(m)+Q^TQ)\ge m+1/54\).
On the original interval \(|m|\le1/2592\), every singular value
is at least \(47/2592\). N15 Q5 fixes the positive real orientation
of the lifted Pfaffian. With \(V_f\) the fine volume and
\(S_g(U)\) the original gauge action including its original coupling,
the scalar body of the bare first output therefore obeys

\[
\begin{aligned}
\bigl[\rho_{j+1}(V,\chi;0)\bigr]_{\chi=0}
\ge{}&3^{-6V_c}
       \left(\frac{47}{2592}\right)^{6V_f}
       \min_U e^{-S_g(U)}
       \int dH(U)\,K^{\rm g}_\beta(U,V)>0.
\end{aligned}
\tag{17a}
\]

All factors are kept. In particular the last integral is **not one**
merely because the gauge kernel is normalized in \(V\). For the
actual October kernel it is positive because the noise factors are
strictly positive and the nonnegative tag likelihoods sum to one.
Equation (17a) is an extensive finite-step existence bound. The
full inverse includes every nilpotent coefficient; its price is not
bounded here. An interacting incoming density has additional even
Grassmann interactions, so (17a) is not an induction hypothesis
proved at subsequent steps.

For clarity, wherever a smooth scalar kernel is nonzero and the
conditional body is invertible, differentiation of the full
conditional functional also gives the exact connected formula

\[
\begin{aligned}
Q'_{\xi'}\langle\mathcal O\rangle_{j\mid V,\chi}
-\left\langle(Q_\xi+Q'_{\xi'})\mathcal O
                 \right\rangle_{j\mid V,\chi}
={}&\left\langle
 \bigl[(Q_\xi+Q'_{\xi'})\log K_j
       -Q_\xi S_j+\operatorname{div}Q_\xi\bigr]
                              \mathcal O\right\rangle_{j\mid V,\chi,c}.
\end{aligned}
\tag{18}
\]

The ordered connected bracket on the right means
\(\langle A\mathcal O\rangle-\langle A\rangle
\langle\mathcal O\rangle\), with the odd factor \(A\) on the
left. The fine Stokes formula makes the expectation of
\(Q_\xi S_j-\operatorname{div}Q_\xi-Q_\xi\log K_j\) zero.
Applying the ordinary quotient rule to the coarse derivative supplies
the remaining subtraction. For zeros of the kernel or body, use the
undivided identities (9) and (12), not logarithms. In particular,
(18) does not apply a smooth-density formula to the deterministic
delta-function gauge block.

## 7. The signed normalization cost is real

The norm of a normalized algebra-valued functional will be denoted
\(\ell\) in this paragraph only. Submultiplicativity gives the
complete ordered connected estimate

\[
 \|\langle A\mathcal O\rangle_c\|
 \le(\ell+\ell^2)\|A\|\,\|\mathcal O\|.
\tag{19}
\]

There is no universal replacement of \(\ell\) by one for a signed
physical conditional functional. Here is an exact real signed/Berezin
example with all twelve Majorana generators retained. Take two gauge
points with weights \(1\) and \(-1+\varepsilon\),
\(0<\varepsilon<1\), and the same normalized nonsingular full
twelve-generator contact Gaussian at each point. Let a scalar gauge
observable have values \(1\) and \(-1\). Then

\[
 Z=\varepsilon,
 \qquad\langle\mathcal O\rangle
       =\frac{2-\varepsilon}{\varepsilon},
 \qquad
 \langle\mathcal O^2\rangle_c
       =-\frac{4(1-\varepsilon)}{\varepsilon^2}.
\tag{20}
\]

The contact Gaussian has not removed any Majorana generator or any
source sector: arbitrary source insertions can still be evaluated.
This is an auxiliary counterexample to a general functional-norm
claim, not an assertion that these two weights are the original
Wilson measure. Multiplying the observable by an external odd tag
also gives the odd ordered version. If the two weights are varied as
\(e^s\) and \((-1+\varepsilon)e^{-s}\), their logarithmic score at
\(s=0\) is the displayed observable, so (20) is also its exact
normalized response. A zero-mean law derivative cannot be discarded.

The global transport (5) avoids such additional conditional inverses.
It does not bypass the original physical normalization or make
\(\|\langle\cdot\rangle_j\|_*\) uniformly small.

## 8. A full Ward graph bound and the remaining C15 estimate

For any chosen complete source norm at scales \(j\) and \(j+1\),
suppose the actual pullback has bound \(b_j\) and its full
commutator with the prescribed variations has bound \(e_j\),
including all gauge derivatives and the law term in (15). These are
operator bounds on the entire chosen algebra. At the undifferentiated
C10 level (3) supplies \(b_j\le1\); stronger gauge derivative norms
require their own pullback bounds.

Add the norm of the complete odd variation to the observable norm,
with a positive weight \(s_j\):
\(\|\mathcal O\|_{{\rm Ward},j}
=\|\mathcal O\|_j+s_j\|Q_{\xi,j}\mathcal O\|_j\).
The exact commutator identity proves

\[
\|\operatorname{Block}_j\mathcal O\|_{{\rm Ward},j}
\le
\max\left\{b_j+s_je_j,\frac{s_jb_j}{s_{j+1}}\right\}
\|\mathcal O\|_{{\rm Ward},j+1}.
\tag{21}
\]

This norm retains both the full observable and its full variation.
For the prescribed coarse classical residual, duality gives

\[
\begin{aligned}
\|\operatorname{Ward}_{j+1}\|_*
&\le b_j\|\operatorname{Ward}_j\|_*
       +e_j\|\langle\cdot\rangle_j\|_*,\\
\|\langle\cdot\rangle_{j+1}\|_*
&\le b_j\|\langle\cdot\rangle_j\|_*.
\end{aligned}
\tag{22}
\]

For positive \(b_j\), exact finite iteration is

\[
\|\operatorname{Ward}_n\|_*
\le
\left(\prod_{j<n}b_j\right)
\left[
 \|\operatorname{Ward}_0\|_*
 +\|\langle\cdot\rangle_0\|_*
                  \sum_{j<n}\frac{e_j}{b_j}
\right].
\tag{23}
\]

Equation (6) is the version with the full induced Ward operator:
no comparison error is added. Equation (23) is the version which
also asks for a controlled comparison to the physical coarse
transformation. A sufficient restoration statement would require the
right side, with the actual physical rescalings and rooted local
norms, to tend to zero on the original source family. None of those
limits is asserted here.

The concrete C15 next estimate is therefore to bound (13), the actual
October prediction/likelihood/noise contribution in (11), and the
complete original defect in one source-stable local domain. These
bounds must use the same interacting law, admitted field domain and
scale calendar. Supersymmetry supplies an exact homogeneous
constraint under transport, and (7) prices a nontrivial part of its
comparison. It does not itself supply the local connected estimates,
mass root, coupling shooting, source normalization, or all-depth
admission.

## 9. Verification scope

`verify_ward_transport.py` checks the full graded kernel commutator on
every monomial of a twelve-generator coarse Majorana algebra, with
all twelve fine variation coefficients active, a genuinely moving
average, and an additional bosonic factor. Its direct fine derivative
and independently assembled mismatch formula agree exactly. It
also checks a field-dependent two-tag law, the signed normalization
example, the mixed-row radius inequality, and the finite triangular
iteration. Deliberately dropping the varied-average term and the
law derivative gives nonzero exact counterexamples. These controls
verify the executed finite algebra; the all-volume statements are
proved above. The calculation is not a Lean proof or C15 admission.
