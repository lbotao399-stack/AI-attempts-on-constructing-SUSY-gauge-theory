# Actual bare Majorana reweighting: local cost, normalization, and the October invoice interface

25 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra
Pro, determinant/gauge agent. This is a bounded continuation of Issue 119.
It does not assign milestone credit or replace the delivered W5 theorem.

## Scope and inherited notation

We keep the original twelve spin/color components at every site, the
original charge-conjugation matrix `C`, thermal seam, centered raw
all-shortest-path block `Q`, physical fermion dilation, and every source.
`U,U'` are compact SU(2) link configurations. `M=D_W+Q^T Q` is the bare
ratio-three fluctuation operator. `f` below is its actual zero-source
Gaussian body, not an interaction correction. `Lambda` denotes a finite
set of oriented positive links on which the two configurations can differ;
`C(Lambda)` is the set of centered three-cells whose actual block paths
use at least one such link. These are support indices, not a new field
normalization. `B,q,r,kappa,threshold,coverNumber` retain the October/W5
meanings: native-ball radius, direction power, ordered derivative order,
support exponent, physical small-field threshold, and connected covering
number. The complete coefficient and ordered-jet norms are W5 (2), (4).

Immutable inputs:

- Repository main `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`;
  W5 `gauge/complete_grassmann_cluster_bounds.md`, especially (4),
  (9)--(15), (35), (41) and Section 10. Its Git blob is
  `f108388de21c0fa1cf7688ce0e691f41c31aa36f`.
- W2 `connected_far_determinant.md`, SHA256
  `f5cc09eed16fd51ddfd501ac4ee2f04a41b09dc05eb612e5f83dac8aa2c86545`;
  the independently reviewed bare gap/reality/source packet supplies
  `Re M >= 1/108`, `||M|| < 10`, positivity of the oriented Pfaffian,
  and its common complex link chart.
- The exact W2 scientific commit is
  [`72cd7b4a952082f23555239bfa7ea9eef3b4bca4`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block).
  The closed-word input is its
  [`determinant_rep/connected_far_determinant.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/determinant_rep/connected_far_determinant.md).
- October archive
  [`3456e5e75cf8d4cd558955a5c7638fba2d68f464`](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464).
  Every October path below is relative to this exact source.

The result is an actual all-compact **one-step bare** local comparison,
an exact conditional-normalization theorem, an explicit far-log support
payment, and a bounded joint-warning multiplier estimate. It does not
construct the full reweighted `Rep`, the interacting mass trajectory,
or W5's physical gas identity (41).

## 1. Keep the complete scalar body

For the canonical physical kernel, the fine quadratic matrix is
`C(D_W+Q^T Q)`, and the complete scalar factor is

\[
 f(U)=3^{-6V_c}\frac{\operatorname{Pf}(CM(U))}{\operatorname{Pf}C}.
 \tag{1}
\]

Here `V_c` is the number of coarse sites and the denominator is the
original fine-volume Grassmann measure normalization. Assume the W2
bare window `|m| <= 1/108`. The inherited real-class homotopy makes (1)
strictly positive at every compact configuration. In particular,

\[
 \left(\frac{f(U')}{f(U)}\right)^2
 =\frac{\det M(U')}{\det M(U)}
 =\det\bigl[I+(M(U')-M(U))M(U)^{-1}\bigr].
 \tag{2}
\]

The factor `3^(-6 V_c)` cancels in this ratio. It remains in every
unnormalized partition function. No extensive vacuum logarithm is set
to zero.

## 2. Finite changes of actual links have finite rank

Write the Wilson hopping terms with their original spin projectors:

\[
 D_W=mI+\sum_{\mu=0}^3
 \left[I-P_{\mu,-}T_\mu-P_{\mu,+}T_\mu^*\right],
 \qquad P_{\mu,\pm}=\frac{I\pm\gamma_\mu}{2}.
 \tag{3}
\]

Each `P_(mu,+)` and `P_(mu,-)` has rank two. For a changed link,
the two nonzero site blocks of the difference are

\[
 -P_{\mu,-}\otimes(R'-R),\qquad
 -P_{\mu,+}\otimes(R'^T-R^T),
 \tag{4}
\]

where `R,R'` are the adjoint SO(3) link matrices. The relative rotation
`R'R^T` has eigenvalue one, so `rank(R'-R) <= 2`. Consequently the
full spin/color/site rank of (4) is at most `4+4=8`. A fixed thermal
minus sign changes neither rank nor norm. Adding all changed links gives

\[
 \operatorname{rank}(D_W(U')-D_W(U))\le8|\Lambda|.
 \tag{5}
\]

Every centered raw block path stays inside its own disjoint 81-site
cell. A positive link with endpoints in two different cells occurs in
no block path; any other link occurs only in the unique cell containing
its endpoints. This remains true across a periodic or thermal seam.
Thus `|C(Lambda)| <= |Lambda|`. If `P_C` projects onto the twelve coarse
spin/color rows for the affected cells, then

\[
 Q'-Q=P_C(Q'-Q),
 \quad
 Q'^TQ'-Q^TQ=Q'^T(Q'-Q)+(Q'^T-Q^T)Q,
\]
\[
 \operatorname{rank}(Q'^TQ'-Q^TQ)\le24|C(\Lambda)|.
 \tag{6}
\]

Equations (5)--(6) retain all spin and color indices. They imply

\[
 \operatorname{rank}(M'-M)
 \le8|\Lambda|+24|C(\Lambda)|\le32|\Lambda|.
 \tag{7}
\]

Using only twelve-dimensional site-block ranks gives the less sharp
`24(|Lambda|+|C(Lambda)|) <= 48|Lambda|`; both bounds are valid.
The improvement in (7) uses the actual SU(2) adjoint representation.

For the operator norm, the two spin projectors in each direction are
orthogonal and commute with the shifts. Therefore

\[
\begin{aligned}
 \|P_{\mu,-}(T'_\mu-T_\mu)
       +P_{\mu,+}(T'^*_\mu-T^*_\mu)\|
 &=\|T'_\mu-T_\mu\|\le2,\\
 \|D'_W-D_W\|&\le8.
\end{aligned}
\]

Both `Q^T Q` and `Q'^T Q'` are positive contractions. Their difference
is Hermitian with spectrum in `[-1,1]`, hence

\[
 \|M'-M\|\le9,\qquad
 \|M^{-1}\|,\|M'^{-1}\|\le108.
 \tag{8}
\]

At most `rank(M'-M)` eigenvalues of the matrix in (2), counted with
algebraic multiplicity, differ from one. Each has modulus at most
`1+9*108=973`. Apply the same statement with `U,U'` interchanged and
take the positive square root justified by (1). The actual body obeys

\[
\boxed{
 973^{-4|\Lambda|-12|C(\Lambda)|}
 \le\frac{f(U')}{f(U)}
 \le973^{4|\Lambda|+12|C(\Lambda)|}.}
 \tag{9}
\]

In particular its upper bound is `973^(16 |Lambda|)` and its lower
bound is `973^(-16 |Lambda|)`. Neither contains the lattice volume.
The determinant argument does not require normality of `M` or of the
relative matrix: rank bounds the number of nonzero eigenvalues of the
perturbation, and its norm bounds their moduli.

For an unchanged mass with a supplied common gap `gamma>0`, the same
proof replaces `973` by `1+9/gamma`. The geometric rank argument also
applies to any centered odd block size whose raw paths stay in its
disjoint cells. A common gap at later interacting steps is not supplied
by this sentence.

## 3. Exact conditional normalization costs one oscillation

Fix the exterior links outside `Lambda`. Let `nu_0` be any conditional
probability on its interior links, with arbitrary nonnegative density.
This includes the actual conditional weight of `K^g(U,V) rho_k(U)`
when it is defined. Its tilt by the actual bare body is exactly

\[
 \nu_f(dU_\Lambda\mid U_{\Lambda^c})
 =\frac{f(U)\nu_0(dU_\Lambda\mid U_{\Lambda^c})}
        {\int f\,d\nu_0(\cdot\mid U_{\Lambda^c})}.
 \tag{10}
\]

Compactness and (1) make the supremum and infimum of `f` on the fiber
finite and positive. Equation (9) bounds their ratio by
`973^(4 |Lambda|+12 |C(Lambda)|)`. The denominator in (10) lies between
this same infimum and supremum. Thus, as measures on that fiber,

\[
\boxed{
 973^{-4|\Lambda|-12|C(\Lambda)|}\nu_0
 \le\nu_f
 \le973^{4|\Lambda|+12|C(\Lambda)|}\nu_0.}
 \tag{11}
\]

There is no second oscillation factor. For an arbitrary nonnegative
measurable function, (11) gives the same integral comparison. For the
complete original source polynomial `F`, W5's coefficient norm gives

\[
 \left|\int F\,d\nu_f\right|_{h,\rho}
 \le973^{4|\Lambda|+12|C(\Lambda)|}
        \int |F|_{h,\rho}\,d\nu_0.
 \tag{12}
\]

This follows coefficient by coefficient from the triangle inequality;
all retained fields, odd sources, commuting sources, and contact
coefficients retain their exact weights. It is not an order inequality
on a Grassmann algebra.

For a finite family of warning labels `v`, suppose its actual joint
event is measurable in a resampled region `Lambda(v)` and a uniform
exterior conditional bound has separately been proved:

\[
 \nu_0\bigl(\text{all warnings in }v\mid U_{\Lambda(v)^c}\bigr)
 \le E^{|v|},\qquad |\Lambda(v)|\le N|v|.
\]

Equation (11), followed by integration over the actual tilted exterior
law, proves the joint bound `(973^(16 N) E)^|v|`. The stated exterior
conditional hypothesis is essential. The October Gaussian warning
bound below is not automatically this hypothesis.

## 4. Actual local ordered jets and far supports

### 4.1 A finite-rank complex chart

Use the inherited physical color norm
`||ad A|| <= 2 ||A||`, the same normalized SU(2) color convention as W2,
and `s_0=1/227232`. For `j` ordered left increments supported in
`Lambda`, use radii `s_0/(2j ||A_i||_infinity)` when the directions are
nonzero. The chart has the exact order
`U_e(z)=exp(z_j ad A_(j,e)) ... exp(z_1 ad A_(1,e)) U_e`, as required
by the recursion `leftDerivs`. Their total adjoint increment is at most
`s_0`. The W2 chart
gives

\[
 \|M(z)-M(0)\|\le\frac1{432},\qquad
 \|M(0)^{-1}(M(z)-M(0))\|\le\frac14.
 \tag{13}
\]

The finite-rank bound (7) holds on this complex chart as well: the
complex adjoint links are in `SO(3,C)`, and a three-dimensional complex
orthogonal matrix of determinant one still has eigenvalue one. Indeed,
`det(R-I)=det(I-R^(-1))=det(I-R^T)=det(I-R)=-det(R-I)`.
The logarithm fixed to zero at the chart origin has the normally
convergent trace series. From rank and (13),

\[
\begin{aligned}
 \left|\log\frac{f(U(z))}{f(U)}\right|
 &\le(4|\Lambda|+12|C(\Lambda)|)
             \sum_{n\ge1}\frac{(1/4)^n}{n}\\
 &=(4|\Lambda|+12|C(\Lambda)|)\log\frac43,\\
 \left|\frac{f(U(z))}{f(U)}\right|
 &\le(5/4)^{4|\Lambda|+12|C(\Lambda)|}.
\end{aligned}
 \tag{14}
\]

The second bound uses the finite-rank determinant directly, rather than
exponentiating the first bound. Cauchy's formula for the coefficient
of `z_1 ... z_j` now gives

\[
\begin{aligned}
 |\operatorname{leftDerivs}_j\log f(U)[A_1,\ldots,A_j]|
 &\le(4|\Lambda|+12|C(\Lambda)|)\log(4/3)
          (2j/s_0)^j\prod_{i=1}^j\|A_i\|_\infty,\\
 \left|\operatorname{leftDerivs}_j
      \frac{f(U(\cdot))}{f(U)}\bigg|_0[A_1,\ldots,A_j]\right|
 &\le(5/4)^{4|\Lambda|+12|C(\Lambda)|}
          (2j/s_0)^j\prod_{i=1}^j\|A_i\|_\infty.
\end{aligned}
 \tag{15}
\]

There is no `j!` because each complex variable is differentiated once.
Zero directions give a zero derivative. These estimates concern local
fine-gauge directions. They do not replace October's global
polynomially bounded direction norm by a local test class.

### 4.2 The inherited closed words pay the far variation in the original norm

Here a direct corollary of the already proved W2 decomposition gives
the needed stronger norm for its **far part**, without repeating that
construction. Keep its

\[
 s=\left\lfloor\frac{2B+1}{12}\right\rfloor,\quad
 d_B=12(6s)^4,\quad \rho=1-1/4665600,
\]

and its exact scalar labels `Psi_(n,ell,a)` with denominator `ns+ell`,
full collars `X_(n,ell,a)` and origin `o_(a_0)`. A label has at most
`n+1` covering balls, diameter at most `6s(n+1)`, and complex amplitude
at most `d_B rho^(ns+ell)/(2(ns+ell))`. There are at most `81^n`
labels with a given root box. These are literal local functions of
the gauge links, not merely matrices with endpoint decay.

For October integer `q,r >= 1`, put `p=qr` only in the following
estimate. The ordered-jet coefficient sum is bounded using

\[
 1+\sum_{j=1}^r\frac{(2j/s_0)^j}{j!},
 \qquad (1+6s(n+1))^p\le(6s+1)^p(n+1)^p.
\]

At any stronger support exponent `kappa+epsilon_a+epsilon_h`, set
`a_B=81 exp(kappa+epsilon_a+epsilon_h) rho^s`. If `a_B<1`, the
origin-rooted complete scalar jet budget is bounded by

\[
 \gamma_{\mathrm{W5}}=
 \frac{d_B e^{\kappa+\epsilon_a+\epsilon_h}}2
 \left(1+\sum_{j=1}^r\frac{(2j/s_0)^j}{j!}\right)
 (6s+1)^p\,2^p(p-1)!\,
 \frac{a_B}{(1-a_B)^p}.
 \tag{16}
\]

The subscript in (16)--(17) only distinguishes W5's scalar activity
budget from the accretivity margin in Section 2; no norm is changed.
The inherited
`threshold <= 1` was used to bound all its positive powers by one.

Indeed, summing the exact residues gives at most `1/n`, and
`(n+1)^p/n <= 2^p n^(p-1)`. The bound
`sum_(n>=1) n^(p-1) a_B^n <= (p-1)! a_B/(1-a_B)^p`
follows by expanding the derivative of the geometric series into
nonnegative falling-factorial terms. This includes the full scalar
term of each label and introduces no Grassmann-dimension factor.

A label which reads no changed link cancels identically from
`Psi(U')-Psi(U)`, including on the common increment germ. Let `Y` be
the fine endpoints of the changed links, so `|Y|<=2|Lambda|`. W5's
origin-to-hit conversion spends `epsilon_h`; moving the ordered
direction anchor from `o_(a_0)` to a hit `x in X` spends the distinct
`epsilon_a`. The scalar difference costs a further factor two.
Consequently the sum of far differences can be assigned to hits
`x in Y` with total complete ordered-jet price at exponent `kappa`
bounded by

\[
\begin{aligned}
 2|Y|\,(2B+1)^{4p}p!\epsilon_a^{-p}\gamma_{\mathrm{W5}}
 \sum_{d\ge0}(2d+1)^4
       \exp\!\left[-\frac{\epsilon_h(d+1)}{(2B+1)^4}\right].
\end{aligned}
 \tag{17}
\]

The sum in (17) is the exact W5 (15) rational function of
`exp[-epsilon_h/(2B+1)^4]`. The two reserves are separate from the
reserves for connected trees, forced restoration, or outgoing source
decay. Multiplying these scalar germs with any complete source germ
uses W5's original unshuffle product inequality with constant one.

Equation (17) is a genuine volume-uniform original-norm supplier for
the far local replacement logarithm. It does not remove the finitely
many short trace powers, their curvature/channel terms, the affine
extraction, the forced flags, or the thermal symmetry requirements.

## 5. What the actual October invoice accepts

The exact declarations are:

1. `YM/RG/History.lean`, `Rep.eval` and `Rep.Lawful`: a vacuum scalar,
   the actual path channels, masked regular activities, and the full
   forced gas. `Lawful` includes all regular/forced properties,
   `EBound`, `KBound`, and the literal `Moves` symmetry clause.
2. `CONNECTED_ACTIVITY_JETS_E6/Intake.lean`: `Intake` includes
   `Presented.Fits`, those input bounds, the actual `B`, beta band,
   support exponent, and the geometric `Funds`.
3. `Issue.lean`, `Target.issue`: once an actual `Rep` with `Intake`
   and the listed geometric/stamp conditions is supplied, the service
   constructs `Invoices` with `intake`, `GrantBodies`, `acquired Buy`,
   and `vapors`. It does not prove that an arbitrary positive function
   times the old `Rep.eval` is such an input.
4. `ResponsePrice.lean`: `X.dice=Poll.sweep X.relating` is the actual
   common Gaussian measure. Its `alarm_bills` controls one joint
   catastrophe event for every finite set of warning addresses.
5. `Weaving.lean`, `Cash.statements`: it bounds the molecule before
   integration by a common catastrophe indicator times the product
   of amplitude prices, then integrates under
   `(F.order G).prod X.dice`. It never multiplies marginal warning
   probabilities.

These facts distinguish a useful bounded multiplier from a complete
change of input measure. Suppose two actual configuration maps in a
molecule differ only on a deterministic finite link set `Lambda`.
Multiplying the integrand in `Cash.statements` by their ratio (1)
increases its scalar amplitude price by at most `973^(16 |Lambda|)`.
The same single catastrophe indicator and Gaussian joint probability
remain in the proof. This statement also holds coefficientwise for the
complete source integrand.

The support cost is explicit in the inherited chart geometry.
`Splay.lean`, `crewsC`, gives

\[
 |\operatorname{edgesM}(S,H.unionP(p),B)|
 \le H.shapeW(p)\,\operatorname{ballCost}(B)
                         \operatorname{density}(S.patch.L),
\]

where `Tax.lean` sets `density(L)=4L^4` and
`ballCost(B)=(2B+1)^4`. Match the fermionic block to the **actual same**
odd ratio `L=S.patch.L.val`. The companion
[`odd_ratio_and_complex_tube.md`](../odd_ratio_and_complex_tube.md),
(2), (10)--(13), supplies
the physical kernel, full source identity and common bare margin
`2/[L^3(L^2-1)]` in the window `|m| <= 2/[L^3(L^2-1)]`.
By the general-ratio clause after (9), replace `973` by
`1+9L^3(L^2-1)/2`. A replacement confined to that actual chart has
amplitude multiplier bounded by

\[
 \exp\!\left[64L^4(2B+1)^4
 \log\left(1+\frac{9L^3(L^2-1)}2\right)H.shapeW(p)\right]
 \tag{18}
\]

Both occurrences of `L` are the same actual block ratio. At `L=3`,
the logarithm in (18) is exactly `log973`. This general-ratio
extension uses the companion one-step gap theorem, not a claim of
a later-scale uniform gap or a composition of ratio-three blocks.

For a warning-only set `v`, `Alert.lean`, `sigh`, gives each warning
footprint inside a ball of radius `lB+1`. Therefore a replacement
confined to all fine links whose parent lies in these footprints has

\[
 |\Lambda(v)|\le4L^4(2lB+3)^4|v|.
 \tag{19}
\]

Keeping the original `alarm_bills` amplitude

\[
 E(x)=2\operatorname{ballCost}(2B)\,u\,
 \exp[-\xi\sqrt{\operatorname{fineMonitor}(x)}/4],
\]

where `u` is exactly its tubular census constant, the multiplier bound
for the **same joint event** becomes

\[
 \left[
 E(x)\exp\left\{64L^4(2lB+3)^4
                 \log\left(1+\frac{9L^3(L^2-1)}2\right)\right\}
 \right]^{|v|}.
 \tag{20}
\]

The explicit late-entry condition

\[
 64L^4(2lB+3)^4\log\left(1+\frac{9L^3(L^2-1)}2\right)
 \le\frac\xi8\sqrt{\operatorname{fineMonitor}(x)}
 \tag{21}
\]

leaves the bound
`[2 ballCost(2B) u exp(-xi sqrt(fineMonitor)/8)]^|v|`.
For fixed already-chosen `L,l,xi>0`, October's `Delay.monitor_pays`
and `Rate.monitor_cutoff` supply this eventual entry and the same
arbitrarily negative rate. The order is fixed geometry and warning
parameters first, entry scale last. There is no assertion that (18)
can be paid from a fixed small regular-activity exponent: it grows as
`B^4` per shape. The rare-event reserve in (21) is the payment used
for (20).

Equations (18)--(21) are a proved amplitude-level supplier for an
actual localized bare ratio. They do not manufacture a decomposition
of the full factor `f(U)` into such ratios with all outside factors
and normalization retained. In particular `Tropolis.lean`, `slab`
and `transition`, require actual confinement to the chart's physical
lens. A bounded ratio for changes inside a lens can still depend on
the gauge field outside it. The far-word support decomposition in
(17) supplies honest local pieces, but a norm bound alone is not
that full chart identity.

## 6. The first actual coefficient which still needs spatial payment

At zero fine interaction, the exact pre-gauge-integration quadratic
action entering the negative exponential `R_k=exp[-(22)]` is, with
every original source and contact,

\[
 \frac12\chi^TC\bigl(3I-3QM^{-1}Q^T\bigr)\chi
 -\sqrt3\,\eta^TM^{-1}Q^T\chi
 +\frac12\eta^TM^{-1}C^{-1}\eta.
 \tag{22}
\]

The open-word proof in the companion operator note supplies actual
fine-gauge local coefficients and ordered jets of these three kernels.
For the actual conditional law

\[
 \nu_V(dU)=\frac{K^g(U,V)\rho_k(U)f(U)dU}
                 {\int K^g(U,V)\rho_k(U)f(U)dU},
 \tag{23}
\]

the degree-two part of `-log int nu_V R_k` is exactly the
`nu_V` expectation of (22). Higher powers of its zero-body exponent
have degree at least four and cannot change this identity. In
particular the actual quadratic matrix is

\[
 \int\nu_V(dU)\bigl[3I-3Q(U)M(U)^{-1}Q(U)^T\bigr].
 \tag{24}
\]

No conditional reference measure has been substituted in (24).
The companion posterior note proves that its first derivative in a
coarse link direction is the covariance, under the **same joint**
`(U,t)` posterior, of the displayed matrix with the actual score

\[
 \frac{\beta\,\mathrm{penalty}}2
 \operatorname{Re}\operatorname{tr}
 \bigl[\mathrm{colorMat}(A_b)V_b
                   \mathrm{prediction}(U,t)_b^{-1}\bigr].
 \tag{25}
\]

That exact identity includes the denominator derivative. The remaining
mathematical estimate is spatial summability, in the original
polynomially weighted gauge directions and complete source norm, of
these score-insertion covariances and their higher connected
derivatives after (23). Equations (9), (15), (17) and the preconditional
open words do not prove that estimate.

Independently, a literal unchanged October `Rep` also requires its
full `Signed` and unit-translation `Moves`. A fixed thermal direction
and fixed centered raw block partition have a smaller symmetry group;
the prior N15/N16/PR111 audit already records this. The full symmetry
family/geometry compatibility, near-channel subtraction, exact forced
restoration, and the actual interaction body's support prices remain
inputs to any complete invoice claim. When a fine interaction is
present, its body factor multiplies (1); its local oscillation is not
bounded by (9) without a separate supplier.

## Verification and proof status

`verify_local_pfaffian_reweight.py` supplies exact rational controls of
the physical centered path supports, full spin/color one-link ranks,
the raw-Q Gram update factorization, conditional normalization, and
complete coefficient inequalities. Its finite controls do not prove
the all-volume gap, the analytic Cauchy statements, the asymptotic
October invoices, or the physical gas identity. Those claims have
the analytic proofs and explicit remaining hypotheses above.

Proved here: (9)--(12), (14)--(17), and the bounded common-event
multiplier/payment (18)--(21). Inherited, not newly credited: the W2
gap and orientation, W5's full coefficient algebra, connected log,
and native support conversion. Still open: the full supplier for
W5 (41), a lawful coupled input family on the actual trajectory,
and whole C15/C17 criteria.
