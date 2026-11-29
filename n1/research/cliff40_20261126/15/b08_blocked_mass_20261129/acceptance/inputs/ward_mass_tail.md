# A finite-volume bound for the complete remainder's Ward mass response

26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, odd_calendar agent.
Issue 150 / Cliff40-16; Wilson–Majorana; frozen gate B08.
Branch base: `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
Mathematical main input: `d7bd2c16ec772371aa3fbef24efab61c61e97b0a`.
Prior Ward supplier: PR167 science `a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb`.

**Result.** On the accepted complete first Wilson-block domain, the six
full first-momentum Ward mass readouts of the entire C13 remainder obey
the explicit bound (1) below. It decreases exponentially in the smallest
coarse period, with a constant uniform in the admitted positive coupling
and original signed mass interval. This improves the earlier absolute
remainder supplier specifically for these readouts. It does not bound
the physical normalized supercurrent Ward ratio or its mass derivative.

The scalar body, all original sources, all four spinor positions, all
three adjoint colors, and every nonlinear retained interaction remain in
the exact functional. A local coefficient readout does not restrict the
integrated field space. The proof uses the already proved **first-step**
cover comparison; it does not establish that comparison for a later
interacting step.

## 1. Statement in the inherited constants

Use the actual guarded local-staircase branch of the complete
coarse-analytic first-step theorem, at identity coarse base. Set the
extraction exponent `a_ext=b>0`, where `b` is the cover theorem's support
reserve. The complete input has support exponent `4b`, coarse Pauli
exponential radius `rho>0`, retained radius two, and the unchanged
strictly positive radii of every original source. Impose all the source
theorem's common-domain restrictions, including `4b<=sigma/2`.
As in the prior Ward supplier, `r_C=min(rho,1)/24` is the admitted Cayley
radius. Let `L` be the smallest coarse period and assume `L>=9`.

The exact remainder is the physical first-step logarithm minus the
vacuum and all 67 fixed C13 representatives, with the source's actual
finite-torus tests. The response seminorm is exactly the six full
curvature-label matrices of the first momentum jet used in PR167;
Section 2 spells out its finite-volume convention.

Then

\[
\boxed{\begin{aligned}
&\|\text{six mass-response readouts of }gQ_\xi
                         (\text{entire C13 remainder})\|\\
&\le81e^{-bL/4}\Bigg\{
 \left(12+\frac{8g^2}{r_C^2b}
                 +\frac{24948e^{3b}}{b^2}\right)
                 [C_\chi+\epsilon_{\rm guarded}(g)]\\
&\hspace{31mm}
 +\frac8{r_C^2b}\left[
 C_{\rm comp}\,472716e^{26244a}
       +\frac{g^2}{2}(L_E+C_{\rm comp}L_f)\right]\Bigg\}.
\end{aligned}}
\tag{1}
\]

Here `a` inside the stationary-action constant is its **earlier scalar
input exponent**, not `b`. Every other constant is exactly the one in
the complete reference budget, equations (18), (22), (23). In particular
`L_E` is the single local-staircase Gaussian logarithm bound. There is
no added stationary-Hessian or stationary-Haar reference term.

The admitted first-step theorem gives `g<=1/4` and
`epsilon_guarded(g)<=sigma/2`. Therefore (1) has the coupling-independent
consequence

\[
\boxed{\begin{aligned}
&\|\text{six mass-response readouts of }gQ_\xi
                         (\text{entire C13 remainder})\|\\
&\le81e^{-bL/4}\Bigg\{
 \left(12+\frac1{2r_C^2b}+\frac{24948e^{3b}}{b^2}\right)
                         (C_\chi+\sigma/2)\\
&\hspace{31mm}
 +\frac{8C_{\rm comp}\,472716e^{26244a}}{r_C^2b}
 +\frac{L_E+C_{\rm comp}L_f}{4r_C^2b}\Bigg\}.
\end{aligned}}
\tag{2}
\]

These are sufficient constants, not assertions that the actual response
has a matching lower bound. The exact finite-volume response need not
vanish. In particular the shortest-lift convention does not commute
with products of winding kernels; Section 7 gives an exact control.

## 2. The unchanged variation and the precise readout

Use the original prescribed coarse version of the Wilson variation,
with its canonical retained field and the same coupling:

\[
\begin{aligned}
 Q_\xi U_{x\mu}&=v_{x\mu}U_{x\mu},\\
 gv_{x\mu}^{a}
 &=\frac{g^2}{2}\left[
 \chi_x^{aT}C\gamma_\mu\xi_x+
 (\operatorname{Ad}U_{x\mu})^{ab}\chi_{x+\mu}^{bT}C\gamma_\mu\xi_{x+\mu}
                  \right],\\
 gQ_\xi\chi_x^a&=-\gamma(F_x^a)\xi_x.
\end{aligned}
\tag{3}
\]

The color labels in (3) are the original adjoint labels; the spinor
indices remain complete inside the displayed matrices. Its normalization
is that of `current_and_ward.md`, (15). The operator `gamma(F)` is
the sum over all six curvature planes, as in that source. The clover,
the endpoint average, and both temporal signs are unchanged.

First keep **all** open coefficients of the commuting parameter `xi`,
with weight one, and all retained and original-source coefficients.
The parameter and retained spinor both have their original
antiperiodic temporal continuation. Original source variables are
spectators for this prescribed variation; the gauge dependence of
every source coefficient is still differentiated.

For the readout, take the source-free coefficient linear in the physical
anti-Hermitian connection and linear in the retained spinor. The
connection is placed at its link midpoint. Keep the complete open
parameter coefficient list until its displacements and thermal signs
have been assigned. Use all shortest torus lifts of each spinor
displacement, with equal weights for ties and the original factor
`(-1)^(temporal winding)` on each lifted spinor. On a cover graph use
its common graph lift. Then read the coefficient with no derivative
on the parameter and with one power of the opposite connection/spinor
momentum. This is the formal local constant-parameter jet of the prior
supplier; it is not a globally constant physical thermal test.

For each ordered plane `mu<nu`, read the coefficient corresponding to
`A_nu p_mu`, with the common factor `i` of one ordinary derivative
removed. These are the six curvature slots used in the prior mass map.
A general remainder may have other first-jet entries: those are retained
in the functional and in the bound used to estimate the six readouts.
For each slot keep its full four-by-four spinor matrix and the entire
two-adjoint color tensor. The squared norm is the sum of their squared
Frobenius norms over all six slots and all physical colors, divided by
three. Global color covariance identifies the tensor as the full color
identity times its common spinor coefficient. No physical color is
selected.

All parameter-gradient coefficients and seam terms are still in the
full variation. Relating this local jet to the original physical
current functional requires the same current/thermal comparison as
before.

## 3. Complete reference accounting before differentiating

The exact first-step logarithm is the sum of its extensive scalar
constant `k(g)V_c`, its stationary gauge action, its single
local-staircase Gaussian logarithm, its fine Pfaffian logarithm,
its retained quadratic reference, and the complete guarded interaction.
Signs do not affect the following absolute budgets.

The three nonconstant scalar references have the combined coarse-rooted
budget

\[
 81\left[
 \frac{C_{\rm comp}\,472716e^{26244a}}{g^2}
             +\frac{L_E}{2}+\frac{C_{\rm comp}L_f}{2}\right].
\tag{4}
\]

The full retained quadratic reference has budget `81 C_chi`. The
complete guarded interaction has budget `81 epsilon_guarded(g)`.
This last interaction includes **its scalar part**, all original-source
mixed/contact terms, every retained degree, and the actual Haar and
guarded Jacobian. It is charged to both differentiation terms below.
It is not asserted to be a function of the retained fermions only.

The exact extensive constant has zero variation and the same per-site
value on every torus and on the cover. It contributes neither a Ward
tail nor a mass coefficient difference. No physical normalization is
divided out by this observation: the constant remains in the density.

The gauge part of `gQ` has a factor `g^2`. The retained differentiation
part annihilates every scalar reference in (4). These exact facts are
why the original inverse-square coupling cost in (4) does not appear
as a divergent mass-response bound. The scalar part of the guarded
interaction is nevertheless still covered by the larger two-term price.

## 4. Match full graphs before applying the thermal readout

Use the actual first-step cover-template theorem, Sections 1–2. Its
complete labelled expansion has the same local coefficient on a torus
and on the cover whenever the full connected declared graph has
diameter less than `L/4`. This statement includes every original
source, covariance collar, compact integration label, complete path,
and sign. It is not atomwise gauge invariance.

At support exponent `2b`, each of the two unmatched graph collections
has norm at most its original `4b` budget times `exp(-bL/4)`.
Thus their difference has the sum of these two bounds. Apply this
separately to each actual reference family and to the **whole** guarded
interaction. The proof of the cover theorem applies to those same
finite graph rules; no new coefficientwise covariance premise is needed.

It remains to justify doing the readout after (3). A gauge variation
of a read link attaches its endpoint spinors and parameter on that
same link; the original support contains both endpoints. A retained
variation attaches a single actual clover leaf to the varied site.
It adds at most three vertices and stays within lattice distance two
of that site. All original vertices and paths remain in its support.

Consequently, for a matched graph, every displacement among the newly
read connection midpoint, parameter, and retained spinor has each
coordinate of absolute value strictly less than

\[
                       L/4+2<L/2\qquad(L\ge9).
\tag{5}
\]

Its relative graph lift is therefore the unique shortest lift for
each of these legs. This comparison must be made for the **two open
spinor legs separately**, before reading the zero-parameter-derivative
coefficient. Their temporal transition signs coincide with those
of the lifted paths. In the varied link, their product is periodic;
in a varied retained spinor, the parameter carries precisely its
required antiperiodic sign. Shifting the root through a temporal seam
does not change the paired coefficient. Every shortest-lift tie belongs
to the unmatched collection, where all its signed terms retain their
absolute sum bound. No tied term is dropped or assigned a chosen sign.

Thus the finite and cover Ward readouts agree term by term on the
matched collections. All disagreement is bounded by varying the two
complete unmatched collections. An added leaf can move the root;
the prior Ward estimate already pays the complete 33-offset root
incidence, so there is no additional unpriced root assumption here.

## 5. The bulk first-momentum response and finite mass matching

The summed scalar Ward and large-gauge theorem proves that the actual
cover scalar engineering jet has no terms of degrees one, two, or
three, modulo integrated derivatives. Its four possible
Chern–Simons coefficients are excluded by the source's explicit
large-gauge test and common cover comparison. Infinitesimal covariance
alone would not suffice. This is a theorem about the complete summed
scalar functional, not about its separately displayed references or
its individual contour atoms.

For the present first-momentum `A chi` response, a scalar contribution
could only come from a quadratic connection term with one derivative,
or from a lower connection term combined with the first variation of
the endpoint transport. The preceding scalar theorem excludes all
those possibilities. A scalar term of engineering degree at least
four first contributes at momentum degree at least two. Hence the
full scalar bulk contribution to the six readouts is zero.

The source-free retained terms of degree at least four cannot contribute
to an output coefficient with one retained field: the two parts of
(3) respectively raise and lower retained degree by one. No original
source coefficient can contribute to the source-free coefficient when
its source variables are spectators. These statements only identify
which coefficients enter this readout; all the other coefficients
remain in the full variation.

For the complete retained quadratic, the source's full Clifford and
color identities give the bulk first-momentum response

\[
        \big(\gamma_\mu\gamma_\nu M(0)\big)_{\mu<\nu}.
\tag{6}
\]

Here `M(0)` is the actual cover quadratic symbol at zero momentum,
with the full spinor matrix and invariant color tensor. It is a
bulk analytic coordinate, not a physical zero thermal momentum.
The six mass matrices are exactly the six in C13, and the prior
coefficient theorem proves the exact identity

\[
 \sum_{\mu<\nu}\|\gamma_\mu\gamma_\nu M(0)\|_F^2
                   =24\sum_{\text{six masses}}|\text{coefficient}|^2.
\tag{7}
\]

The norm convention in (7) is the full color norm divided by three
as in Section 2. There are no suppressed spinor rows.

On the finite torus, C13 reads all six masses from its actual shortest-
lift quadratic symbol at zero. The difference of that quadratic and
the cover quadratic comes only from the retained Gaussian and guarded
interaction. By Section 4 its complete norm is bounded by

\[
      162[C_\chi+\epsilon_{\rm guarded}(g)]e^{-bL/4}.
\tag{8}
\]

The C13 coefficient estimate (5), which costs one half for each
mass coefficient at retained radius two, therefore gives

\[
 |\text{each finite mass coefficient}
       -\text{its cover coefficient}|
 \le81[C_\chi+\epsilon_{\rm guarded}(g)]e^{-bL/4}.
\tag{9}
\]

Equations (7)–(9) bound their complete mass-map difference by

\[
       972[C_\chi+\epsilon_{\rm guarded}(g)]e^{-bL/4}.
\tag{10}
\]

Finally each of the 67 subtracted representatives is local on a graph
that has no readout aliasing when every period is at least nine.
The complete clover-pair and kinetic attachments have coordinate
displacements at most `5/2`, as the actual leaf enumeration in the
checker verifies; this is strictly below `L/2`.
The vacuum has zero variation. The six mass representatives give
exactly (6) for the finite extracted masses. Every kinetic
representative has a central-difference symbol with zero constant term,
so its response begins at momentum degree two. Every gauge
representative is a product of two clovers, each with zero constant
linearized curvature symbol, so its response likewise begins at
momentum degree two. This includes the orientation-odd combination;
its nonzero finite clover defect is not discarded. Thus the first-
momentum response of the whole subtracted representative list is
exactly the finite mass-map term.

## 6. Quantitative payment for the unmatched Ward graphs

The prior complete Ward theorem, (19), applies directly to each complete
unmatched collection. With input exponent `2b`, output exponent `b`,
and analytic radius reduced from `rho` through `r_C` to `r_C/2`,
the gauge differentiation price is

\[
                          \frac{16g^2}{r_C}.
\tag{11}
\]

The retained differentiation price, including the 33 possible added-root
offsets and the complete clover leaves, is

\[
                          \frac{49896e^{3b}r_C}{b}.
\tag{12}
\]

The scalar references (4) pay only (11); the retained reference and
the complete guarded interaction pay both (11) and (12). All original
source radii and the retained radius two remain unchanged.

At output support exponent `b` and Cayley radius `r_C/2`, the complete
first-momentum readout costs

\[
                         \frac1{4r_C b}.
\tag{13}
\]

Indeed one physical connection coefficient costs `1/(4s)` in a
Cayley radius `s`, one retained coefficient costs `1/2`, and the
complete first displacement moment costs `1/b`. Substituting
`s=r_C/2` gives (13). The full open-parameter coefficient list and
all spin/color entries were summed before applying this bound.

The two unmatched collections contribute a factor two. Multiplying
(11)–(13), with (4) and the retained/interaction budgets, bounds the
finite-minus-cover Ward readout by

\[
\begin{aligned}
81e^{-bL/4}\Bigg\{&
\left(\frac{8g^2}{r_C^2b}+\frac{24948e^{3b}}{b^2}\right)
                   [C_\chi+\epsilon_{\rm guarded}(g)]\\
&+\frac8{r_C^2b}\left[
 C_{\rm comp}\,472716e^{26244a}
             +\frac{g^2}{2}(L_E+C_{\rm comp}L_f)\right]\Bigg\}.
\end{aligned}
\tag{14}
\]

The entire finite remainder response is the sum of this difference
and the mass-map difference (10). This proves (1). Substituting the
actual admitted bounds `g^2<=1/16` and
`epsilon_guarded<=sigma/2` proves (2). The inverse-square stationary
cost has been multiplied by its actual `g^2` gauge variation before
estimating; it has not been declared absent from the action.

## 7. Why the finite response is not asserted to be zero

There is an exact shortest-lift obstruction even before any analytic
estimate. On a temporal circle of length ten the allowed spinor
momenta satisfy `exp(10 i p_0)=-1`. Therefore

\[
 \sin p_0\sin(5p_0)=\cos(4p_0)
       \quad\text{at every allowed thermal momentum},
\tag{15}
\]

although the first expression has zero value at the analytic origin
and the shortest-lift interpolant on the right has value one.
Multiply by `sin p_1`. The unfolded product has no degree-one term,
whereas the folded interpolant has degree-one coefficient one in
`p_1`. The underlying quadratic symbol
`sin(5p_0) sin p_1` has zero value at the origin. It is even under
simultaneous momentum reversal and can carry the complete scalar
mass spinor matrix and color identity. A clover variation in plane
`03` supplies the temporal sine and an open `A_3` label; its folded
term is then one of the six read slots (`A_3 p_1`).

This is an exact finite Fourier-algebra control of a long thermal
coefficient, not an assertion about a measured Wilson output. The
full color and spinor matrices can be retained throughout it. Its
support reaches the unmatched collection; (5) does not apply to it.
It shows why the proof compares full lifted graphs before the local
readout instead of replacing a finite C13 mass match by a zero
remainder Ward response. The other finite controls in the accompanying
program preserve all shortest-lift ties and both spinor seam signs.

## 8. Use toward B08 and remaining physical estimates

This supplies an actual first-step estimate for the mass-remainder
term in the prior coefficient-conditioning identity. In the infinite
cover it is zero for the exact bulk mass extraction. At finite volume
the difference from the actual finite C13 extraction is paid by (1).
It is not necessary to charge the entire large remainder norm to
that first-momentum term.

The physical first-step density is the same original normalized
81-path Wilson gauge block and increasing-coordinate forest Majorana
block used by the existing actual-law mass-response estimates. Its
lift is `D_W+Q^dagger Q`; its complete retained quadratic reference
is `3I-3QGQ^dagger`; its original-source contacts stay inside the
independent forest Haar integral. At identity coarse base the positive
restrictions of the two first-step theorems may all be imposed on
their common intersection. Their different coordinate expansions
do not change that exact compact density. No transfer of their
different analytic norms or intrinsic base-locality claims follows
from this observation.

The proof does not identify these local mass coefficients with the
original separated supercurrent Ward mass. The complete induced versus
prescribed variation, gauge/Majorana kernel contacts, actual physical
source normalization and signed denominator, current and parameter-
gradient comparisons, and a common admitted interacting history remain
necessary. Later steps need their own complete cover supplier and
source domains; the first-step theorem is not reused without them.

There is no analogous zero statement here for the second-momentum
gauge/kinetic response. Finite C13 gauge probes can contain higher
engineering terms, as the prior exact counterexample demonstrates.
The canonical gauge/kinetic normalization and the orientation-odd
coefficient remain in the Ward kernel and in the functional. This
packet proves no coupled trajectory, endpoint signs, physical Ward
slope, full B08 acceptance, or new milestone score. No Lean theorem
is claimed.

## 9. Pinned sources and verification

Exact repository paths, immutable commits, Git blobs, SHA-256 hashes,
and uses are recorded in [source_registry.json](source_registry.json).
The main inputs are frozen at the mathematical main commit above:

- [Full Wilson variation, (15)–(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
- [Actual C13 finite extraction, Sections 1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage40_connected_20261124/extraction/full_output_finite_cutoff_extraction.md).
- [Complete canonical norm, Section 1 only](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage40_connected_20261124/extraction/full_covariant_extraction.md). Its older atomwise-covariance premise is not imported.
- [Actual guarded first step, (12)–(16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage40_connected_20261124/compact/complete_coarse_analytic_first_step.md) and [the complete reference split, (18), (22)–(23)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage40_connected_20261124/extraction/complete_reference_budget.md).
- [First-step cover templates, Sections 1–3 and (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage40_connected_20261124/extraction/cover_templates_and_bulk_jets.md) and [summed scalar Ward/large-gauge proof, Sections 2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage40_connected_20261124/extraction/summed_scalar_ward_and_chern_simons.md).

The separately reviewed PR167 inputs are
[the complete Ward prices and readout, (19), (26)–(27)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb/n1/research/cliff40_20261126/12/ward_remainder/remainder_response.md)
and [the full mass Gram identities, (7), (15)–(16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3c92ebe98b97760e2f42b88dafa5c57f697938cb/n1/research/cliff40_20261126/12/ward_coercivity/full_ward_coefficient_conditioning.md).
Their two Markdown files are vendored byte-identically under `upstream/`
because the input PR is still unmerged. The checker authenticates these
copies against both immutable Git blobs and SHA-256 hashes, so a fresh
checkout does not depend on the authors' shared previous worktree.

`verify_ward_mass_tail.py --check` replays exact full Clifford/color
identities, the coefficient constants, thermal shortest-lift and
seam fixtures, the long-support failure (15), and the source hashes.
Its finite controls do not prove volume uniformity or large-gauge
exclusion; the analytic proof and the explicitly cited source
theorems establish those statements.
