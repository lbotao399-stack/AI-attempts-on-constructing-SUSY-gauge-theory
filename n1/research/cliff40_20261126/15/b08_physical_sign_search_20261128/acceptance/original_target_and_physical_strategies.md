# Original acceptance and the next physical estimate

28 November 2026. Human operator: Li Botao. Internal AI scope reviewer:
ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.

Task: Issue 149, `cliff40-15`, original Wilson–Majorana B08.3.
Read-only scientific input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`;
actual tree: `6da8e88c63de96d5ff8edd83dca3d97cabe8bf13`.
Output scope: this acceptance directory only. This note supplies no
new physical theorem and requests no completion credit.

## 1. Live state and unchanged acceptance

The live PR 166 remains open at the input commit above. A comparison
against the previously published scientific commit is identical:
zero later commits and zero changed files. Issue 149 remains open and
assigned to `lbotao399-stack`. The original condition, canonical ledger,
map 1.4.0 refinement, and the latest Issue handoff were reread.

The existing unresolved leaves are:

| Original leaf | Entire remaining claim | Credit if completed |
|---|---|---:|
| B08.3.3 | Strict negative original integrated numerator on the lower sides of one common mass/coupling family, at every required cutoff | 5/100 |
| B08.3.4 | Strict positive original integrated numerator on the paired upper sides of that same family | 5/100 |
| B08.3.5 | Actual regular masses or controlled original physical residuals, with every remaining existence quantifier | 8/100 |

The unchanged accounting gives

\[
\frac{2021}{50}+\frac5{100}=40.47,\qquad
\frac{2021}{50}+\frac{10}{100}=40.52.
\]

A complete alternative proof of the original B08.3 mass/residual
construction discharges all three remaining leaves by their already
adopted alternative clauses:

\[
\frac{2021}{50}+\frac{18}{100}=40.60.
\]

Therefore two complete compatible sign statements are the narrowest
named pair that passes 40.50. An alternative residual construction is
scientifically sufficient without either endpoint sign, but it must
satisfy the whole original construction. No new scoring subdivision or
partial eight-hundredth award is justified.

## 2. Exact original quantities that the new argument must control

The definitions are equations (2.2), (2.3), and (3.2) of the original
condition. A hat denotes the complete original unnormalized amplitude;
the corresponding normalized amplitude is divided by the same original
thermal partition \(Z_N\). Every product below is a product of separately
integrated full amplitudes:

\[
P=\widehat s_2\widehat\tau_1-
  \widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=
\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1
=Z_N^2\delta,
\]

\[
\mathfrak m=\frac{P}{\widehat\delta},
\qquad
P=m\widehat\delta+
\widehat b_1\widehat\tau_2-
\widehat b_2\widehat\tau_1.
\]

The original \(b_i\) includes its entire linear Wilson and gauge
remainder and the entire cubic gluino term. The original current
identity is

\[
s_1=\partial_0^cc_2-2\tau_1,
\qquad
s_2=\partial_0^cc_1-2\tau_2,
\]

hence

\[
\frac{P}{Z_N^2}
=(\partial_0^cc_1)\tau_1-
 (\partial_0^cc_2)\tau_2.
\]

The derivative is the original centered time difference, evaluated at
\(t=N/3\), not a mass derivative. The current is the complete original
\(\chi=\chi^E+\chi^B\), with spatially summed sink and point probe.
The original spin prescription is spatially periodic and temporally
antiperiodic. All clover leaves, colors and four spinor outputs remain.

The already accepted strict Wronskian theorem gives

\[
c_1\partial_0^cc_1-c_2\partial_0^cc_2>0.
\]

The already accepted common-zero theorem consequently gives

\[
P=\widehat\delta=0
\quad\Longleftrightarrow\quad
\tau_1=\tau_2=0.
\]

At an actual numerator zero, proving either original mixed response
nonzero suffices for admissibility. Positive electric and magnetic
self-responses do not supply this mixed nonvanishing: the existing
full thermal counterexamples retain that distinction.

## 3. The least restrictive physical target

At one fixed positive \(K_0\), retain

\[
g_N^2=\frac{K_0}{\log N},\qquad
t=N/3,\qquad
|m|\le\frac1{2592}.
\]

The original controlled-residual target is

\[
\forall\eta>0\ \exists N_0\ \forall N\ge N_0\ \exists m\in[-1/2592,1/2592]:
\quad
\widehat\delta_N(m)\ne0,\quad
N\left|\frac{P_N(m)}{\widehat\delta_N(m)}\right|<\eta,
\]

over the required periods divisible by three, with the actual choices
or selection information needed by the construction. This is exactly
the existing acceptance. It does not add a prescribed rate, uniqueness,
a nonzero slope, bounded mixing, a gap, a reference comparison, or the
later B08.4–B08.5 conclusions.

The already published strict residual certificate is

\[
P_N(m)^2-
\left(\frac\eta N\right)^2
\widehat\delta_N(m)^2<0.
\]

Its strictness forces the denominator to be nonzero. It avoids a
separate determinant lower bound as a logical prerequisite for a
physical existence argument. The existing certified evaluator does
not prove that this inequality is achieved.

### Finite prefix

For a residual construction the finite prefix needs regular masses
inside the cap; its residuals need not already be small or zero.
The accepted calibration proves that the denominator is a nonzero
mass polynomial for \(3\mid N\), \(N\ge36\), and \(\beta\ge4\).
Choosing the permitted \(0<K_0\le1\) puts
\(\beta_N=4\log N/K_0\) in that range at every such period.
There are therefore regular masses inside every
nonempty cap interval. A search over rational masses, evaluating the
complete denominator with certified error until a nonzero enclosure is
obtained, terminates at each such fixed period.

Thus an actual eventual residual theorem can be completed over any
finite required prefix using already proved regularity. A full
\(N=36\) critical-root or endpoint-sign evaluation is not intrinsically
required by this route. In contrast, the two named sign leaves must
cover the entire paired endpoint family claimed for them.

The allowed fixed \(K_0\) may be small. It may not shrink with \(N\),
and the two sides may not use different constants. The older
\(K_0=1\) conditioning application is not a new acceptance restriction.
If another physical output coupling is prescribed, it must remain
satisfied by the same search. A bare-coupling choice does not solve an
additional output-coupling equation.

## 4. Critical assessment of the current scientific approaches

### A. Full Ward variation and Haar integration by parts

The promising new task in `/root/integrated_tuning` is an explicit
identity for the actual original integrand, obtained from the full
Ward variation. Its proposed starting quantity is the original
\(P-m\widehat\delta\). A complete divergence can be integrated
exactly on the original compact link group without treating a
sign-changing Pfaffian law as positive.

This would be genuine physical progress if the remaining full
integrated term can be oriented or bounded relative to the original
denominator at selected actual masses. An absolute remainder estimate
alone is insufficient. If the argument instead addresses the displayed
strict residual certificate directly, its squared integrated
amplitudes require four independent complete gauge histories. The
two-history pointwise square is a different quantity.

The previous finite-regulator existence theorem for a rational
divergence correction is not a supplier of the actual correction.
A new result must exhibit and verify the original-field correction
or derive the needed integrated inequality by another complete
argument.

### B. Hypercubic symmetry and spin-structure comparison

The all-antiperiodic intermediate law may have an exact axis
permutation symmetry. An axis permutation also sends the temporal
separation to a different axis, changes the spatially summed sink
hyperplane, transforms every current index, and moves the centered
difference. Consequently symmetry of the vacuum measure alone does
not imply equality of electric and magnetic responses at the
original temporal separation.

A valid cancellation must transform the complete source and compare
the resulting tensor components. Restoring the physical spatially
periodic law additionally requires the actual complex or signed
source integral, including its normalization and rough contribution.
The published winding comparison bounds complete source norms, not
Pfaffian phases or individual coefficient ratios.

### C. Smooth-field spectral gap and topological Pfaffian sign

The published negative-endpoint theorem supplies a full singular gap
on the stated all-plaquette smooth event. It makes the Pfaffian
nonzero there, but a nonzero real Pfaffian has a separately determined
sign on each connected component. A path from the free field covers
only components reached by a path staying in the proved gap domain.

Even a complete positive-sign theorem on that whole smooth event
would leave the orientation of the mixed original current numerator
and the signed rough contribution to be proved. The prepared exact
smooth-field negative-numerator example at positive bare mass already
rules out a universal pointwise positive-numerator argument on that
event. It does not decide the full integrated numerator.

### D. Complete thermal positivity and local singularity geometry

The full transfer representation supplies positive self-correlations,
the strict Wronskian, and strict real electric/magnetic derivative
Gram structure. The original numerator is an oriented mixed expression;
these positive forms do not determine its sign. The existing complete
auxiliary thermal examples realize both orientations.

At a common numerator/denominator zero, the proved order comparison
allows nearby regular residuals only when the numerator has larger
vanishing order. That theorem does not assert that a common zero with
this property occurs. Generic coupling choices can exclude algebraic
specializations, but do not establish a real root or the required
eventual residual.

### E. Absolute tail estimates

For any fixed positive \(K_0\), positive \(a\), and finite positive \(p\),

\[
\log\left[
N^{-p}\exp\left(\frac{aK_0N}{\log N}\right)
\right]
=\frac{aK_0N}{\log N}-p\log N
\longrightarrow+\infty.
\]

An available polynomially small absolute rough error therefore cannot
be declared small relative to an actual signal that has not been
excluded from this smaller scale. Choosing a very small fixed
\(K_0\) does not remove this issue. A new direct identity for the
integrated ratio is preferable if it can bypass that missing
signal comparison.

## 5. Precise source paths

All canonical paths below refer to the input commit above. The source
blobs actually rechecked in this turn are recorded in
`live_scope_snapshot.json`.

| Needed definition or accepted input | Repository path |
|---|---|
| Complete B08.3 acceptance and all five children | `n1/milestones/ledger.json` |
| Unchanged-parent and alternative-discharge rules | `n1/milestones/B08_refinement_1_4.md` |
| Original currents, mass, determinant, coupling and residual prescription | `n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/original_condition.md`, sections 1–3 |
| Full original variation and cubic Ward defect | `n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/current_and_ward.md` |
| Full physical strict Wronskian | `n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md` |
| Actual graph conditioning and certified evaluation | `n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/conditioning/constructive_complete_physical_conditioning.md` |
| Local common-zero classification | `n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/tuning/original_ward_common_zero_geometry.md` |
| Complete numerator calibration and limitations | `n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/full_ward_numerator_calibration.md` |
| Denominator calibration used for finite-prefix regular masses | `n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/absolute_original_determinant_anchor.md`, equations (1)–(4), (42) |
| Published negative-gap, full-source winding, and Haar-divergence packet | `n1/research/cliff40_20261126/15/b08_integrated_certificates_20261128/` |

The earlier local `sign40p50` packet was also read for its complete
three-current Gram bound and its smooth original-field negative
numerator witness. Those locally prepared calculations are not
misidentified as new work or as later published input.

No actual original numerator sign, actual critical mass, or eventual
physical residual has been established by this scope review. The
accepted score remains \(2021/50=40.42\).

