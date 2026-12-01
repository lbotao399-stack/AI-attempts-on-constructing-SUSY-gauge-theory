# October RG source contracts and the Majorana transfer boundary

Date: 25 November 2026. Task: `october-rg-inheritance-audit`, [Issue #110](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/110).
Human operator: Li Botao. Source audit author: ChatGPT, GPT-6 Astra Pro,
`upstream_audit` agent. This is an internal AI source audit, not external
refereeing. Route: Wilson--Majorana interface; C13--C17, no credit requested.

The input revisions are PR #8 at `82be13a88f2fc0b8f30fa39f2201da0fc538b63f`,
PR #53 at `124467b82fc5ba98dd409255d531951a3e848a69`, and the existing
[Issue #85 recovery](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/85)
at `20c520299e98e1c669942e54bbc4b8cd8f663b15`. Issue #85 is work by Claude
Code and its labelled Claude agents. Its ownership and source-recovery work
are preserved. This packet checks bounded contracts and applicability;
it does not claim to initiate or replace that recovery.
In particular, the existing `05_running_coupling.md` section 3.4 and
`03_norms_induction.md` sections 8.4 and 10 already distinguish `Income`,
`Remainder` and the changed-measure obligations. The independent source
reads below confirm that distinction. Selected corresponding passages
of recovery notes 02, 03, 05, 12 and 13 were consulted; this is not a
line-by-line review of all thirteen recovery notes.

## 1. What was independently checked

The original source is **OpenAI's 28 October 2026 submission**, preserved at
[`OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464).
The independent group's review package is
[`YM@b379615f559643d30b49fb2e05e1efb83d755fc8`](https://github.com/yang-mills-group/YM/tree/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028).
The latter is the pin already used by PR #53.

Both repositories were freshly cloned. All **9,508** files in the review
package's `submission/` subtree were byte-compared against the standalone
archive: **zero absent and zero different files**. The official command
`python3 scripts/verify.py integrity` exited successfully. It checked the
9,508 submission files, 43 review modules, and four normalized OS definition
correspondences. The full receipt, source hashes, and exact declaration
locations are in [source_audit.json](source_audit.json).

These are source-integrity checks. They are not compilation, axiom auditing,
Comparator checking, or a complete replay of the October construction.
The separate replay receipt in this packet determines what ran in Lean.
The upstream build pins Lean `v4.32.0` and Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`.

The public assessment concerns pure Wilson gauge theory. The literal
[`wilsonLaw`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/PublicWilson.lean)
has a normalized exponential of the Wilson plaquette energy against product
Haar measure. It has no physical Majorana Pfaffian or fermionic source
parameters. A scalar theorem about that measure does not identify a changed
gauge--fermion measure with it.

## 2. III.1: reusable exact blocking, followed by a separate symmetry theorem

| Exact source/declaration | Hypotheses | Conclusion and scope |
|---|---|---|
| `YM/RG/Block.lean`, `YM.RG.StepData.isKernel` | A valid `StepData`, the patch's `Branches` conditions, a real coupling | The actual density is nonnegative, measurable, bounded, integrable in the coarse argument, and has coarse Haar integral one. |
| `YM/RG/Push.lean`, `push_integrable`, `push_integral` | The same `IsKernel`, an integrable function into a real normed space; completeness for the mass identity | The push is integrable and preserves its Bochner integral. The input need not be nonnegative. |
| `YM/Branch/Covariant.lean`, `StepData.channel`, `StepData.covary` | The same branch conditions and exact fine/coarse transformation relation | Signed coordinate permutations and translations preserve the kernel; fine gauge changes induce the corresponding coarse gauge change. |

All names in this table are under `YM.RG.StepData`; full immutable source
URLs and hashes appear in [source_audit.json](source_audit.json).
The mass identity is literally

\[
 \int V\;S.\mathrm{push}\,\beta\,F\,V\,d\mathrm{prior}_{c}(V)
 =\int U\;F(U)\,d\mathrm{prior}_{f}(U).
\]

Thus a fixed finite-dimensional space of original Grassmann source
coefficients can be carried by this gauge push. Signed coefficients and
zeros of the vacuum Pfaffian do not invalidate this linear identity.
PR #53 already contains the related `SignedKernel.lean` contraction and
history statements; they are prior work, not a new theorem of this audit.
The two physical blocking maps must still be distinguished. October's
`Block.lean` defines `density` as a finite branch-weighted sum of
normalized gauge-noise densities. The existing
[Wilson--Majorana exact block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage30_20261124/wilson/exact_blocking.md)
instead fixes each coarse gauge link to the ordered product of three
fine links and integrates its Haar fiber. Mass preservation does not
identify these two maps. Adopting October's gauge kernel would require
the complete source transport and analytic input/output bounds for
that chosen joint block.
Integrability at each finite cutoff supplies no uniform control of the
coefficient spaces as their dimension grows, of critical physical source
ratios, or of a logarithmic interaction after a zero of its scalar part.

The source's **actual curvature-channel reduction is not `isKernel`**.
It is
[`YM.AnalyticBridge.VerifiedReset.Averaging.isotropic`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Isotropy.lean).
Its hypotheses include `G.Simple`, side at least four, `Projects` for the
actual regular activity family, and
`forall s b, Nonempty (A.Moves s b)` for every signed permutation and
translation. `Projects` contains regularity and the actual `EBound`.
`Moves` includes the values and addresses of the activity family; an
informal symmetry of its intended continuum limit is insufficient.

In that file's notation the conclusions are

\[
 \mathrm{total}\,A\,o\,a\,b
 =\begin{cases}\mathrm{delta}\,A,&a=b,\\0,&a\ne b,\end{cases}
 \qquad
 p.\mathrm{threshold}^{2}\,|\mathrm{delta}\,A|\le c.
\]

The accompanying `identity` applies this to the entire absolutely
summable projected curvature quadratic form. It does not identify
fermion mass matrices or first-derivative matrices. For the current
Wilson--Majorana block, the increasing-coordinate forest has an exact
permutation-covariance obstruction, already proved in
`stage40_20261124/extraction/forest_symmetry_and_channels.md`.
The temporal antiperiodic prescription also restricts the fixed-volume
symmetry group. Neither missing hypothesis can be replaced by the
microscopic action's symmetry alone. A proposed changed blocking rule
must supply the source-preserving transformation law and re-establish
the analytic estimates for that rule.

## 3. III.9: a scalar reset is conditional on the physical output

The decisive source is
[`YM/UVNext/COUPLING_RESET/Advance.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/COUPLING_RESET/Advance.lean).
Its `Income` structure explicitly requires the following on the same
actual transferred density and the same trial activities:

1. `catalog`: valid labelled activities, allowances, and continuity/tail
   controls at the fixed addresses.
2. `pos`: strictly positive transferred values at both the flat field
   and the nonflat calibration field.
3. `surplus`: the full two-configuration logarithmic contrast agrees
   with the predicted kinetic and loop contributions within its budget.
4. `slow`: a Lipschitz bound for the trial correction in that contrast.

`correct` solves this scalar calibration problem. `advance` additionally
requires `Remainder`, whose three fields are **full shape control**,
**the stronger forced-activity bound**, and **retention/next-recipe
acceptance**. The input is a continuous curve of the actual admitted
representations, not an arbitrary list of numbers called couplings.

The exact distinction can be read in
[`Reset.lean`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/COUPLING_RESET/Reset.lean).
`Template.ShapeControl` bounds, for every output field, the difference
between the complete trial shape and the actual density relative to
its flat value by a constant times the scalar residual. At a residual
root that bound gives equality at **every** field. Equality at the two
calibration fields alone is not this hypothesis.

The more physical
[`YM.AnalyticBridge.VerifiedReset.Return.reset`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Advance.lean)
has explicit hypotheses `Local`, `Compared`, `Prices`, `Honors`, the
Gaussian construction's `Ringing` and `Cosmos` bounds, the `atlas`
identity, and the paid input curve. `earnings` supplies the Gaussian
integration licenses from that physical data. The theorem returns the
reset with the exact vacuum factor and a bound on the scalar correction.
The complete pure construction assembles its physical suppliers
elsewhere; this bounded audit has not replayed that entire chain.
Changing the measure and full source hierarchy creates new supplier
obligations. Conditional signatures alone imply no gap in the original
pure construction.

The first Majorana gap is not the abstract root-solving argument.
It is to prove these positivity, complete-shape, support, derivative,
summability, source and recipe bounds for one actual Majorana output
on one common critical domain. Positivity of a full thermal partition
integral does not imply positivity at both fixed coarse calibration
configurations. Conversely, a sign-changing pointwise Pfaffian does
not by itself disprove their positivity after the specified push.

`YM.Gauge.slopeConstant` in `YM/Gauge/Colors.lean` is fixed to
`11 * G.casimir / (24 * pi^2)`. This constant enters
`History.Transfer` and the calendar. In the already documented common
SU(2) plaquette convention `beta = 4/g^2`, the pure coefficient is
`11/(3*pi^2)` and the massless Majorana one-loop coefficient is
`3/pi^2`; their difference is `2/(3*pi^2)`. This comparison is existing
PR #53 work. Replacing one literal slope does not prove the new
uniform error bound, the critical gluino-mass tuning, or any resulting
physical trajectory.

**A concrete normalization correction.** The first display of PR #53's
`reconstruction.md` additionally states `beta_lgt = beta/2`. That
translation does not describe the Wilson coefficient fixed by this
repository. The upstream
[`YangMills.energy_eq` and `YangMills.law_eq`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/WilsonBridge.lean)
use exactly the same `beta` in the public and internal laws, and
`wilsonFamily` sets `beta := C.beta` without a rescaling. The private
input's [common prescription](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage30_20261124/wilson/scope_and_packets.md)
fixes the same weight. Its
[one-loop action, equation (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage30_20261124/wilson/ward/compact_one_loop.md)
gives, using the existing notation and real SU(2) fundamental trace,

\[
 \frac{S_W(U)}{g_a^2}
 =\frac{2}{g_a^2}\sum_p(2-\operatorname{tr}_{\mathbf2}U_p)
 =\frac{4}{g_a^2}\sum_p\left(1-\frac{\operatorname{ReTr}_{\mathbf2}U_p}{2}\right)
 =\frac{4}{g_a^2}E(U).
\]

Thus `beta = 4/g_a^2` is the matching of the two literal actions.
The later slope comparison in PR #53 is consistent with this matching;
its earlier unexplained factor of two must not be used in that comparison.
This audit records the correction without editing the independently
owned PR #53 packet.

## 4. III.10: the precise nonlinear output contract

The relevant source endpoints include
`YM.Next.Fluctuations.grants` (`YM/Next/FLUCTUATIONS/Grants.lean`),
`YM.ConnectedActivityE6.Target.issue`
(`YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean`),
`Target.quotesTogether` (`IssuePlan.lean`), and
`YM.PhysicalNext.JointLoad.capital`
(`YM/PhysicalNext/V9_JOINT_ENDPOINT_LOAD/Costs.lean`).
Their pinned paths and hashes are in [source_audit.json](source_audit.json).

`Target.issue` makes the quantifier order explicit: a block-size floor;
then a block size; sufficiently large mismatch width; a positive
per-seed energy constant; a patch satisfying the branch conditions;
window constants and prices; then sufficiently large reference
coupling. The bounds are uniform in the subsequent finite-volume
step satisfying `Works`. Its activity conclusion is quantified over
`K : Rep G f` with **`Intake P T x K` and `Stamp T` as hypotheses**.
The output `Invoices` retains those hypotheses and supplies the
rooted polymer sums, actual packet bounds and Gaussian catastrophe
estimates. `quotesTogether` packages these with renewal estimates;
it does not remove the intake or compatibility conditions.

The pure `Rep` in `YM/RG/History.lean` evaluates as a real exponential
times a real forced gas. The Gaussian covariance and spectral bounds
are those of the actual gauge-fluctuation calculation. They are not a
Majorana propagator estimate. Reuse of the gauge geometry or polymer
combinatorics is appropriate, but the entire joint gauge--Majorana
integration must produce the required labelled activities, every
original source coefficient, the new relevant mass coordinate and
the next source radii. Every determinant, Pfaffian, reference
compensator and vacuum multiplier must occur in the same exact
identity used to price them.

## 5. Consequence for the requested transfer

| Requested inheritance | Audited conclusion | First additional proof |
|---|---|---|
| III.1 reduces the 68 local channels | Its geometric covariance is reusable; actual reduction additionally uses the `Moves`/`Projects` hypotheses of `Averaging.isotropic` and separate fermionic representation theory. | Establish the full joint block/source symmetry, with the actual forest and boundary prescription. |
| III.9 resolves C13--C16 | The scalar calibration mechanism is available. The pure slope and pure output suppliers do not transfer as established Majorana data. | Supply `Income`, `Remainder` and the fermionic mass/kinetic matching on one critical curve. |
| III.10 resolves C12/C15/C17 | Pure energy, covariance and activity estimates furnish reusable sublemmas and a precise interface. `Intake`, `Stamp` and complete output control remain theory-dependent. | Bound the actual next output in the complete next input norm, including every source radius and the physical normalization, and close its iteration. |

The existing C12/C13 component results and the existing October recovery
should be used at their stated scopes. This audit identifies exact
application obligations; it does not award new points or assert that
the interacting supersymmetric continuum limit has been constructed.
