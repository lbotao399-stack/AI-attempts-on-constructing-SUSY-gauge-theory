# Historical internal execution checklist

**This file is not the canonical scientific ledger and awards no
construction points.** The thirteen-item checklist was prepared before the
repository's canonical milestone map was inspected. Its former title and
filename are retained to preserve the history; its assessment is now
explicitly limited to internal execution items.

The canonical ledger is map **1.0.0**, with **75 milestones and 100 weighted
points**, pinned at
[`a25ea6491ecb34f4d2ba52b31e75d47cc308b63a`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/milestones).
The separate [AI scope review](../coordination/reviews/pr1-finite-source-errors.md)
compares the new results with that map's unchanged acceptance conditions.
**The canonical increment from these results is zero on every route.**

The old labels `G01` through `G13` below refer only to this historical
checklist, identified as `susy-current-route-13-v1`. They are **not** the
canonical obstruction identifiers `G01` through `G29`; in particular the
internal algorithm item `G06` is unrelated to canonical obstruction `G06`.
Canonical scientific milestones use `A01` through `F10` within their
respective categories.

The baseline is the published commit
[`6eda9b504546c313b0f1a614fe41bccf51299ad6`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6eda9b504546c313b0f1a614fe41bccf51299ad6):
**7 / 13 internal items covered**. This means that their stated, restricted results
have written proof evidence and recorded checks in that revision. It is
not a new independent proof of every inherited analytic argument.

At the published PR #1 output
[`a2f216badd57bb149553180bbb9ffd41689599a4`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a2f216badd57bb149553180bbb9ffd41689599a4),
separate AI analytic review and replay support **8 / 13 internal items
covered**, with only the old local item `G06` newly covered. This records a
finite algorithm for the specified physical small-field stationary
problem. It is **not a theory score increase**. The auxiliary joint-BV
construction has not been matched to the full physical compact measure.

The integrated main revisions
[`a3eea9cfaed4185718b40d410fa59f5ce72e2090`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a3eea9cfaed4185718b40d410fa59f5ce72e2090)
and
[`3287c5d9ddcb8c2b53ce05b93586fa6d3d6a69bb`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3287c5d9ddcb8c2b53ce05b93586fa6d3d6a69bb)
provide no automatic scientific credit for added commits, documents or replay programs.
Their stronger physical source, time-slab and prescribed singular-window
estimates are recorded at their actual scope.

## Canonical assessment remains unchanged by this contribution

| Route | Pinned canonical assessment | Increment from these two results |
|---|---:|---:|
| `native_original` | 24/100 | 0 |
| `native_corners` | 26/100 | 0 |
| `wilson_majorana` | 32/100 | 0 |

These totals are the pinned assessment, not a new re-evaluation of every
current branch. Its main-only totals `20/21/0` refer to assessed main
`56d3c3d41039713b0c9928c83086028f0065b81b`. The canonical workflow keeps
the three routes separate. This checklist does not modify their statuses,
weights, acceptance statements, evidence pins or generated assessment.

The finite stationary algorithm remains an auxiliary method under canonical
**B10**, obstruction **G09** (unmatched local BV density) and obstruction
**G21** (stationary averages are not the actual thin-edge physical block).
It does not perform the gauge integration required by **C11** or bound
the complete physical defect required by **E07**.

The sourced quantum result strengthens already-complete native-original
**A03/A04, C08 and E05** and adds partial evidence toward **C14, D01 and
E07**. It does not bound the retained full-source partition ratio, establish
physical-cutoff convergence, or control the complete source-weighted Ward
defect. The `exp(C V)` envelope is also insufficient for **B05** and **C18**.
No new four-corner or Wilson application is claimed.

The historical criteria, internal baseline statuses and correction record are also
stored in [construction_scorecard.json](construction_scorecard.json).

## Historical internal items and baseline evidence

| Internal ID | Required result and exact scope | Baseline | Evidence / remaining obligation |
|---|---|---:|---|
| G01 | The actual finite-cutoff compact massless adjoint measure is well defined and gauge invariant, with a strictly positive source-free partition; sectors and kernels are included. | 1 | [Gauge measure](gauge_measure.md), [massless partition](massless_partition_bound.md), [normalization](sector_normalization.md). |
| G02 | Every fixed finite ordered physical gluino source has an exact unnormalized formula through zero-mode saturation, with the original normalization. An invertible-field-only formula is insufficient. | 1 | [Source/block identity](fermion_refinement.md), [finite source endpoint](gluino_source_mass_endpoint.md). |
| G03 | Auxiliary heat cutoff and gluino regulator mass can be removed with quantitative errors for the stated normalized finite-source lists in the full gauge integral at fixed physical gauge spacing. | 1 | [Heat refinement](fermion_refinement.md), [mass removal](gluino_source_mass_endpoint.md). This does not identify auxiliary refinement with the physical continuum limit. |
| G04 | An analytic all-orders classical BV master-action germ exists for the specified joint stationary block, with every required canonical slot. Finite Taylor cancellation alone is insufficient. | 1 | [Joint classical construction](joint_bv.md), [reference backgrounds](flat_background_block.md). Its domain is a local germ. |
| G05 | On the specified physical small-field ball, all aliases are retained and stationary field, action, tangent-response and physical Ward-residual errors are quantitatively controlled. The gauge-fixing variation remains explicit. | 1 | [Full-mode stationary proof](nonconstant_stationary_control.md), [exact replay](nonconstant_stationary_control.py). |
| G06 | A finite computable solver for the **actual smooth block** includes certified multiplier evaluation, every omitted alias, full residuals and stopping, field/action/response errors, and a proof of termination for a requested attainable tolerance. | 0 | An infinite-inverse Picard oracle, exact Fourier multipliers supplied as an oracle, or finite matrix examples do not close this gate. See the detailed test below. |
| G07 | The full graded stationary approximation has explicit bounds for ghost, antifield and rigid-ghost responses and the complete BV defect, including the linear and quadratic residual terms. | 0 | The [off-stationary identity](stationary_residual_control.md) and [finite graded replay](stationary_bv_residual.py) exist. The general quantitative response estimates are missing. |
| G08 | The selected quantum BV density is identified with the physical compact Haar–Berezin density for the required normalized sources, or the route is explicitly replaced by an equivalent direct construction. | 0 | The [finite-volume quantum germ](finite_volume_quantum_bv.md) chooses a density; it does not identify the physical measure. Density/source transport and domain terms must be controlled. |
| G09 | The omitted high spectrum of an **actual physical supercurrent insertion** has an error tending to zero under the original fluctuating measure, with contact subtraction and normalization retained. | 1 | [Supercurrent subtraction](supercurrent_contact_subtraction.md), [physical spectral reconstruction](separated_gluino_spectrum.md). A bound only for artificial unit-norm rows would not suffice. |
| G10 | The complete **normalized nonperturbative SUSY Ward defect** tends to zero for the required generating family of renormalized physical insertions, including the retained low spectrum, source variations, contact terms and measure/domain terms. | 0 | [Quantum criterion](quantum_ward_control.md), [current channels and conditional consistency](supercurrent_channels.md). A fixed-cutoff weak-coupling limit, one background or one temporal channel is insufficient. |
| G11 | A common nontrivial four-dimensional continuum hierarchy exists for the required normalized bosonic and fermionic correlations of the identified adjoint-Majorana model, along a stated trajectory and order of limits. | 0 | [External-theorem interface](ym_transfer_interfaces.md). An imported theorem must actually match field content, regulator or a proved transfer, and sources. A common subsequence is allowed if it meets the stated existence target. |
| G12 | That same hierarchy has the required reconstruction, positivity/unitarity and graded locality, with the claimed supersymmetry generators and algebra on physical states. | 0 | Purely bosonic reconstruction and formal classical charges are insufficient. A mass-gap theorem is not required by this gate. |
| G13 | Computational claims have source-controlled entry points, dependencies, machine-readable results and source hashes, meaningful failure controls, and an explicit distinction between finite replay and the scope of analytic review. | 1 | [Runner](../verify.py), [receipt](interacting_certificate.json), [authored discussion and review scope](../AGENT-DISCUSSION.md). Passing tests are evidence for the finite statements they execute. |

The covered historical baseline items are **G01, G02, G03, G04, G05, G09, G13**.
The items open at that baseline are **G06, G07, G08, G10, G11, G12**.

## Historical internal assessment of the new results

| Evidence added | Internal item assessment | Scope of the result |
|---|---|---|
| [Finite stationary algorithm](stationary_ward_convergence.md), [actual Craig-block replay](stationary_ward_convergence.py) | **Internal G06 newly covered; canonical increment 0** | Actual multiplier enclosures, omitted aliases, finite rational iteration, complete residual stopping, and field/action/response certificates. The generic response convergence theorem is on the half-radius coarse ball. |
| [Sourced curvature coefficients](curvature_source_control.md), [exact source/kernel controls](curvature_source_control.py) | **Internal G02, G03, G09 strengthened; canonical increment 0** | The actual positive chiral-source measure, separated rank at most `C N^3`, and controlled removal of a positive site floor through saturated kernels. No claim that the retained integrals have a continuum limit. |
| Full graded BV response; physical density identification; complete Ward limit; continuum hierarchy; graded reconstruction | **G07, G08, G10, G11, G12 remain 0** | Neither the finite stationary algorithm nor the sourced covariance reduction meets these criteria. |

The covered internal items at the output pin are **G01, G02, G03, G04, G05, G06, G09, G13**.
The open internal items at that pin are **G07, G08, G10, G11, G12**.

### Why the internal algorithm item is covered

The classical result gives a **constructive finite algorithm theorem plus
a runnable replay using the actual block**. It is not a general production
solver command-line interface. Section 3 of the new proof encloses the
specified Craig bump and its normalization by finite rational quadrature;
Sections 2 and 4 control the omitted aliases, finite iteration and
coefficient errors. Equation (4.9) and the executable
`residual_accuracy_schedule` prove finite termination for any prescribed
positive rational full-residual tolerance. Rational symbolic input and
computable point input are distinguished, and point-evaluation errors
enter the certificate.

The cutoff, coefficient precision and iteration count are frozen before
the coarse data vary. Field and full-residual convergence hold on the
original coarse ball of radius `1/1228800`. Generic derivative and tangent
residual convergence hold on its half-radius ball, `1/2457600`, by a
uniform Cauchy estimate. The a posteriori response certificate also applies
in specified directions, or in induced column norm, on the full ball.
The physical zero-ghost, zero-antifield scope and the explicit Feynman
gauge-fixing Ward contribution remain in force. No efficiency bound or
full graded BV response theorem has been proved.

The replay uses periods `(4,1,1,1)`, thirteen retained labels and two
nonlinear iterations. Its actual omitted label `n=7` has a strictly
positive residual lower bound. The example demonstrates the ingredients;
the general termination statement rests on the written estimates and
finite accuracy schedule, not on extrapolating from that example.

### Quantum review and the retained restriction

The new quantum proof was reviewed independently for the noncommuting
Woodbury order, the determinant moment in the **sourced** probability, the
strict left-singular projector, the doubled Pfaffian phase and the two
partition denominators in floor removal. The polynomial is bounded before
normalizing, so a source coefficient can survive where its body weight
vanishes. The retained covariance has rank at most `C N^3`, and its full
normalized curvature-coefficient error is bounded by

$$
C_{f,h,\ell,K}N^4a\exp[-\eta d/(2a)]
 +N^{-V}\exp[C_{K,F}V],\qquad V=N^4,\quad a=\ell/N,
$$

with the notation and positive separation assumptions of the linked
proof. The remaining normalized integrals, source variations and full
renormalized Ward cancellation are still unproved.

The audit found and corrected an overly broad source-positivity claim.
Hermitian positivity and the Majorana transpose relation alone are
insufficient: the exact excluded example in the proof has oriented
Pfaffian ratio `7/20 + i/5`. The accepted result uses the actual real scalar
chiral profiles, their scalar floors and the stated interpolation paths,
which preserve chirality and the charge real structure. That counterexample
is retained in the replay. Both new replay programs passed independent
execution with `python3 -I -B`; these checks establish their finite
algebraic claims, while the full-integral estimates rely on the written
proof and its stated inherited bounds.

## The historical algorithm criterion

G05 already proves convergence of an iteration that uses the complete
smooth-block inverse. G06 asks for an actual finite realization of that
iteration, or another certified finite solver for the same equations.
The internal criterion requires all of the following:

1. **Actual multiplier enclosures.** The specified Craig weight is
   evaluated to certified accuracy by a finite procedure. Replacing it by
   an unrelated kernel or assuming access to exact Fourier coefficients
   does not suffice. Algebraically cancelling a common positive factor
   in its normalization ratio is permitted if the physical weight is
   unchanged.
2. **Full-mode error.** Discarded Fourier aliases and nonlinear generated
   modes are enclosed. A projected residual equal to zero cannot be
   treated as a full residual equal to zero.
3. **Finite stopping.** A requested attainable error tolerance leads to
   a provably terminating computation. The constants used to certify
   the stop are given or effectively computable for the actual inputs.
4. **Result and response.** The finite output is compared to the actual
   stationary field and action, and its coarse-data response has a
   certified error. The existing physical gauge-fixing and field-domain
   restrictions remain explicit.
5. **A runnable mathematical replay.** The implementation exercises the
   actual ingredients and includes a control that would fail if a
   material error term were dropped. It accompanies the analytic proof;
   a finite sample alone does not establish its general termination.

This internal item was open at baseline. Its scoped claim, finite procedure
and actual-block replay have now been checked by separate AI instances.
That finding awards no canonical scientific point.

## Review rules retained from the historical checklist

- An internal item is covered only when its complete stated scope is supported.
  A conditional theorem does not close an item if an essential hypothesis
  remains unproved for this model.
- A new theorem can strengthen an already covered result. Sharper constants,
  another exact example, a larger replay suite or additional commits do not
  automatically meet a separate canonical acceptance statement.
- An imported theorem counts after its hypotheses, normalization and
  source interfaces have been matched. A literature citation alone does
  not instantiate it.
- Record the new evidence, independent review and any scope limitations
  before changing the assessment. Preserve negative controls and
  unsuccessful routes rather than hiding them.
- This checklist is retained as history, not maintained as a competing
  scientific ledger. Future scientific status and criterion changes follow
  the canonical milestone workflow and its route-specific review procedure.

## Scientific limitations

The rows refer to different constructions: a compact massless measure,
a local joint-block BV germ, and quantitative approximations. They cannot
be silently combined into one completed theory. G07 and G08 record
obligations of the present BV route; another rigorous direct Ward route
could replace them only through an explicit documented change of route.

The historical internal continuum items **G10, G11 and G12 remain open**.
Accordingly the present status is **no completed interacting continuum
SUSY theory**. No canonical milestone is newly completed by the two
results reviewed here. Their separate AI scope review is not external
human refereeing or machine-checked formal verification.
