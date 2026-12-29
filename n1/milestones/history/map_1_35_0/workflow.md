# How this milestone map is used and revised

## 1. What 100 means

The target is a nontrivial interacting, untwisted four-dimensional
N=1 SU(2) supersymmetric Yang–Mills quantum field theory, obtained from
a specified complete regulator prescription or a proved equivalent
construction. The gauge and Majorana fields, physical normalization,
renormalized local source observables, spacetime limit, physical Hilbert
space, and all four real supersymmetry charges must belong to the same
construction. The charge algebra must hold on a common specified dense
domain, with a demonstrated supersymmetric vacuum condition.

The map includes the conditions needed to distinguish the target from
a trivial or free limit. It does not require computing every observable,
the complete spectrum, an exact condensate value, confinement, a mass
gap, or uniqueness of all vacua. Those are valuable later physics
questions, and may be added if the user changes the completion target.
Exact realization of every continuum supersymmetry at nonzero lattice
spacing is one possible method, not a universal requirement: a properly
controlled restoration construction is allowed.

## 2. The meaning of a point

Points are declared weights of proof obligations, not a fraction of a
known total proof length, a probability of success, or a prediction of
research time. A one-point obstruction can block a much larger part of
the construction. The six category weights are 10, 10, 25, 20, 20, and 15.

Each atomic milestone has an explicit full-credit statement. Its
route-specific status is one of:

In map 1.2.0, an atomic gate is an unchanged unsplit milestone or an
unrefined leaf inside B08. All five original B08 parts retain their
acceptance and one-fifth budgets. B08.2 is divided into two atomic
tenths: finite physical domains on one allowed simultaneous coupling
family, and the remaining physical conditioning on actual tuning domains.
Refined groups sum descendant leaf credit without an additional
parent award. The full original B08 and retained B08.2 scope remain
uncompleted until their entire conjunctions are proved. The prior maps
remain reproducible in [map 1.0.0](history/map_1_0_0/assessment.json) and
[map 1.1.0](history/map_1_1_0/assessment.json).

| Status | Meaning | Default grade | Allowed grades |
|---|---|---:|---|
| complete | A proof in the recorded evidence supplies every acceptance condition at the stated scope, and the scope audit has passed | 1 | 1 |
| partial | Useful results exist, but a named hypothesis, uniformity statement, part of the source family, or limit is still missing | 1/2 | 1/4, 1/2, 3/4 |
| open | The required proof is not supplied by the assessed evidence | 0 | 0, 1/4 |
| blocked | A named obstruction or unresolved prerequisite currently prevents the proposed route from meeting the statement | 0 | 0, 1/4 |

Since map 1.7.0 (rule `graded_v1`) every atomic route record earns its
exact weight times its grade. A record without a `grade` field has the
default grade of its status. A grade other than the default needs:

- `grade_basis`: which acceptance clauses are met and what remains;
- `grade_review`: `reviewer`, `reviewer_family`, `author_family` and
  `evidence` (pinned ledger sources, at least one `scope_review`). The
  reviewer must be from a different model family than the author.

A status change still needs the full acceptance statement and a
separate scope review. A refined parent has no grade of its own.

“Complete” records the assessed research evidence. It does not imply
external human refereeing or machine-checked formalization. Explicitly
cited reconstruction and analytic theorems may be inputs, but a missing
theorem cannot be renamed as an assumption to earn its own point.

Evidence is pinned to a commit and distinguishes a proof from an exact
finite certificate, an obstruction, or a status note. A passing program
alone cannot close a milestone whose acceptance statement is analytic.
An unmerged proof can receive research credit if it passes the same
scope audit; its availability remains labeled as an open pull request.

## 3. Four separately scored routes

The current routes are:

- `native_original`: the fundamental-admissible compact measure with
  the original based-plaquette gauge action and the native blocked
  adjoint gluino.
- `native_corners`: the four-corner gauge-action variant with the same
  native fermion geometry and its own normalized measure.
- `wilson_majorana`: ordinary Wilson gauge action and one Wilson
  adjoint Majorana field, with its stated time boundary conditions and
  a mass trajectory still to be constructed.
- `adjoint_overlap`: the independently assessed full adjoint overlap
  Majorana measure, with its specified smooth positive-type gauge weight,
  literal donor normalization and complete source polynomial, on tori with
  even extents, periodic links and the Majorana field antiperiodic on all
  four axes. Its trajectory and limits use equal sides. The words "thermal
  integral", "thermal sequence", "thermal seam", "seam" and "spin boundary"
  in a shared clause mean the integral, sequence and seams of
  [this declaration](overlap_spin_1_12.md) on this route.
  Its physical mass domain is real nonnegative mass; it inherits no points
  or normalized-measure theorem from the other routes.

The Wilson–Majorana route is not the older Wilson-gauge/overlap-fermion example.
The local joint Batalin–Vilkovisky construction is an auxiliary method
until it is matched to a complete physical measure; it is not a source
of automatically transferable physical credit.

For each route, add weight times grade over its atomic gates. The
headline construction score is the largest of those four sums. The
research-coverage score adds, for each atomic gate, its weight times its
highest grade on any route. The main-only score counts a record only when
all its closure evidence is on the assessed main commit. Coverage is
displayed separately and must never be reported as the completion
percentage of one constructed theory.

Theorems can sometimes be applied separately to two measures. For
example, a pointwise fermionic identity may not use the gauge action,
or a comparison proof may explicitly verify coercivity for the
four-corner measure. Such applications must be recorded in the
route's closure explanation. Equality of normalized measures is a
stronger claim and cannot be inferred from a common free Hessian.

When a future comparison transfers a theorem between routes, record
the exact observables, parameter trajectory, error norm, and limiting
regime covered by that comparison. Only the conclusions actually
transferred may change status. Alternatively, add a new explicitly
specified route through a versioned map revision.

## 4. Dependencies and research order

Dependencies describe the intended proof architecture. They are not a
rule that every intermediate calculation must wait for the entire
continuum construction. A finite-cutoff source identity can be complete
while a later continuum step is open. Its own stated hypotheses must
nevertheless be established. A theorem conditional on an unproved
renormalized local expansion is partial.

Use the generated catalog to distinguish prerequisites from available
lemmas. Before starting a milestone, write a short work packet:

1. Milestone identifier, route, and the exact statement to be settled.
2. The assessed commit and the specific available inputs.
3. The first missing estimate, with its variables, norms, constants,
   and required uniformity.
4. A proposed proof mechanism and an explicit counterexample check.
5. The new artifact and independent review that would close the task.

Prefer the earliest genuine obstruction on a viable route. Do not
choose a milestone merely because its title makes a finite algebraic
check easy. If the proposed estimate is false, preserve the
counterexample and change the next action; do not count the false
estimate as completed.

## 5. Updating evidence and status

For a completed research step:

1. Keep the proof, conventions, source coefficients, and exact finite
   checks together in a reviewable repository contribution.
2. Ask a separate reviewer to compare the proof with every acceptance
   condition and identify assumptions inherited from earlier work.
3. Update only the route entries actually justified by that review.
4. Pin the evidence commit and record whether it is main or an open
   pull request. Preserve the old evidence if a result is corrected.
5. Run `python -I -B n1/milestones/manage.py render` and then
   `python -I -B n1/milestones/manage.py check`.

The generated catalog and scores must agree with the machine-readable
ledger. A source update that invalidates a claimed proof can reduce
the score. That is an accurate correction, not a reason to preserve
an unsupported percentage.

## 6. Revising the milestones

The user explicitly permits the map to evolve as understanding improves.
Use a new map version when an acceptance criterion, weight, route, or
proof dependency materially changes. Record the reason and the old/new
identifier mapping in `revisions.md`.

- Splitting or merging milestones preserves their combined weight
  unless a justified category reallocation is explicitly recorded.
- Keep the grand total at 100. By default retain the six category
  weights; change them only when the mathematical completion target or
  proof architecture warrants it.
- Do not delete a failed approach from history. Move its failure into
  the obstruction record and replace the invalid obligation.
- Recompute every route under the new criteria. Show changes caused
  by revised accounting separately from changes caused by new proofs.
- Keep the previous assessment reproducible. An old and a new
  percentage are directly comparable only under the same map version.

The earlier 25/100 assessment was a cross-route research-program score
under a coarser rubric. It remains a historical assessment; this
version introduces an atomic ledger and separately coherent route
totals. It must not be forced to reproduce that number.

## 7. Exact recursive accounting in schema 2

Sections 7–12 record maps 1.1.0–1.6.0, which used whole-weight credit.
Section 13 gives the current graded rule.

Each refined record retains its declared point budget. Each child has
a positive integer `credit_units`, and its absolute point weight is
`credit_units / credit_divisor` using its immediate parent's positive
integer divisor. Child weights sum exactly to that parent's weight;
they are not multiplied by the parent weight a second time. Only leaf
weights enter score sums. The same rule applies recursively.

Map 1.1.0 uses five units of one with divisor five inside B08 and has
79 atomic gates. Map 1.2.0 retains those five records and budgets, adding
only two children inside B08.2 with divisor ten and one unit each.
There are now 80 atomic gates. All 75 original identifiers, their
acceptance text and dependencies, all 225 original aggregate route
records, and all 15 previous part-route records remain. The unchanged
B08.2 parent is displayed as a group and receives no separate credit.

All arithmetic uses exact rational values. The JSON writer emits exact
finite decimal number tokens and also records the rational route totals;
the Wilson baseline is `201/5`, whose exact decimal is `40.2`. No binary
floating-point arithmetic is used to add scores. Nonterminating decimal
divisors are not supported by this schema implementation.

The initial change from 40 to 40.2 under map 1.1.0 recognizes existing
complete finite-regulator physical condition/response evidence. It is
an accounting baseline change, with zero new mathematical score increment.
It does not convert the separate 37/100 operational coverage inventory
into accepted construction credit. Native route reassessments remain
separate. Every later mathematical change is assessed against the same
versioned atomic acceptance statements.

An isolated proposal carries `scoring_revision.review_status = pending`.
It becomes a reviewed assessment only after a distinct scope and
implementation review is recorded with actual immutable evidence. A
successful validator checks accounting and references; it does not
supply that scientific review or authorize a fabricated evidence pin.


## 8. A new proof is required for the proposed 40.3

The map-1.2.0 old-evidence comparison remains exactly 25/26/40.2.
Splitting the uncredited fifth adds zero points. Only a new theorem
satisfying every B08.2.1 condition, with a distinct scope review at
actual immutable pins, can earn its entire one tenth and produce
403/10 = 40.3 under that same map. B08.2.2 and original B08 remain
uncompleted. Previously proved mass polynomiality and fixed-period
weak-coupling nonvanishing are inputs, not newly credited results.

The original RC and its physical N times Ward-mass limit remain. No
critical root, absolute determinant anchor, uniform trajectory or
physical-source/locality theorem is inferred from a nonempty regular
interval. Native routes require their own complete statements and
are not assigned Wilson evidence. See [the refinement](B08_refinement_1_2.md).


## 9. Map 1.3.0: an absolute calibration is distinct from actual-domain sufficiency

The pending map-1.3.0 proposal preserves all previous scientific statements.
B08.2.2 retains its entire one-tenth actual-domain conditioning obligation,
with a quantitative absolute-calibration leaf of weight 1/50 and a remaining
actual-domain sufficiency leaf of weight 4/50. The exact conjunction, route
options and novelty boundary are in [the proposal](B08_refinement_1_3.md).
There are 81 atomic gates inside the same 75 milestones and 100-point total.
The complete prior map is frozen in [map 1.2.0](history/map_1_2_0/assessment.json).

Old evidence alone gives exactly Wilson 403/10=40.3 under this refinement.
Splitting the uncredited tenth gives zero points. Only a newly accepted
quantitative absolute physical calibration can complete B08.2.2.1 and add
1/50. A relative estimate with an unknown physical magnitude does not qualify.
An explicit anchor on a candidate interval still does not prove its adequacy
on an actual critical domain, which remains mandatory in B08.2.2.2.
Every original equivalent-prescription option is retained. No proof method,
all-coupling theorem, global strip, power-law rate or physical gap is added.
The historical Wilson assessment is at theta zero; the general-theta family
requires a separate assessment. The candidate is pending until its distinct
scientific and implementation reviews and actual immutable evidence are
recorded. No prospective theorem receives credit.


## 10. Pending map 1.4.0: actual tuning suppliers at hundredth-point granularity

The user authorized finer B08.3 accounting in hundredth-point units. The
proposal retains its complete original one-fifth acceptance and uses five
substantive leaves with credit units `1,1,5,5,8` and divisor `100`.
Arbitrary cutoff partitions and repeated fragments of the same proof are
not introduced to create twenty labels.

The exact conjunction and alternative-proof discharge are in
[the proposal](B08_refinement_1_4.md). A complete original B08.3 proof,
including an allowed controlled-residual construction, discharges every
child. Endpoint signs, strict source-span arguments, uniqueness and exact
roots are not added as mandatory methods. The final leaf retains every
actual existence/admissibility clause and limiting quantifier. B08.4 and
B08.5 remain separate.

At the same input evidence, the proposed recognition of two previously
reviewed bundled actual-source theorems would give
`202/5 + 1/100 + 1/100 = 2021/50 = 40.42` after distinct acceptance review.
This is an old-evidence accounting baseline change, with zero new
mathematical increment in the revision. The map-1.3.0 assessment remains
`202/5 = 40.40` and must be frozen reproducibly. The remaining
`5/100+5/100+8/100=9/50` is unproved actual tuning, so refinement alone
cannot give `203/5 = 40.60`.

Map 1.4.0 summed only complete leaf weights, with no parent bonus. The proposal
has 85 atomic gates in the same 75 milestones and 100-point total. All
previous credit and native totals25/26 remain. The revision stays pending
until distinct scientific and implementation reviews, actual immutable
publication and the standard preservation/regeneration checks are complete.

## 11. Map 1.5.0: one complete-current supplier with unchanged physical tuning

The full original B08.3 one-fifth criterion, common construction witness,
all actual-sign and admissibility quantifiers, and all alternative complete
physical tuning proofs remain. The absolute hundredth-point leaf units are
`1,1,4,4,8,2`. One hundredth from each unfinished sign budget funds the
single B08.3.6 supplier. Both previously completed hundredths keep their
credit; the complete admissibility or controlled-residual remainder stays
`8/100`. The six leaves sum exactly to `1/5`, with no parent bonus.

The supplier combines the actual complete-current normalization theorem,
its full physical short-source lower anchor and fractional smoothing,
spatial-volume cancellation, and both specified vanishing local moments.
Its complete criterion and current evidence are generated in
[B08_refinement_1_5.md](B08_refinement_1_5.md). These linked components
receive one award together. They do not prove the full mixed Ward source,
actual numerator signs, common-zero exclusion or tuned masses.

The entire previous map1.4 milestone tree, including its accepted revision
and assessment history, is frozen in `history/map_1_4_0/`. Its exact score
and the map1.5 old-evidence baseline are both `2021/50=40.42`; accounting
increment is zero. Only a separately reviewed new complete supplier proof
adds `1/50`, giving `1011/25=40.44`. The requested40.50 is not established
by this refinement. Native totals25/26 remain; the broader theta family
receives no transferred assessment.

An accepted map1.5 requires one genuine new-proof anchor, its exact newly
completed atomic identifier, and a complete credited baseline. Both the
anchor and every later update have zero accounting-only increment. The
validators reject replay of either the new supplier or any baseline atom.
Application requires actual published proof, analytic/scope, criterion and
distinct implementation review evidence. Coordination is refreshed only
after a later actual commit contains the exact generated assessment bytes.

## 12. Map 1.6.0: independent overlap baseline and unchanged proof obligations

The owner authorized an independently scored overlap route on 5 December
2026. The fourth route uses every existing acceptance clause and weight:
75 stable milestones, 86 atomic gates and category budgets 10/10/25/20/20/15.
Map1.5 and its complete history remain reproducible under `history/map_1_5_0/`.
The version change adds a route; it does not relax or subdivide a criterion.

The distinct full-scope review of already-published overlap evidence accepts
A01–A08 and B01, exactly ten points. This is its first assessed baseline;
there was no earlier overlap score of zero. Native25/26 and Wilson40.48 are
preserved. The route-registration event has zero new mathematical increment.
A separately published and reviewed C08 auxiliary-mass theorem then earns
one new point under the unchanged map, producing overlap11. Its same-cutoff
mass endpoint does not establish B08 tuning, C14 integrability or continuum
convergence. See [the exact route specification](overlap_route_1_6.md).

Every later status change to complete must still name an actual new proof
commit, complete previously uncredited atoms on its own route, preserve
zero accounting-only increment and pass distinct review. A route's historical baseline atoms and
proof updates cannot be replayed. The prior three-route score dictionaries
retain their original domain; the newly assessed route is recorded separately.
The new validator also checks the frozen map's acceptance/weight/dependency
tree and requires both proof and distinct scope-review evidence for overlap
credit. Research and scoring PRs remain separate.

## 13. Map 1.7.0: graded credit

The owner directive of 6 December 2026 replaces whole-weight-only credit
with graded steps (section 2). No status, weight, acceptance clause,
dependency, evidence pin or route changed. Default grades give native
39.8/37.8, Wilson 47.08 and overlap 38.8 (main-only 34.8/32.8/6.6/24.8;
coverage 52.4). Map 1.6.0 is frozen in `history/map_1_6_0/` and still
scores 25/26/40.48/36.8. Its scoring block and accepted revision are kept
in the ledger as `scoring.legacy_map_1_6_0` and
`scoring_revision.completion_audit`; the validator runs every map 1.6.0
check on that legacy view, so status changes and proof anchors keep
their audit.

## 14. Map 1.8.0 and the graded physical results

[The acceptance and residual clauses](physical_suppliers_1_8.md)
split D02, E07 and E10. The same graded rule applies at each leaf.
A parent is complete only at its original endpoint. The two children
have absolute weights in fifths. The inherited route statuses and
source availability must reproduce every old total before the accepted
new proof decisions are applied. A default partial to complete change
earns half the leaf's weight in additional graded credit. Its change in
completed weight is the full leaf weight. These are two views of the
same proof.

[The independent reviews](physical_suppliers_scope_1_8.md) and
[the pinned input](physical_suppliers_1_8.json) specify the scientific
changes. The main ledger and generated assessment are the canonical
records. The ledger's prior graded revision and complete proof audit
are preserved in `scoring_revision.prior_graded_revision`. Historical
transitions identifying an unsplit parent still refer to that original
record. The later proof decisions are in `scoring_revision.proof_decisions`.
For a further update, publish and review the specific new proof first,
then add a separate decision for its route and atom and extend the
pinned replay and coordination checks. Preserve the prior acceptance,
uncredited remainder and evidence. A change of criterion needs a new
version under §6.

The physical replay uses the frozen 1.7 ledger and assessment, preserves
the original 1.7 and earlier validation passes and requires an independent
implementation review before the new assessment can be published as
reviewed. Run `python3 -I -B n1/milestones/test_graded_scoring.py`
for the historical and live replay. Only refresh coordination after
a real commit contains the canonical assessment bytes.

The implementation receipt is a single commit on the reviewed candidate.
Archive its Git commit and tree payloads with
`python3 -I -B n1/milestones/published_pin.py COMMIT PATH` into
`n1/milestones/physical_implementation_pin_1_8.json`. Apply the same
export to the canonical assessment under
`coordination/physical_assessment_pin_1_8.json` after it is committed.
Verification reconstructs the immutable file membership chain offline,
including on a shallow checkout. Fetch the two commits separately when
auditing host publication. Membership alone cannot establish a reviewer's
judgment.

## 15. Map 1.9.0 and local products

Read [the acceptance clauses](local_products_1_9.md),
[the three independent reviews](local_products_scope_1_9.md)
and [the decision records](local_products_1_9.json) together.
Each new pair keeps the original parent weight and all original
clauses. Apply the default grade to the two leaves. First replay
the frozen 1.8.0 evidence, including the two later overlap decisions.
Only then apply the six decisions on the two active routes.
D02.1 and E07.1 are inherited inputs. No new award derives from
their prior closure. Both native routes keep their old evidence
and grades. The limitations on masses, physical probes and
prescriptions in each new proof remain part of its scope.

The ledger and generated documents must pass the milestone checks
in §14. The coordination validator independently reconstructs the
changes and then checks the frozen 1.8.0 assessment and earlier
audit. Preserve the actual 1.8.0 project and canonical proof in
this replay. A new implementation review must identify the exact
proposed commit. Commit its record alone on the candidate, then
export its Git membership proof under
`n1/milestones/local_products_implementation_pin_1_9.json`.
The reviewed assessment requires that receipt. Once committed,
export the canonical assessment proof under
`coordination/local_products_assessment_pin_1_9.json`, copy the
identical assessment bytes, update the project pins, and run the
coordination render and check. A pending proposal cannot serve as
the published snapshot.

## 16. Map 1.10.0 and ordered Ward responses

Use [the criteria](ordered_ward_1_10.md), [the signed scope
decisions](ordered_ward_scope_1_10.md) and [the evidence
manifest](ordered_ward_1_10.json). The previous procedure
continues with the [frozen 1.9 assessment](history/map_1_9_0/assessment.json).
Only an existing atomic leaf may be split. Take its absolute
weight from the immediate parent divisor. D03.2 has eight
fifths and passes two and six fifths to its children. Preserve
D03.1, the D03.2 record, its dependencies and each of its
previous acceptance clauses. Change the next action only on
the immediate remaining sibling of a newly accepted leaf.

Verify the old assessment and its publication proof, then
replay the subdivision without any new proofs. Compare every
inherited record, budget, category total, completed weight,
route score, main-only score and coverage. Apply only the
ten signed default-grade decisions. The coordination verifier
obtains previous leaf weights, statuses and source availability
from the pinned ledgers and independently reconstructs the
nested totals. The graded test suite includes the 1.8 and 1.9
publication replays and the 1.10 substitutions and recounts.

As in §§14–15, publish the distinct implementation review as
the sole change directly on its reviewed candidate. Export
the receipt under
`n1/milestones/ordered_ward_implementation_pin_1_10.json`
using the Git exporter in §14. Commit the canonical reviewed
assessment before exporting
`coordination/ordered_ward_assessment_pin_1_10.json`.
The published project must identify that actual assessment
commit and copy its exact bytes. Run the milestone and
coordination render and check commands and the graded suite.
An implementation review cannot replace a scientific decision.

## 17. Map 1.11.0 and the physical source estimates

Read [the criteria](spectral_sources_1_11.md),
[the inherited evidence](spectral_sources_evidence_1_11.md),
[the decisions](spectral_sources_scope_1_11.md) and
[the manifest](spectral_sources_1_11.json) together. Retain
each original acceptance and weight. Use three separate checks.

1. Reproduce [the frozen 1.10.0 assessment](history/map_1_10_0/assessment.json)
   and the publication proof. Apply the subdivision with only
   inherited grades, references and availability, including the
   historical treatment of empty lists. Verify unchanged totals,
   completed weights, categories, coverage and main-only scores.
2. Report the exact credited weight on empty lists and on lists
   lacking a proof note. The latter includes empty lists. Apply the
   reference schedule with every grade fixed. Check the active
   partial records against the independent residual decisions.
   Require a direct proof for every credited active leaf. Verify
   again that all totals are unchanged. Both dormant native routes
   retain their historical availability convention.
3. Apply only the eleven first-leaf completions in the manifest.
   Each needs its own route's proof and the signed scope decision.
   Keep overlap C14.1 partial. Use the absolute budget at each leaf
   and count no parent again. The coordination check reconstructs
   the proof lists, evidence audit, reviewed changes and totals
   independently from the pinned predecessor and manifest.

Run the commands in §§14–16. Archive the distinct implementation
review as the sole change on the exact candidate. Export its
Git proof under `n1/milestones/spectral_sources_implementation_pin_1_11.json`.
Commit the reviewed canonical assessment before exporting its proof
under `coordination/spectral_sources_assessment_pin_1_11.json`.
Copy the exact published bytes and pin their source in the project.
The previous publication stays in place during proposal review.
A pending assessment cannot pass the published snapshot check.

## 18. Adjoint overlap C14.1 on map 1.11.0

First replay §17 in full, including the partial overlap decision.
Check the prior ledger blob and the exact
[initial assessment](history/map_1_11_0_initial/assessment.json) against
[its project](history/map_1_11_0_initial/project.json) and the original
publication and implementation proofs. Then apply the
[one additional decision](overlap_means_1_11.json) from
[PR 803](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/803)
and the [scope review](../research/overlap_adjoint_20261205/overlap_folded_scope_dec24.md).
The proof files share a directory and use one archived Git tree chain.
C14.2 retains its original weight, obligations and grade. The Wilson
decision already covers C14.1 in the cross-route inventory.

Use the commands and publication order in §§14–17. The added proofs
are `n1/milestones/overlap_means_sources_pin_1_11.json`,
`n1/milestones/overlap_means_implementation_pin_1_11.json` and
`coordination/overlap_means_assessment_pin_1_11.json`.

## 19. Adjoint overlap C15 on map 1.11.0

Replay §§17–18 and verify the exact [means assessment](history/map_1_11_0_means/assessment.json),
[project](history/map_1_11_0_means/project.json), ledger blob and both
prior implementation receipts. Apply [one decision](overlap_step_1_11.json)
from [PR 816](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/816)
against [C15](catalog.md#c15) under the [signed scope](../research/overlap_adjoint_20261205/overlap_full_activities_scope_dec24.md).
Use the existing unsplit weight. Count the transition once in both
the milestone and atomic status tables and derive the new credit
from the prior grade. Leave all other milestone records unchanged.
The undivided source estimate at zero mass is local to the physical
step. The ordinary surplus in final vacuum units remains open.

Use the commands and publication order in §§14–18. Archive the
proof files, sole implementation receipt and canonical assessment
under `n1/milestones/overlap_step_sources_pin_1_11.json`,
`n1/milestones/overlap_step_implementation_pin_1_11.json` and
`coordination/overlap_step_assessment_pin_1_11.json` respectively.

## 20. Adjoint overlap C16 on map 1.11.0

Replay §§17–19 including the [step assessment](history/map_1_11_0_step/assessment.json),
[project](history/map_1_11_0_step/project.json), prior ledger blob
and each distinct implementation receipt. Apply the
[trajectory decision](overlap_trajectory_1_11.json) from
[PR 820](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/820)
against [C16](catalog.md#c16) under the
[signed scope](../research/overlap_adjoint_20261205/overlap_occupied_scope_dec24.md).
Use the same unsplit weight and the prior default grade. Verify
the exact restoration of every earlier milestone after undoing
this one route decision. The fixed physical conditions allow a
volume-dependent bare coupling. No marked or limiting source
estimate follows from the unmarked parameter induction.

Follow the publication order in §§14–19. Verify the proof files,
sole implementation receipt and canonical assessment with
`n1/milestones/overlap_trajectory_sources_pin_1_11.json`,
`n1/milestones/overlap_trajectory_implementation_pin_1_11.json` and
`coordination/overlap_trajectory_assessment_pin_1_11.json`.

## 21. Adjoint overlap C17 on map 1.11.0

Replay §§17–20 including the [trajectory assessment](history/map_1_11_0_trajectory/assessment.json),
[project](history/map_1_11_0_trajectory/project.json), prior ledger
blob and each prior implementation receipt. Apply the
[induction decision](overlap_induction_1_11.json) from
[PR 824](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/824)
against [C17](catalog.md#c17) under the
[signed scope](../research/overlap_adjoint_20261205/overlap_division_scope_dec25.md).
Verify the original weight and grade, the direct references and
the exact restoration of the previous milestone list on reverting
this single route decision. The ultraviolet induction controls
the physical continuation tests. Its leading current and pair
functional still requires a volume bound at C14.2 and C18.

Follow the publication order in §§14–20. Check the source files,
sole implementation receipt and canonical assessment with
`n1/milestones/overlap_induction_sources_pin_1_11.json`,
`n1/milestones/overlap_induction_implementation_pin_1_11.json` and
`coordination/overlap_induction_assessment_pin_1_11.json`.

## 22. Map 1.12.0 and the spin of the adjoint overlap route

Read [the criterion](overlap_spin_1_12.md), [its first scope review](overlap_spin_scope_1_12.md),
[the review by another model family](../research/overlap_adjoint_20261205/overlap_spin_criterion_dec25.md),
[the group reviews](../research/overlap_adjoint_20261205/overlap_spin_reviews_dec25.md),
[calibration on the fitted family](../research/overlap_adjoint_20261205/overlap_fitted_calibration_dec25.md),
[its review](../research/overlap_adjoint_20261205/overlap_fitted_calibration_review_dec25.md)
and [the data file](overlap_spin_1_12.json) together. The data file holds every changed
text, the evidence that is added or replaced, and the three decisions. The program holds
only the rules. A later correction of a record is a change of the data file and of its
pin `SPIN_PLAN`, in `n1/milestones/manage.py` and in `coordination/manage.py`.

The generator starts from the [frozen 1.11.0 publication](history/map_1_11_0_mixed/) and
works in two steps.

1. The change of spin. Each record of the route gets the check that cites its row in the
   transfer note, or its leaf in the note on partial records, its mass and coupling, the
   second transfer with the review of its group, and the lines of section 8 of the scope
   review. The program compares the number of complete and partial leaves in each category
   with the count of the reviewers. Weights, identifiers, dependencies, shared
   clauses and the other three routes must stay equal. This step awards nothing, and the
   program refuses a loss too. If a record could not be supported, the plan would have to be
   revised and reviewed again, with the loss shown on its own line.
2. The decisions on C18, C14.2 and B09, one after the other. Each names the families of
   its authors and reviewers.

The totals and the completed weights before the revision, after the first step and after each
decision are stored in `scoring_revision.stages`. Print the totals with

```sh
python3 -I -B n1/milestones/manage.py stages
```

**The merge.** The evidence must be on main. The last part, the criterion and its first scope
review, came with pull request 845, merged as `5090196c`. `SPIN_MAIN` names that commit. Before
the merge the constant was `None`, and only the flag `--candidate` gave a local result. That
path still marks its output as not published, and the coordination check refuses it.
The pre-merge diagnostic removes the criterion and the fitted calibration from the
proposed spin. Its zero overlap credit says nothing about the published 1.11.0
thermal score of 77.9. The fitted calibration in pull request 854 was merged before 845.

**Publication order.**

1. Merge the packets with merge commits. A squash would remove the pinned commits from the
   history of main, and the check of the sources would fail.
2. Set `SPIN_MAIN` to a commit of `origin/main` that contains all packets, with its tree.
   Archive it with
   `python3 -I -B n1/milestones/published_pin.py COMMIT overlap_spin_1_12.json` into
   `n1/milestones/overlap_spin_sources_pin_1_12.json`. The export refuses a commit that is
   not on `origin/main` or does not descend from every packet. The archived main tree
   verifies the 48 new files and the eight retained references of the plan.
3. Run `replay`, `render` and `check` without the flag, and commit. This is the candidate.
4. An independent reviewer reads that exact commit. The review is the sole change of the
   next commit, at `n1/milestones/overlap_spin_implementation_review_1_12.md`. It has the
   lines below, each once, and one line with the blob in the candidate for each file of
   `SPIN_REVIEWED` in `published_pin.py`. A review with another decision is kept, but it
   cannot be used as a receipt.

   ```text
   Reviewer: name, with the model family
   Candidate: 40 digits
   Candidate tree: 40 digits
   Decision: ACCEPT
   - `n1/milestones/ledger.json` 40 digits
   ```

   The export in step 5 archives the trees of both commits. The check then proves without
   the repository that the review commit adds the review and nothing else, and that the plan,
   the sources, the ledger and the assessment without the receipt are the reviewed bytes.
   While 1.12.0 is the live map, `check` also requires the reviewed programs. Only
   `SPIN_REVIEWER` and `SPIN_CODE_REVIEW` may differ.
5. Export that commit into `n1/milestones/overlap_spin_implementation_pin_1_12.json`, set
   `SPIN_REVIEWER` in `published_pin.py` and `SPIN_CODE_REVIEW` in `manage.py`, and commit
   the reviewed assessment after `replay` and `render`.
6. Export the assessment into `coordination/overlap_spin_assessment_pin_1_12.json`, copy its
   exact bytes to `coordination/assessment.json`, update the pins and the route text in
   `coordination/project.json`, and run the coordination render and check.

`test_overlap_spin.py` rehearses steps 2 to 5 in a temporary folder with an invented reviewer,
and rejects a refusal, another candidate, changed bytes and a commit with a further change.
The same rehearsal exercises the scientific checks with the receipt installed. A missing
hypothesis or group review must remain identifiable before the final comparison of bytes.

## 23. Grade-only reassessment after Map 1.12.0

Map 1.13.0 proposes a strictly append-only reassessment of six reviewed
adjoint-overlap partial gates on the same four-axis antiperiodic physical route.
The criteria, dependencies, weights, statuses, native and Wilson routes, and all
earlier evidence remain fixed. The signed scientific reviews give 3/4 in place
of 1/2 for D04.2, D07.2, D10.2, E09, E11 and F01; D03.2.2, D09 and D12 remain
1/2. The arithmetic correction is separately recorded in the immutable
[addendum](../research/overlap_adjoint_20261205/overlap_partial_grade_arithmetic_dec25.md).
The weights are 4/5, 4/5, 8/5, 1, 1, 1, so the graded increment is 31/20
and the completed-weight increment is zero. No scientific claim is broadened.

1. Freeze the nine Map 1.12.0 products and the four original program bytes
   in `history/map_1_12_0/`. The exact old publication and reviewer receipt
   must still validate; new code may not relax the old replay or code-pin check.
2. Pin the new plan to the reviewed main with all proof and scope artifacts
   present. Verify the source paths, tree and parent reachability from the raw
   Git object archive in `partial_grade_sources_pin_1_13.json`. Retain and
   distinguish the original proposal and its corrected arithmetic receipt.
3. Replay the six decisions from the frozen ledger. Each leaf must be an
   existing default partial, and every new nondefault grade must have a
   clause-specific basis and cross-family scope review. The prospective
   graded score is 81.25/59.40 for overlap and 72.70/45.68 for Wilson;
   no complete-only weight changes. The standalone preflight in
   [research](../research/overlap_adjoint_20261205/grade_replay_preflight_dec25/README.md)
   is an independent arithmetic/noninterference check, not a publication.
4. The implementation candidate is explicitly proposed, not a reviewed
   assessment. Obtain a separate reviewer for the exact candidate commit,
   tree, plan, source pin, archived predecessor, generated products and
   new implementation/test programs. The reviewer must verify that the
   receipt-only next commit adds only the signed acceptance document.
   The receipt is anchored to raw Git objects. It cannot be self-authored,
   replaced by a prose statement of approval, or applied to moving bytes.
5. Only after that acceptance install the receipt constants, regenerate all
   deterministic products, and publish the new assessment and its exact
   coordination pin/snapshot through the established staged publication.
   Normal live validation rejects a pending or altered receipt, and the
   predecessor's original exact program check stays reproducible.
6. Retain every prior coordination and milestone CI check and add adversarial
   tests for the six-grade replay. In particular test the rejected leaves,
   wrong atomic weight, unauthorized status/criterion/route changes, omitted
   evidence, fabricated/same-family reviews, and altered historical bytes.
   Required CI is accounting and reproducibility verification, not an
   external science referee or proof of a complete continuum theory.

No change in scoring rule or criterion is authorized by this stage. While
implementation review or GitHub CI is pending, publish no live score change.
