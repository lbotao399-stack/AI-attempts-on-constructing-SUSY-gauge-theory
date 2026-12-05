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

| Status | Meaning | Credit |
|---|---|---:|
| complete | A proof in the recorded evidence supplies every acceptance condition at the stated scope, and the scope audit has passed | Full weight |
| partial | Useful results exist, but a named hypothesis, uniformity statement, part of the source family, or limit is still missing | 0 |
| open | The required proof is not supplied by the assessed evidence | 0 |
| blocked | A named obstruction or unresolved prerequisite currently prevents the proposed route from meeting the statement | 0 |

“Complete” records the assessed research evidence. It does not imply
external human refereeing or machine-checked formalization. Explicitly
cited reconstruction and analytic theorems may be inputs, but a missing
theorem cannot be renamed as an assumption to earn its own point.

Evidence is pinned to a commit and distinguishes a proof from an exact
finite certificate, an obstruction, or a status note. A passing program
alone cannot close a milestone whose acceptance statement is analytic.
An unmerged proof can receive research credit if it passes the same
scope audit; its availability remains labeled as an open pull request.

## 3. Three separately scored routes

The current routes are:

- `native_original`: the fundamental-admissible compact measure with
  the original based-plaquette gauge action and the native blocked
  adjoint gluino.
- `native_corners`: the four-corner gauge-action variant with the same
  native fermion geometry and its own normalized measure.
- `wilson_majorana`: ordinary Wilson gauge action and one Wilson
  adjoint Majorana field, with its stated time boundary conditions and
  a mass trajectory still to be constructed.

The last route is not the older Wilson-gauge/overlap-fermion example.
The local joint Batalin–Vilkovisky construction is an auxiliary method
until it is matched to a complete physical measure; it is not a source
of automatically transferable physical credit.

For each route, add the weights of its complete milestones. The
headline construction score is the largest of those three sums. The
research-coverage score counts a milestone once if any route completes
it. Coverage is displayed separately and must never be reported as the
completion percentage of one constructed theory.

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
