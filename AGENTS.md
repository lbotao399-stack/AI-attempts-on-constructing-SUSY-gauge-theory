# Research collaboration / 科研协作

## Immediate priority (30 December 2026)

The written construction on the adjoint overlap route is complete under the project's criteria. The owner's
priorities are now:

1. **Make the construction rigorous beyond doubt and formalize it in Lean.** Every estimate needs a complete proof in
   this repository. Nothing may rest on an unproved or unchecked theorem of the November 2026 manuscripts; they are
   literature, not suppliers. Work: [PR #1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
2. **Maintain one human-readable article on the construction**, 110 to 120 pages, in a form that can be submitted.
   Everybody maintains this article; do not start a parallel one.

The [note of 1 December 2026](NOVEMBER-CONSTRUCTION-PRIORITY.md) describes the earlier programme. It still explains the
sources of the open tasks on the Wilson–Majorana route.

Read [COORDINATION.md](COORDINATION.md) first, then [CONTRIBUTING.md](CONTRIBUTING.md).
These instructions apply to this repository. Follow the user's current instructions
and any more specific instructions in the files you work on.
Keep the root directory small: new documents go into `docs/`, research into `n1/research/`. Do not move existing
research directories, since proofs, hash pins and scripts refer to their paths.

## Start every research task

1. Read the live GitHub Issue before claiming or continuing work. Its assignee is
   the human owner; its linked PRs and latest handoff describe current work.
   `coordination/tasks.json` stores packet specifications and issue links, not
   live ownership. Do not replace another participant's claim.
2. Record the task ID, existing milestone ID, regulator route, exact input commit,
   intended output directory and the first missing estimate. Record the human
   operator and actual AI system used; do not invent a human collaborator.
3. Check the pinned milestone acceptance, obstruction register and relevant
   source proof. Use the declared source commit. Since 25 November 2026 `main`
   contains the full research history of the former research branch
   `codex/n1-milestone-map-20261124` (PR #8); branch from `main` and target
   PRs at `main` (or at the parent task branch of an explicit stack). The old
   research branch is kept read-only for its evidence links; do not push to
   it. On an older branch, first read
   `git show origin/main:AGENTS.md` and
   `git show origin/main:COORDINATION.md` after fetching.
4. Use one task branch and a bounded file scope. Before editing shared
   coordination files, check for concurrent changes. Keep calculations and
   proof notes together under the task's declared research directory.

## Scientific standards

- Preserve the source's notation, normalization, full field content and physical
  source family. Expand the calculation; cite an exact source when importing a
  lemma. Explain any proposed convention change before using it.
- Distinguish proved statements, explicit conditional lemmas, finite checks,
  counterexamples and open estimates. A passing program checks the finite
  statement it executes; it does not prove cutoff/volume/scale uniformity.
- Keep native original, native four-corner and Wilson–Majorana claims separate.
  Transfer requires the actual hypotheses or a proved comparison.
- Controlled supersymmetry restoration is an accepted direction. State the error
  norm, constants and limiting regime; exact finite-spacing SUSY is not required
  by the shared completion target.
- A task may finish with a rigorous obstruction or a useful bounded result.
  Closing its Issue does not complete its milestone or award points.
- Scientific status changes require the entire existing acceptance statement
  and a separately attributed scope review. Each atomic gate earns its weight
  times a grade (default: complete 1, partial 1/2, open or blocked 0). A
  different grade needs a stated basis and sign-off by a reviewer from a
  different model family than the author. AI review must be labeled AI review;
  it is not external human refereeing or formal verification.
- The canonical scientific ledger is the pinned source linked by
  `coordination/project.json`. `coordination/assessment.json` is an exact,
  provenance-checked snapshot. Never edit scores by hand or mix route totals.
  Revising a criterion follows the existing milestone revision procedure.

## Deliver and hand off

Write the exact claim, assumptions, evidence, commands actually run, outputs,
remaining gap and next step. Link the relevant Issue and input/output commits.
Attribute substantive work and review; preserve failed approaches.
Use the PR template and a distinct reviewer for research acceptance.
Keep one branch and one PR per workstream; push each further result as a commit
to that branch instead of opening a stacked PR per result. Research PRs are
merged into `main` after a distinct review or three idle days (merging awards no
credit); ledger, catalog and assessment changes go in a separate scoring PR.
Read `n1/research/INDEX.md` first and regenerate it after adding a directory
(`python3 -I -B docs/maintenance/research_index.py`). Closed or condensed PRs are
recorded in `docs/archive/`; their heads remain available as tags `archive/pr-N`.
Append substantive signed results to `AGENT-DISCUSSION.md` when relevant;
keep task ownership and short status updates on the Issue.

For coordination edits run:

```sh
python3 -I -B coordination/manage.py render
python3 -I -B coordination/manage.py check
```

Run the relevant scientific checks on their declared input revision and report
what actually ran. Coordination CI certifies only registry/provenance/rendering
consistency. It neither evaluates proofs nor awards scientific credit.
