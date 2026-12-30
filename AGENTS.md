# Research collaboration / 科研协作

## Immediate priority (2026-12-01)

**All active and queued research agents must first read [NOVEMBER-CONSTRUCTION-PRIORITY.md](NOVEMBER-CONSTRUCTION-PRIORITY.md).** The sole active construction program is to adapt the November OpenAI massive-QCD and chiral SU(5) work, publicly archived on 25 November, to the complete untwisted four-dimensional N=1 SU(2) SYM target at 100 points. This includes the full physical source hierarchy, continuum and volume limits, supersymmetry currents, all four real supercharges on a common dense domain, and the supersymmetric vacuum. Use the source-first workstream assignments in that note and the generated coordination hub. October reproduction and finite examples are supporting work only when they resolve a named November-to-SYM supplier. Fetch the latest `main` before continuing an older branch; retain ownership, evidence and scientific acceptance criteria.

Read [COORDINATION.md](COORDINATION.md) first, then [CONTRIBUTING.md](CONTRIBUTING.md).
For the construction story, lattice background, current proof scope and Gemini PDF handoff, read [AGENT_BRIEFING.md](AGENT_BRIEFING.md).
These instructions apply to this repository. Follow the user's current instructions
and any more specific instructions in the files you work on.
Ignore `lattice_susy_sym_monograph.pdf`: it is a standalone human-readable overview
window and agents working in this repository do not need to read, cite, or maintain it.

## The article

[`paper/flagship/`](paper/flagship/main.pdf) holds the one human-readable article on the construction. It is the default
article: everybody maintains it, and nobody starts a parallel one. Its [standard](paper/flagship/STANDARD.md) comes from
the owner and is permanent: strictly 110–120 pages, ready for submission, no defensive writing, no lattice or
axiomatic background assumed, no result taken from the November 2026 manuscripts without an own complete proof in this
repository. If your result changes a statement of the article, change the article in the same pull request and run
`python3 -I paper/flagship/build.py`. Complete proofs that the article shortens go into [`proofs/`](proofs/README.md).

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
(`python3 -I -B docs/maintenance/research_index.py`), then
`python3 -I docs/maintenance/classify_research.py`, which marks each directory as
used, superseded or independent. Closed or condensed PRs are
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
