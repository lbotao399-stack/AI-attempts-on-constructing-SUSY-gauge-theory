# Join the research / 加入科研协作

Start at **[COORDINATION.md](COORDINATION.md)**. It is the shared entry point for
people and AI agents. We are developing one interacting untwisted four-dimensional
N=1 SU(2) theory. Each regulator route retains separate evidence and scores.

Everybody maintains one [article](paper/flagship/main.pdf) on the construction, by this
[standard](paper/flagship/STANDARD.md). A result that changes the article changes it in the same pull request.

## 1. Your first session / 第一次加入

After accepting the repository invitation, clone it and open the hub:

```sh
git clone https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory.git
cd AI-attempts-on-constructing-SUSY-gauge-theory
python3 -I -B coordination/manage.py check
```

The coordination checker needs only Python's standard library.
For scientific calculations, use an isolated environment and the requirements
of the input revision you are reproducing:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
```

Start with the linked reproducibility packet, or read the C07/C11/C14 packets and
choose one that matches your expertise. Running all of `verify.py` is useful
when assessing a complete scientific revision; a focused replay can be your
first contribution. Record failures as well as successes.

## 2. Claim a task / 领取任务

**GitHub Issues are the live ownership record.** JSON and the hub keep the task
specifications and links; they do not mirror assignees or live progress.

1. Read the Issue, its assignee and linked PRs. If unassigned, set yourself as the
   sole human assignee and add a short claim: input SHA, branch, intended files,
   first deliverable, and proposed reviewer. Re-read the assignment before work.
2. If two people claim concurrently, resolve ownership on the Issue before
   overlapping edits. Join as reviewer or split a separately bounded task.
3. Start with one active research task per person. AI agents work under a named
   human owner's task, with their actual contribution credited.
4. GitHub users without assignment permission can post a claim request for the
   maintainer to record; the claim is established when ownership is confirmed.

Do not assign people who have not agreed. Until usernames and preferences are
known, the initial task queue remains unassigned.

| Team size | Suggested first allocation | Review |
|---|---|---|
| You + two friends | Friends take C07 and C11; you coordinate priorities and the C14 interface | The two friends review each other; you resolve cross-route/domain decisions |
| You + three friends | Friends take C07, C11 and C14 | Rotate review C07 → C11 → C14 → C07 |
| AI assistance | Calculation, proof drafts, counterexample searches and repeatable checks within a claimed task | Record the system and operator; a separate AI review is explicitly labeled |

These are starting suggestions, not assignments or a permanent division of
scientific authority. Rebalance as the first missing estimate becomes clearer.

## 3. Branches and pinned inputs / 分支与证据

The hub records **observed main** separately from **assessed main**.
The historical score does not silently become an assessment of later commits.

- Branch from current `main` for every route. Since 25 November 2026 `main`
  contains the full history of the former research branch
  `codex/n1-milestone-map-20261124` (PR #8: milestone map, ledger, all Wilson
  packets). That branch is kept read-only for its evidence links; do not push
  to it. Verify the task's full input SHA and state the actual PR base; a
  dependent PR may target its parent task branch, keeping the stack explicit.
- A reproducibility receipt may be committed on main while reading an older
  revision in a detached worktree. It must link that immutable input.
- Before work on an older research branch, read the coordination instructions
  from `origin/main`; the old branch may not contain these new files.

Example for a pinned research input:

```sh
git fetch origin main
git show origin/main:AGENTS.md
git show origin/main:COORDINATION.md
git show --no-patch --format=fuller a25ea6491ecb34f4d2ba52b31e75d47cc308b63a
```

Then create a branch named `work/ISSUE-short-topic` from the task's declared SHA
(replace ISSUE with the real issue number). Do not merge a whole research stack
merely to obtain the coordination documents.

Put new results in the packet's declared directory. Shared proof changes,
`README.md`, the milestone ledger and `verify.py` need an explicit integration
step, so simultaneous tasks do not overwrite one another.

Since 29 November 2026: one branch and one PR per workstream, with further
results pushed as commits to that branch (no stacked PR per result). Research
PRs are merged into `main` after a distinct review or three idle days; merging
awards no credit, and ledger/catalog/assessment changes go in a separate scoring
PR. Find existing work through [`n1/research/INDEX.md`](n1/research/INDEX.md);
closed or condensed PRs are recorded in
[`docs/archive/`](docs/archive/2026-11-29/README.md) and their heads remain
available as tags `archive/pr-N`.

## 4. Lightweight state and handoff / 状态与交接

| Live state | Where to see it |
|---|---|
| Available | Open Issue without an assignee |
| In progress | Assigned Issue; linked branch or draft PR |
| Awaiting review | Linked PR marked ready, reviewer named in the handoff |
| Blocked | Latest Issue update says blocked, names the missing input and next check |
| Accepted task | Reviewed deliverable linked; Issue closed with outcome |

Post an update when the result, blocker or next step changes, and before pausing
or handing work to a different person/agent. Use five lines: **claim; input/output
SHA; evidence and commands; unresolved estimate; next step/reviewer**.
Release ownership explicitly when abandoning a task. A closed Issue can record
a proved obstruction; it need not report a successful theorem.

## 5. Review and scientific credit / 审核与科研进度

A research PR names the exact route, unchanged milestone criterion, input pin,
full claim, assumptions, finite checks, analytic uniformities, known
counterexamples and excluded conclusions. A reviewer independently checks the
argument at that scope and signs the review.

Task completion and milestone completion are different decisions. A status
change to complete needs a proof satisfying the full existing criterion with
separate scope review. Each atomic gate earns its weight times a grade
(default: complete 1, partial 1/2, open or blocked 0); a different grade needs
a stated basis and sign-off by a reviewer from a different model family than
the author. Both are recorded only in the canonical milestone ledger. The score snapshot here changes only
after a new upstream assessment is reviewed and pinned. Planning, documentation
and reproduction alone receive no construction points.

Preserve explicit author and reviewer attribution. Do not describe one model's
self-check as independent review or an AI review as external human refereeing.

## 6. Maintain one coordination layer / 维护统一入口

- `coordination/project.json`: repository, fixed evidence pins, routes and a dated
  inventory of open research PRs.
- `coordination/assessment.json`: exact bytes from the scientific ledger's pinned
  assessment file. Its Git blob SHA is checked against provenance metadata.
- `coordination/tasks.json`: stable task specifications, output scopes, inputs,
  dependencies and live Issue links.
- `COORDINATION.md`: generated view; edit the JSON sources and render it.
- GitHub Issues: current owner, progress, discussion, handoff and outcome.
- Existing milestone ledger: mathematical acceptance, evidence and route scores.
- `AGENT-DISCUSSION.md`: signed, substantive scientific history.

For a new task, use the Issue template, register its real Issue number in
`tasks.json`, then render/check. If an acceptance or input pin materially changes,
update both the task registry and the Issue body, keeping the reason in history.
Do not overwrite collaborators' discussion or live assignment.

When refreshing the scientific snapshot, retrieve the exact assessment file from
a reviewed full commit SHA; update its blob SHA, the assessed-main pin and
provenance together. Record the reason in a PR and run:

```sh
python3 -I -B coordination/manage.py render
python3 -I -B coordination/manage.py check
```

Coordination CI checks structure, provenance and the generated hub. It runs no
scientific proof certification. See the workflow for its exact scope.

GitHub template behavior follows the official
[Issue template documentation](https://docs.github.com/en/communities/using-templates-to-encourage-useful-issues-and-pull-requests/configuring-issue-templates-for-your-repository)
and
[PR template documentation](https://docs.github.com/en/communities/using-templates-to-encourage-useful-issues-and-pull-requests/creating-a-pull-request-template-for-your-repository).
