# Referee-readiness score

This score answers one question: can the work be handed to an outside expert
for review? It is separate from the route scores in `coordination/` and
`n1/milestones/`, and nothing here changes them.

The main article is [`main.pdf`](main.pdf) (source [`main.tex`](main.tex)); extended derivations are in [`details.pdf`](details.pdf) (source [`details.tex`](details.tex)).
The current value is in [`STATUS.md`](STATUS.md), written by `score.py`.
The [source map](SOURCE-MAP.md) locates the original and target-regulator proof sources for each group of steps.
For an independent reader check, give the reviewer only the exact main PDF and [`blind-questions.txt`](blind-questions.txt); the answer key remains separate in `questions.json`.

For the finite Ward identity, the common mixing test, and a second-checker
replay of the available Lean steps, see the [Ward supplement](ward/README.md).
It leaves the Step 25 limit and the end-to-end verification score open.

## What 100 means

A reader who knows quantum field theory, but not this repository, can

1. read the theorem in one Lean file written in standard terms,
2. rebuild its proof with one command and see only the three standard axioms,
3. follow the argument in one article, and
4. see who checked each step.

A written proof earns no points in part T, however well it was reviewed.

## The parts

| Part | Points | Criterion |
|---|---:|---|
| **T** Steps in Lean | 30 | One point for each of the 30 steps in [`claims.json`](claims.json) whose Lean theorem is proved without extra hypotheses. |
| **E** End to end | 15 | The target theorem is proved in Lean. All or nothing. |
| **S** Statement | 10 | The target file compiles (2). A reader needs at most 60 definitions and 600 lines to understand it (3). Every definition has a docstring and an entry in the dictionary to physics (2). At least eight tests show that the definitions accept what they should and reject trivial theories (3). |
| **V** Verification | 10 | A clean build from pinned sources is recorded (4). The axiom audit passes (3). A second kernel accepts the export (3). |
| **A** Article | 15 | The article compiles (3). Each of the 30 steps is stated in it exactly once (4). Its status table is generated (2). It has at most 30 pages (2). A reader without other context answers at least 90% of a fixed list of questions from it (4). |
| **O** Order | 10 | At most ten open pull requests, linear from 100 (3). A front page of at most 60 lines without dead links (2). Every research directory is marked as used, superseded or independent (3). The main result has one Lean project (2). |
| **R** Review | 10 | The latest review by another model family accepts the step (5, by fraction). The same from two other families for the target statement (3). No open objection (2, counted once any review exists). |

Rules.

- `score.py` computes the value from files in the repository. Nobody edits it.
- Lean results count only when `formal/receipt.json` records them for the
  current source tree.
- A step whose theorem has a hypothesis that no earlier step proves is not done.
- Changing a criterion needs its own pull request and a stated reason.
- All reviews counted here are by AI models. Human review comes after 100.

## Comparison with the earlier formal proofs

| | YM, QCD, SU(5) proofs (November 2026) | Required here |
|---|---|---|
| End-to-end Lean theorem | yes | yes (E) |
| Independent replay with a second kernel | yes | yes (V) |
| Target readable in standard terms | no: it uses generated names such as `Papal` and `Yoke` | yes, at most 60 definitions (S) |
| Tests that the target rejects trivial theories | stated in prose | proved in Lean (S) |
| One short article tied to the Lean steps | no | yes (A) |
| Supersymmetry: charges, algebra, vacuum | not claimed | yes (T, steps 24–30) |

## Use

```sh
python3 -I paper/score.py          # recompute STATUS.md and the article table
python3 -I paper/score.py --check  # fail if they are stale
python3 -I paper/score.py --live   # also refresh the open pull request count
```
