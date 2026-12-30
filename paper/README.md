# Referee-readiness score

This score answers one question: can the work be handed to an outside expert
for review? It is separate from the route scores in `coordination/` and
`n1/milestones/`, and nothing here changes them.

The main article is [`main.pdf`](main.pdf) (source [`main.tex`](main.tex)); extended derivations are in [`details.pdf`](details.pdf) (source [`details.tex`](details.tex)).
The current value is in [`STATUS.md`](STATUS.md), written by `score.py`.
The [source map](SOURCE-MAP.md) locates the original and target-regulator proof sources for each group of steps.
For an independent reader check, give the reviewer only the exact main PDF and [`blind-questions.txt`](blind-questions.txt); the answer key remains separate in `questions.json`.

## How to check the finite theory

Read the [comparison with November §116](november.md) alongside the
[definitions in Lean](dictionary.md). The following calculations use the
same two-link hops and positive Berezin exponent as the article.

1. [Choose a cutoff](cutoff.md). Its positive type proves the pure-gauge
   part of reflection positivity. The full Step 5 is still open.
2. [Pass from fine plaquettes to the Wilson gap](regulator.md), then
   [differentiate the local expansion](locality.md).
3. [Compare the two fermion integrals](sources.md). Follow an ordered
   insertion through a zero mode and the change to a block variable.
   [Which bilinear is odd?](sources.md#which-bilinear-is-odd) Derive the
   subtraction of six and check a coincident product in [Step 11](reviews/b3112c580-step11.md).
4. [Check the index](index-four.md). The explicit cap in this proof is
   stronger than the cap needed to define the overlap operator.
5. [Integrate the discarded gluino](fluctuation.md) and
   [bound the constrained gauge Hessian](gauge-fluctuation.md).
   These two calculations use the centered maps of Step 6. To compare
   with Step 7, first identify the average in each statement.

| Statement | Where the transport ends | What is controlled |
|---|---|---|
| [06](../formal/overlay/Paper/Step06.lean) | Center of a cell of side three | Exact composition of deterministic maps. The site Gaussian in part 6 belongs to the initial field. |
| [07](../formal/overlay/Paper/Step07.lean) | Corner of a cell of any integral side dividing the period | Two quadratic forms with penalties, their inverses and determinants at a fixed background. |
| [08–10](main.tex) | The average prescribed at each step of the flow | The joint interacting estimate must include the independent noise of each block step. |

Even at ratio three the gluino coefficients differ. The
[centered row](../formal/overlay/Paper/Transport.lean) has 81 entries
in color blocks, each an orthogonal transport times $1/9$. The
[corner row](../formal/overlay/Paper/GluinoGap.lean) uses $1/81$
and includes the antiperiodic signs on the path. For a fixed spin and
output color the squared norms are $81/9^2=1$ and $81/81^2=1/81$.
Moving the base point by a unitary matrix preserves row norms.
It cannot identify these two averages.

For the continuum statement, [check the two conditions in Step 22](interaction.md).
The theorem scales two Minkowski test functions. The argument in the
article starts from the two-point function at Euclidean time separation.

[Step 28 on Schwartz words](charges.md) derives the matrix-element limit
and the restriction to the target fields from the local charge identity,
the energy bounds and the vacuum equations. The argument does not require
a mass gap. For [the one-plane twist in Step 30](twist.md), compare
the finite index, the free Pfaffian ratio and the interacting ratio.
[When can we divide?](reviews/afae13933-steps05-30.md) Check the vacuum
constants in Step 5 and the order of the limits in Step 30.

The [finite examples](check_finite.py) check factors and signs using exact
arithmetic. Uniformity in volume is proved in the corresponding calculations.

## Which November estimates have been checked?

| Source | Calculation | What remains separate |
|---|---|---|
| [§116](november.md) | Color factors, cancellations, Wilson gap, locality, pairing | SU(2) permits a mass term by color alone. |
| [(118.3)–(118.4)](repair-law.md) | Cyclic coloring and conditional independence | The geometric construction of admissible repaired links. |
| [(118.5)–(118.7)](running-band.md) | Uniform analytic strip, transported projection and compressed pairing | Identification with a running interacting covariance and the SU(5) phase. |
| [(118.11)–(118.17)](transfer.md) | Gauge normalization, stencil inverse, Fock substitution, shared randomness | Uniform interacting estimates for the different map used in Step 6. |

[Exact examples for §118](check_transfer.py) test the signs and multiplicities.
[Check the November archive and the two import lists](november.md#checking-the-november-release),
then [replay the proof inputs of Step 2](november.md#how-to-replay-the-proof).
The [Lean source](../formal/upstream.json) and the informal manuscript
have distinct revisions.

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
The [cold read](reviews/80c3aceb7-cold-read.md) records what a new reader
could recover. Run `python3 -I -B paper/check_read.py` to check its inputs.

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

The November column reports the projects' own claims. The [replay log and
its limits](november.md#checking-the-november-release) distinguish the
SU(5) archive check from the proof modules replayed for this project.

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
python3 -I -B paper/check_finite.py  # exact examples, using SymPy from requirements.txt
python3 -I -B paper/check_transfer.py  # finite November identities
python3 -I paper/score.py          # recompute STATUS.md and the article table
python3 -I paper/score.py --check  # fail if they are stale
python3 -I paper/score.py --live   # also refresh the open pull request count
```
