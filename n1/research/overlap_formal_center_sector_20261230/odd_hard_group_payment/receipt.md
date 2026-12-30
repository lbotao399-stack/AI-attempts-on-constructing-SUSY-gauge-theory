# Reproduction and review boundaries

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· task `overlap-formal-center-sector-20261230` · route
`adjoint_overlap` · D11/A09. Independent local research supplier
to [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907).
The maintainer owns [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
Human operator Renko6626. OpenAI Codex, GPT-6 family,
30 December 2026 UTC. The request specified GPT-6.3-Astra.
The precise deployment is not independently visible. Technical
reviews below are by separate same-family Codex agents. They
carry no independent human endorsement or project status decision.

## Local revision

Branch `issue1655/odd-hard-group-payment` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_hard_group_payment/`.
The delivery ZIP includes revision.json with the new commit, full
and lane trees, blob identifiers and incremental bundle hash. No
earlier packet, shared formal or paper file, owner, score, ledger,
remote issue, branch or pull request was changed. The ZIP contains
no donor code, prior packet or November manuscript.

## Replay

From this folder use Linux Lean 4.19.0 with Std at
`6caaee842e9495688c1567e78c0e68dbb96942aa` and Python 3.12.14
with SymPy 1.14.0. No Lake resolution is required. The separate
donor pin uses Lean 4.32.0 with Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`. The optional audit
checks that manifest and imports no donor module.

~~~sh
export PATH=/tmp/lean-4.19.0-linux/bin:$PATH
python3 -I -B replay.py
python3 -I -B replay.py --sources /workspace/hard /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /workspace/scratch/issue1655-odd-branch-open-rows-36f5c076.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, ten ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd, Rows) and the November PDF.
Each of the ten packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
nine the bundled blobs are also checked directly against the ZIP
files. The replay verifies the bundle prerequisites, parents,
trees, file identifiers, #907 input map, donor manifest and both
hashes of the November PDF.

The earlier low_rank_pressure source replay had a compatibility
issue when the prerequisite was present but unreachable in a shallow
scratch repository. All pins were independently verified. Here
the script makes the prerequisite reachable in its own temporary
bare repository and sets the shallow boundary there. The long
command was also run with a separate shallow store
`/tmp/marked-prereq-JSzdFU` holding the six required main-project
commits in place of `/workspace/hard`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Attach.olean" Attach.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Charge.olean" Charge.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_chords.py
python3 -I -B -W error check_masks.py
python3 -I -B -W error check_scores.py
~~~

## Formal and exact checks

[Attach.lean](Attach.lean) checks first incident ownership,
the single-owner budget identity and domination by all incident
choices, powers for ordered repeated choices, the pointed sum
and its hit bound, and the interleaving divisor. In
[Charge.lean](Charge.lean) the shared charge is moved from rows
to columns before using the column budget. The remaining
exponent fractions and nonsmall-group count are explicit.
Model.forced proves the first-hit consumption in (17) at any
fuel. With denominator $D>0$ and row sum at most $B\le D$,
fuel $k+1$ gives integer cost at most $B D^k$ on a nonempty
state. Divide by $D^{k+1}$ and take fuel at least the number
of flags. A completed state pads unused levels by unit weight.
The finite positive estimates use natural numbers. Common
denominators and continuity of the finite sums give the
corresponding bounds for nonnegative real majorants.
For row and column inequalities use multiplication to clear
all denominators, or approximate the finite costs from above
with an arbitrarily small slack in their bounds.

[Audit.lean](Audit.lean) prints all 19 + 8 theorem dependencies.
One theorem uses no axioms, ten use only propext and sixteen
use propext and Quot.sound. See [axioms419.txt](axioms419.txt).
There is no proof hole, native decision procedure or added axiom.
The Lean files verify the stated finite algebra. The bounds
on analytic kernels and their lift to a physical branch are
outside the formalization.

[exact.json](exact.json) records the following tests.

* [check_chords.py](check_chords.py) checks 92,160 elementary
  two-dimensional curls in the Cartan construction, including
  both wraps. It compares uniform charged fields at sides
  $96$ and $96L$, $L=3,9$, for all 28 odd lifts and powers
  $1,3/2,2$ using rational sine bounds. The small fixed
  thresholds in this check only separate the tested chords.
  The fields are in the positive bump collar. There is no
  assumption that the auxiliary predictor has vanishing
  noise, that the sampled sizes realize an asymptotic delay
  or that a finite sign gap follows from this calculation.
  A separate overlap control checks 6561 distinct fine columns
  and the $p=3/2$ inequality. The four-corner control exhibits
  a surviving assignment with a different witness at each
  corner if the face's own compulsory test is omitted.
* [check_masks.py](check_masks.py) compares direct disjoint
  enumeration with first-flag recursion for six legal
  packings and checks 23,436 ordered lists including repeated
  corrections. Of these, 9240 include an unmarked hit and a
  different marked correction on the same owner. The exact
  packing mass $311395/2097152$ is below the cap $27/64$.
  The calculation tests interleavings, connected merging and
  pointing. It also detects recharging one flag per occurrence.
* [check_scores.py](check_scores.py) differentiates the joint
  density at a fixed discontinuous half-space read through
  order six. Its exact moments agree with the alternative
  Gaussian distribution function calculation. The degrees
  of the scores are $0,2,\ldots,12$. A full inverse block
  differs from the inverse marginal and a repeated reflected
  coordinate produces a singular covariance. This is a
  finite Gaussian control of the change of variables.

## Review record

The coordinating agent derived and wrote the connected
estimates, source interfaces, Charge module, exact tests
and replay. Three separate Codex agents of the same model
family supplied initial analyses and then reviewed the
working mathematical files independently.

* Source review covered N pp. 113–121,134–138 and energy,
  propagation and packing. The reviewer proposed the
  recursive $p$ weight. Corrections distinguish the
  smoothing index from depth, justify the hard face's own
  partition test after deletion and lift along a spanning
  tree. In the comparison following (19) the draft omitted
  a factor $n^2$ in the improvement relative to the
  flag-count estimate. The displayed (19) was unchanged.
* The diagnostics reviewer checked the assignment and
  counting estimates, mask classes and integration §§3–4.
  The revision separates hard memberships before taking a
  supremum, retains cover slack at the counting endpoint
  and specifies marked rescaling and raw birth.
* The operator reviewer contributed Attach and independently
  reviewed integration, propagation and masks. The revision
  counts a marked sibling when the hit lies on an unmarked
  occurrence, keeps the full directional polynomial and
  distinguishes reduction from independent keep/delete
  choices. Both Lean modules compiled independently with
  warnings as errors.

Each reviewer rechecked the corresponding corrections. These
are technical cross-checks only. The first missing payment
addressed here concerns the compulsory seed product and failed
masks at fixed output. See [README](README.md) for the
retained analytic hypotheses and remaining scope.
