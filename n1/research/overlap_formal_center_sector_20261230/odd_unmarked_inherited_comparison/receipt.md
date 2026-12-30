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

Branch `issue1655/odd-unmarked-inherited-comparison` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_unmarked_inherited_comparison/`.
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
python3 -I -B replay.py --sources /workspace/inherited /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /workspace/scratch/issue1655-odd-branch-open-rows-36f5c076.zip /workspace/scratch/issue1655-odd-hard-group-payment-b96b53cc.zip /workspace/scratch/issue1655-odd-seed-free-e0b9ef4e.zip /workspace/scratch/issue1655-odd-unmarked-guard-3700069e.zip /workspace/scratch/issue1655-odd-occupied-pairs-b6c7d985.zip /workspace/scratch/issue1655-odd-additive-reset-7f1a515b.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, fifteen ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd, Rows, Hard, Seed, Guard, Pairs, Additive) and the November PDF.
Each of the fifteen packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
fourteen the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/inherited`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Geometry.olean" Geometry.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Charge.olean" Charge.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Splice.olean" Splice.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_geometry.py
python3 -I -B -W error check_history.py
python3 -I -B -W error check_clusters.py
~~~

## Formal and exact checks

The 52 theorems in [Geometry](Geometry.lean) (12),
[Charge](Charge.lean) (31) and [Splice](Splice.lean)
(9) compile with warnings fatal. The full `#print axioms`
output in [axioms419.txt](axioms419.txt) has 12 with no
axiom dependencies, four using `propext` alone, 25 using
`propext` and `Quot.sound`, and 11 using those two with
`Classical.choice`. No new axiom, proof placeholder or
native decision shortcut occurs. Read [the scope of
specialization](sources.md) separately.

Each test emits canonical compact JSON checked byte for
byte against the corresponding record of [exact.json](exact.json).
The output hashes are in the replay log.

* `check_geometry.py` exhausts 340,704 centered pairs
  modulo translations on coordinate circles with sides
  32, 96 and 288 and ratios 3, 9 and 27. It checks the
  extremal offset bound, equality cases, a twelve-step
  varying-width test with independently shifted lifts
  and ten exact rational placements of (7). Dropping
  the root alignment term fails in five placements.
* `check_history.py` tests 10,752 translated edges over
  all 28 odd period matrices, compares direct finite
  occupation algebra with an ordered contraction calculation
  giving $192/625$, and retains negative queries and an
  occupied winding support through deletion. A rational
  forced-packing example has zero scalar body but a
  nonzero attached four-slot coefficient $192/4375$.
  Its input variation is polynomial. The two-site
  projections and packing incidence sets are algebraic
  fixtures, without any assertion that these placements
  realize the full physical halos.
* `check_clusters.py` compares the formal scalar log
  through degree five with a direct signed connected
  graph sum, tracking supports, seed and old-cover
  counts. All 75 coefficients agree. Keeping only
  local entries gives 45. The repeated coefficient
  is $243/15625$. The distinguished exceptional
  response has 50 coefficients before exponentiation.
  Subtracting once per owner instead of once per
  excluded cluster changes 35 terms. These counts
  are specific to the four-activity fixture.

The finite calculations establish no uniform estimate
or physical normalization.

## Adversarial review

Three separate same-family AI agents reviewed draft
sections outside their contributions.

* The author of the history diagnostic reviewed the three
  Lean modules and Support. The revision spells out the
  difference between the neutral filter and exact degree,
  distinguishes signed incoming keys, and separates
  generator centering from comparison-only contacts.
* A source reviewer developed the strict cutoff observation
  and then checked the written specialization and Operations
  for support shrinkage, selector and tag errors. The
  revision specifies boundary conventions for suprema and
  open bare branches, restricts (3) to the actual gas,
  and requires the complete initialized labels.
* The Charge author independently reviewed the estimates,
  fixed correction rules and cutoff induction. Bounds now
  explicitly excludes **all** frozen correction histories
  from variable counts and states the diameter condition
  also for terms with no surviving slot.

These were technical draft reviews under stated hypotheses,
with no claim of independent project acceptance.
