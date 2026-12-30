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

Branch `issue1655/odd-branch-open-rows` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_branch_open_rows/`.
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
python3 -I -B replay.py --sources /workspace/rows /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, nine ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd) and the November PDF.
Each of the nine packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
eight the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/rows`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Rectangular.olean" Rectangular.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Saddle.olean" Saddle.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_raw.py
python3 -I -B -W error check_odd.py
python3 -I -B -W error check_guard.py
~~~

## Formal boundary

[Rectangular.lean](Rectangular.lean) works on additive spaces.
For the interpretation in [inverse (1)–(3)](inverse.md) use
$\mathrm{Row}$ with $P,Q=1-H,B=1+C$, forward factors
$A_F,A_G$ and reverse factors $B^\natural A_F^\natural,A_G^\natural$.
The Gram data require a right inverse $N$ of $Z$ and injectivity of
the completed domain Gram. Theorems Gram.right_inverse, left_inverse,
solve_iff, raw_creation and raw_removal identify the retained solve
and the actions on arbitrary arguments. For $B'=(1+D)B$ on the
occupied range, Change.graph_change proves the exact secant
$Y'-Y=(E'_p)^\dagger D E_h$ in real notation. There are corresponding
particle, hole and oblique identities. ZeroAlias.Pole gives the
solve, recovery and individual ends in (5) from the nonprincipal
graph and the two principal coefficients with their inverses.

[Saddle.lean](Saddle.lean) uses the same Row. Row.saddle_square
gives (1) on the entire space. Restriction and Gram theorems carry
injectivity and surjectivity to the needed tests. Gram.back_right
and back_left verify the inverse formulas, using also the left
inverse property of $N$ for back_left.

[Audit.lean](Audit.lean) checks 60 and 12 theorems respectively.
Of the 72 declarations, 17 use no axioms and 55 use only propext
in [the full transcript](axioms419.txt). There are no proof holes
or added axioms. The formal part proves the finite algebra only.
Adjoint interpretation, norm estimates, the analytic strip,
curved perturbation, guard margins and physical dictionary are
mathematical arguments with inputs listed in [README](README.md).

## Exact and adversarial controls

[exact.json](exact.json) records the three compared outputs.

* [check_raw.py](check_raw.py) uses one spin copy and color on
  axis four with $M=1,L=3$. The smooth symbol is tested at
  $0,\pi/2,\pi$ and the phased measured box separately at
  $0,\pi/2$. Three retained aliases suffice. Checks include both
  Grams, the block inverse, the removable pole, and the continued
  reverse wave. A deliberately nonstationary algebraic displacement
  $3^{-220}$ exposes a change at both ends from an extra fine
  projection.
* [check_odd.py](check_odd.py) tests 8064 shifted straight faces
  across the 28 odd classes. The separate neutral four-AP test
  uses 81 aliases per momentum and outward integer rounding with
  180 fractional bits. After extracting $-iL^{-3/2}$ the three
  intervals at each side give the erroneous fourth component
  divided by $n$, its second difference divided by $n$, and
  the correct component multiplied by $n$, in units of $10^{-8}$.
  The sides 32, 64, 128, 256 are diagnostic even grids, including
  off-trajectory cases. Interval overlap under reflection is a
  consistency check. The proof of the rates is in [sharp](sharp.md).
* [check_guard.py](check_guard.py) checks degree-six truncated
  series for noncommuting SU(2) inputs, orientation, center,
  noise signs, tree gradient, residual rotation and a finite
  mean comparison with a crossing contribution. Bounds on the
  whole path use the proof in [guards](guards.md).

## Review record

The coordinating agent developed the weighted inverse and transport,
branches, sharpness, Saddle, curved and guard tests and replay.
Three separate same-family agents contributed and cross-checked
different parts.

* The operator agent supplied Rectangular, reviewed transport,
  guards and sharpness, compiled both modules and reran the raw
  and odd checks.
* The diagnostics agent supplied the raw tests, reviewed the
  transport, guard and sharpness arguments, and independently
  checked the intervals with 62-digit sums.
* The source agent supplied the guard argument, contributed the
  second-difference test and reviewed transport, branches, source
  names, scope and the guard check.

Review clarified the independent forests, the hypotheses at both
ends of a hybrid comparison, reverse sums and the stationary cap.
An early reading of the wrong graph blocks missed the adjoint.
They do reach the physical raw chiralities. Section 3 of sharp
gives the corrected conclusion. This is a failure of a formula
with deleted coarse ranges. The original raw rows obey (13).

The local result leaves hard groups, failed-mask costs, joint cluster
summation and gauge-integrated odd normalization open. No positive
sea mass, fitted trajectory change or final pairing was used.
