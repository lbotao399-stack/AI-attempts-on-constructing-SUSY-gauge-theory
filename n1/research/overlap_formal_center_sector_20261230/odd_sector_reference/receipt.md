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

Branch `issue1655/odd-sector-reference` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_sector_reference/`.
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
python3 -I -B replay.py --sources /workspace/odd /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, eight ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant) and the November PDF.
Each of the eight packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
seven the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/odd`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Twists.olean" Twists.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Cofactor.olean" Cofactor.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_anchors.py
python3 -I -B -W error check_charts.py
python3 -I -B -W error check_cofactor.py
~~~

## Formal boundary

* [Twists.lean](Twists.lean) proves the comparison matching on the
  six bits using kernel reduction, the abstract Gram budget, signed
  walk estimate and the first bounds in flags §1. In
  `Twists.face_obstruction` instantiate the five vectors by the
  identity and four wrap holonomies as unit quaternions, the action
  by conjugation and the amount by nonnegative reals. Supply the
  metric laws, dependence in real dimension four and the signed
  $n^2$ swaps of each lifted square with the correct period.
  The resulting bounds are one on the plane sum and one third
  on its maximum. The stronger quaternion product estimates
  (19)–(20), counting and sharp examples are mathematical proofs
  in [flags](flags.md).
* [Cofactor.lean](Cofactor.lean) proves the paired determinant,
  trace, dispersion and smooth contraction algebra with integer
  coordinates after clearing denominators. To read
  `OddTest.smooth_bound` in (4), count $r=24L^{16}$ tuples for
  four independent four-dimensional boxes and path order, with
  $w=r/L^4$ appearances of each fine site. The rows contain real
  coordinates of transported samples, including the paired signs.
  Their raw sums are coordinates before averaging, so the trace
  is $r^2 L^{-3}\|S_j\psi\|^2$ and total sample energy is
  $w\|\psi\|^2$. This gives (4) by the same sums of squares over
  reals. The formal code takes counts, energy and coordinate
  matching as inputs. `relative_charge` takes the base rank residue,
  neutrality and terminal charge balance as hypotheses.
  `active_pair` and `radius_gain` verify the two powers for
  natural degrees and integer radii and costs. The corresponding
  real monotonicity, CAR conventions, centered pullback, geometry,
  history integration and scale estimates are mathematical arguments.
* [Audit.lean](Audit.lean) audits all 22 plus 16 named theorems.
  The replay checks the source enumeration against the actual
  output and [axioms419.txt](axioms419.txt) byte for byte.
  Dependencies are subsets of `propext`, `Quot.sound` and
  `Classical.choice`. No new axioms or proof placeholders are used.

## Exact fixtures and separate review

* [check_anchors.py](check_anchors.py) checks all 28 odd lifts,
  corrected angular curls, charged and neutral hops and AP seams
  on 113232 sampled faces, including the full side-four uniform
  grid and sampled four-dimensional side-32 sites. It also checks
  full side-32 planar curl solves, counts 377 and 346 for two
  concentration thresholds, and the single flipped sheet example.
* [check_charts.py](check_charts.py) tests the vertex transitions,
  face and composition identities for all 28 odd arrays and all
  relevant parities, and the centered parent identity on nine
  discrete scale choices. In total it checks 348800 identities.
* [check_cofactor.py](check_cofactor.py) computes eight signed
  bordered Pfaffians with symbolic row variables, independently
  of (2), on rotated 16-slot projectors with both index signs
  and nullities two and six. It checks a neutral AP tensor example
  on sides 96 to 32 with the moment form of dispersion, a rational
  tilted block away from zero pivot, 3900 allowed residue splits
  and integer examples of the terminal radius factors.
  [exact.json](exact.json) contains the canonical outputs. No
  fixture is a spectral proof for the physical family or a
  measurement of the gauge integral.

The coordinating agent wrote the trace comparison, spectral proof,
normalization and marked estimates, Cofactor.lean, the corresponding
symbolic checks and replay. The operator agent contributed Twists.lean
and the dimension argument. The diagnostics agent contributed the
anchor fixtures and angular construction. The locate agent developed
charts.md, the sign tests and the single adapted pair proposal.

* The operator agent independently checked the trace, period
  comparison, flags, chart and marked arguments and compiled
  Cofactor.lean. The diagnostics agent checked the smooth band
  argument and rank, trace, period and marked estimates and
  independently compiled Twists.lean.
* The locate agent reviewed the flags, cofactor, normalization
  and marked argument, including the direction of (16) and
  the difference between a physical pair and a held test.
  This agent independently reran both anchor and cofactor checks
  and matched the canonical outputs and byte hashes.

Next verify the unmarked individual branch estimates, especially
the off-domain extensions, likelihood normalization at held links
and the regular absolute sum in (13). The marked transfer also
needs independent control of its guarded response and open rows.
The [README](README.md) gives all qualifications on the common
target and analytic inputs. Neither review nor the replay discharges
those hypotheses.
