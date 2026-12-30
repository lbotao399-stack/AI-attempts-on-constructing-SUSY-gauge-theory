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

Branch `issue1655/odd-unmarked-additive-reset` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_unmarked_additive_reset/`.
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
python3 -I -B replay.py --sources /workspace/additive /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /workspace/scratch/issue1655-odd-branch-open-rows-36f5c076.zip /workspace/scratch/issue1655-odd-hard-group-payment-b96b53cc.zip /workspace/scratch/issue1655-odd-seed-free-e0b9ef4e.zip /workspace/scratch/issue1655-odd-unmarked-guard-3700069e.zip /workspace/scratch/issue1655-odd-occupied-pairs-b6c7d985.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, fourteen ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd, Rows, Hard, Seed, Guard, Pairs) and the November PDF.
Each of the fourteen packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
thirteen the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/additive`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Wave.olean" Wave.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Mask.olean" Mask.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Pair.olean" Pair.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_wave.py
python3 -I -B -W error check_pair.py
python3 -I -B -W error check_cumulant.py
~~~

## Formal and exact checks

The 89 theorem declarations comprise 35 in [Wave](Wave.lean),
41 in [Mask](Mask.lean) and 13 in [Pair](Pair.lean). All
compile with warnings fatal. The complete `#print axioms`
audit matches [axioms419.txt](axioms419.txt). Forty-four
have no axiom dependency, 21 use only `propext` and 24
use `propext` and `Quot.sound`. There are no new axioms,
proof placeholders or native decision shortcuts.
[Sources](sources.md) describes the scope and application.
The analytic estimates and the lattice specialization
are written arguments.

Each exact result is compared byte for byte to the compact
serialization of its entry in [exact.json](exact.json).

* `check_wave.py` uses an eight-dimensional paired
  algebraic example with occupied rank six and plus
  rank four. It checks all 56 minors at $e^{z/2}=9/8,7/8$,
  tests the secant against a wrong factor order, and
  detects erroneous complex conjugation at $1+i/32$.
  The first two scalar log derivatives are $63751/29575$
  and $17136768/34987225$. These tests require no
  invertible projection onto plus.
* `check_pair.py` performs rational axial alias extraction
  after pole removal for $L=3,9$, giving slope $i/2$.
  It checks the crossing gauge including wraps for $L=3,9,27$
  and side 32, enumerates the signed interleavings and
  uses an exact correlated three-variable test. The
  connected answer is $142/9$. The algebraic covariance
  test does not estimate the A slice Gram.
* `check_cumulant.py` uses independent heat and Wick
  evaluations with a Wilson plaquette, artificial occupied
  jet, two tags and common Gaussian. The three retained
  test entries are $\rho(9/8,-3/4,-17/12)$ in degrees
  zero, two and four. Losing a shared contraction costs
  $\rho/3$. It also checks all eight mask patterns and a
  corrected double-wrap clover with response $u$ where
  an uncorrected stencil gives $u/2$. Only the local
  plaquette and clover are physical stencils in this test.

These finite examples test identities and errors in order,
sign and covariance. They certify no fitted history, global
flat odd configuration or integrated uniform estimate.

## Adversarial review

Three separate same-family Codex agents assessed the
draft outside their own code. Their checks and the
changes in response are recorded here.

* The cumulant diagnostic author checked the paired minor,
  crossing tangent, Gram lower bound and Pair proof. The
  review required explicit control of the inverse-power
  coefficient beyond its size. Grades §3 now gives the
  cut-to-ideal telescope (6) and the corresponding
  Hessian and cubic comparisons.
* The Wave author reviewed Grades, Reset and Mask. The
  revised argument distinguishes the summed kinetic
  reading in (16) from the bound on separate labels and
  records the signed root-to-path attachment explicitly.
  The removed clover is replaced once.
* The Mask author checked Log, Grades, Quartic, Wave
  and Pair under their stated inputs. Quartic §4 now
  charges the fitted wave effect on the higher orders,
  isolates the later exact redistributions and specifies
  the numerical completion before cutting lifted endpoints.

These are technical draft reviews. They do not establish the
remaining hypotheses listed in README or certify any later
integrated or project-level claim.
