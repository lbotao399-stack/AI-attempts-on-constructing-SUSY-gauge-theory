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

Branch `issue1655/odd-occupied-contraction-sums` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_occupied_contraction_sums/`.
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
python3 -I -B replay.py --sources /workspace/pairs /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /workspace/scratch/issue1655-odd-branch-open-rows-36f5c076.zip /workspace/scratch/issue1655-odd-hard-group-payment-b96b53cc.zip /workspace/scratch/issue1655-odd-seed-free-e0b9ef4e.zip /workspace/scratch/issue1655-odd-unmarked-guard-3700069e.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, thirteen ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd, Rows, Hard, Seed, Guard) and the November PDF.
Each of the thirteen packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
twelve the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/pairs`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Alias.olean" Alias.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Projection.olean" Projection.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_symbol.py
python3 -I -B -W error check_order.py
python3 -I -B -W error check_shell.py
~~~

## Formal and exact checks

All 56 theorems compile with warnings fatal and the
complete #print axioms audit matches [axioms419.txt](axioms419.txt).
Forty-six have no axiom dependency and ten use only
`propext`. The Std proofs introduce no extra axioms,
proof placeholders or native decision shortcuts.
[Alias](Alias.lean) has 21 theorems and
[Projection](Projection.lean) has 35. [Sources](sources.md)
specifies the specialization of each group. These results
concern pole subtraction, finite graph and order identities.
The estimates for the assembled operator, analytic
continuation, path and support bounds are written proofs.

The three scripts use exact arithmetic. Each line of output
is compared byte for byte to the compact serialization of
its entry in [exact.json](exact.json).

* `check_symbol.py` uses the axial smooth alias block
  at $p=\pi/2$, $L=3$, $M=1,3$ over $\mathbb Q(\zeta_{36})$
  and wave factors $1,1\pm i/1000$. It computes the
  full alias sum, the principal subtraction, projection
  identities and a zero-fiber solve. A noncommuting
  rational test distinguishes the two possible inverse
  orders and gives entry $(0,2)$ of (12) equal to
  $-47212064/252854175$. Wave samples test algebra without
  certifying a chosen analytic radius.
* `check_order.py` uses the free Wilson Fourier block
  $L=3$, $M=1$, last momentum $\pi$, then a separate
  algebraic displacement $1/7$. It compares ten complete
  ket outputs against direct augmented minors. The
  crossed scalar is $-3/4$ and the unsigned shortcut
  gives $3/4$. A displaced test distinguishes the
  erroneous adjoint, a repeated key detects the
  misplaced half-identity, and raw spin tests detect
  inserting a projector. These finite examples are
  neither stationary graph data nor odd flat backgrounds.
* `check_shell.py` checks six cyclic differences including
  wraps at all nine frequencies, the fourth-convolution
  residue, dimension-four shell counts and summed weights
  at $L=9,27,81,243$, the one-short-image constraint
  and reciprocal matrix weights. The crude numerical
  constants used as diagnostics do not enter (5)–(6).

## Adversarial review

Three separate same-family Codex agents reviewed the
draft, assigned outside their own code. Each reported
no substantive error under the stated assumptions.
The reviews and resulting clarifications were as follows.

* The Alias author checked Charts, Sharp, the other
  Lean module and the full exterior diagnostic. Sharp
  now explicitly distinguishes a kernel at microscopic
  birth from a realized incident letter.
* The exterior diagnostic author checked the pole,
  shells, inverse estimates and Alias against the
  stated nonzero-wave continuation. The unscaled
  adjoint comments are now localized to zero wave
  in the source map. This reviewer also ran the other
  two exact scripts.
* The Projection author checked Symbol and Transfer
  against the A domain and the two Gram tests. The
  revised proof separates grouped Taylor labels from
  the original unit-wave perturbation expansion and
  identifies the cap required after test deletions.
  A second review checked all three sufficient slot
  weights and distinguished the bare coefficient from
  the running step coefficient in README.

The reviews are confined to these technical arguments.
The remaining inputs and project status are outside their scope.
