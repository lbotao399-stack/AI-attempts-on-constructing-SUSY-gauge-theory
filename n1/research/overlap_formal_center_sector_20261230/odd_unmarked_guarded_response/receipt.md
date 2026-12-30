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

Branch `issue1655/odd-unmarked-guarded-response` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_unmarked_guarded_response/`.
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
python3 -I -B replay.py --sources /workspace/guard /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /workspace/scratch/issue1655-odd-branch-open-rows-36f5c076.zip /workspace/scratch/issue1655-odd-hard-group-payment-b96b53cc.zip /workspace/scratch/issue1655-odd-seed-free-e0b9ef4e.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, twelve ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd, Rows, Hard, Seed) and the November PDF.
Each of the twelve packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
eleven the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/guard`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Cut.olean" Cut.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Score.olean" Score.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_guard.py
python3 -I -B -W error check_scores.py
python3 -I -B -W error check_windows.py
~~~



## Formal and exact checks

The two Lean files use Std. All 34 theorem declarations
compile with warnings fatal. [Audit.lean](Audit.lean) prints
the assumptions of each and [axioms419.txt](axioms419.txt)
records only `propext` and `Quot.sound` or a subset.
There are no placeholders, extra axioms or native decision
shortcuts. The proofs cover finite masked-gradient algebra
and ordered score polynomials with their bounds and scaling.
See [sources](sources.md) for the exact interfaces. The analytic
comparisons, real Gaussian inequalities, support arguments
and applications to the pinned kernel are written proofs.

[exact.json](exact.json) is the joint record. Each compact
single-script output is checked byte for byte. No test uses
floating point to certify an inequality.

* `check_guard.py` computes all 28 odd period classes by
  both parity and image rank. It checks 688128 scaled
  curls of (1) on side eight, the centered quotient and
  ordered sign identities and all 16 two-cell masks.
  These small lattices test identities only.
* `check_scores.py` uses a separate two-crossing quaternion
  fixture with angle $2t$, $t'=t$, real unit $\lambda$ and
  precision entries $2,-1/2,3/2$. This represents a
  separated high-chord diagnostic. The precision and angle
  do not stand for the selected marginal and (2).
  Exact series through orders six in scaled direction and
  $t$, retaining $1/S$ symbolically, give scaled limits
  $-5/2,75/4,-1875/8$. The script checks the second-order
  correction and an independent finite-angle calculation.
* `check_windows.py` checks a rational Gram with genuine
  principal cuts and crossing rows, noncommuting inverse
  order, mean residual, Schur complement and repeated
  endpoint determinant. It tests the divergence and
  complex covariance cancellations by polynomial Wick
  recursion. A degree-six test with off-diagonal covariance
  gives a nonzero correction and a fourth-order remainder
  as in (13). A moving odd end spoils the naive parity
  cancellation. This is a finite diagnostic of the method,
  without fitting the original propagator.

## Adversarial review

Three separate same-family Codex agents reviewed portions
outside their own code. This was a source-level review of
the draft before packaging.

* The incidence author reviewed the mixed density, signs,
  score script, ordinary activity, the other Lean file and
  the disconnected sharpness test. The text now distinguishes
  the marginal of the selected face from the enlarged one,
  explicitly limits the small-score assertion to no holds
  and distinguishes the two wave disks.
* The score-polynomial author reviewed the circulation
  proof and the actual optional example. The jump argument
  records the limits independently of startup behavior
  at equality.
* The quaternion fixture author reviewed the affine guards,
  ratios and two-slot calculation. The result now explicitly
  uses a zero-trial-wave unmarked principal with both ends
  left open. A contraction send would require a receiver.
  The individual absolute decoration or common-list estimate
  remains a hypothesis.

The reviews found no remaining substantive objection within
those scopes. They do not verify all upstream hypotheses.
No previous packet is edited or used as evidence of a
physical lower bound.
