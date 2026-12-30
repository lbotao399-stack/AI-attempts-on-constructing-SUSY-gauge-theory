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

Branch `issue1655/odd-seed-free-marked-recurrence` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_seed_free_marked_recurrence/`.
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
python3 -I -B replay.py --sources /workspace/seed /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /workspace/scratch/issue1655-odd-branch-open-rows-36f5c076.zip /workspace/scratch/issue1655-odd-hard-group-payment-b96b53cc.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, eleven ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd, Rows, Hard) and the November PDF.
Each of the eleven packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
ten the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/seed`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Recurrence.olean" Recurrence.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Contacts.olean" Contacts.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_transfer.py
python3 -I -B -W error check_contacts.py
python3 -I -B -W error check_restore.py
~~~


## Formal and exact checks

* [Recurrence.lean](Recurrence.lean) has 14 theorems. It uses
  common denominators for state entries and step-wise
  denominators for the prices. The step inequality,
  radius shrink and original nonlinear price are hypotheses.
  The triangular bound, barrier and summable prefix are
  deductions. The fresh scalar is bounded in the analytic text.
* [Contacts.lean](Contacts.lean) has 16 theorems on charge
  filters, cost selection and summation, and signed integer
  probe jets. It treats the probe price separately.
  [Audit.lean](Audit.lean) prints all 30 declarations.
  [axioms419.txt](axioms419.txt) uses only propext, Quot.sound
  and Classical.choice or subsets. Replay checks the output
  byte for byte, as well as the list of theorem names and
  a source exclusion scan. No new axiom or incomplete proof.
* [check_transfer.py](check_transfer.py) tests all six affine
  curls including an amplitude derivative and root shift,
  the zero-alias powers, fourth-power centered box moments
  in each residue for sides 3, 9 and 27, 2800 finite
  linear inequalities, 512 barrier steps and a varying
  scale product. It tests the algebra of the zero-frequency
  calculation without deriving the interacting kernel.
* [check_contacts.py](check_contacts.py) compares direct
  Berezin Pfaffian minors with a separate CAR calculation
  modulo the square of the formal mass. It uses 2048 masks
  per block, two source orders and nullities 0, 2, 2, 4, 6.
  Local Pf(C) is minus one and the check divides by this
  orientation factor. The full even-site torus has Pf(C)
  one. The test retains nonzero higher saturation. It
  detects frozen equation and frozen self-subtraction
  errors and checks seven nonzero saturated and fifteen
  zero over-capacity readings. The paired blocks are
  algebraic fixtures with no assertion of Wilson realization.
* [check_restore.py](check_restore.py) checks the signed
  covariance expansion, 3136 even-charge cases, exact power
  counting and the $2a^5$ diagonal trace with a non-coordinate
  tight frame in each chirality. [exact.json](exact.json)
  records the tested outputs. Finite checks do not certify
  the analytic estimates.

## Review record

Three separate same-family agents were asked for read-only
adversarial reviews of technical parts they did not author.
These were pre-commit reviews of the working arguments, not
votes on the final SHA. They also contributed to the finite
checks in separate files as indicated below.

* **locate** reviewed linear (1)–(2) and the separate
  Recurrence.lean. Conditional pass. The review required
  naming the path reads before the companion split, using
  the normalized marginal on the exact leading test and
  removing the actual neutral scalar value. It also caught
  a transient wrong ZIP filename in the receipt. All are
  reflected above. This agent contributed Contacts.lean.
* **operator** reviewed linear and connected, the charge
  bookkeeping and Contacts.lean. Conditional pass. The
  review clarified the fourth differential in the scalar
  remainder, the exclusion of failed masks from the small
  hit, the additional vertex in the rooted bound and the
  per-coordinate profile condition. This agent contributed
  Recurrence.lean.
* **diagnostics** reviewed the physical and restoration
  arguments (10)–(23) including the scalar identification,
  variance and sharp site lower bound, and checked
  Contacts.lean. Conditional pass. The review prompted the
  explicit centered-single phase conversion and the
  kernel-line wording. This agent contributed check_contacts.py.

The coordinating agent wrote the analytic packet, the other
symbolic tests and replay, checked the finite inputs and
reviewed the analytic conditions against the named primary
and sibling sources. The reviews leave the hypotheses listed
in README in force. No independent verification of the full
interacting branch estimates, mass normalization or common
parameter selection is claimed.
