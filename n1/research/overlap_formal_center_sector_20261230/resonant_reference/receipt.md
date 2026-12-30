# Reproduction and scope

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
task `overlap-formal-center-sector-20261230`, route
`adjoint_overlap`, D11/A09, independent of the maintainer's
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).
Human operator Renko6626. OpenAI Codex, GPT-6 family,
30 December 2026 UTC. The delegated request specified GPT-6.3-Astra.
A finer deployment identifier is not independently visible. The
reviewers below are other same-family Codex agents. Their technical
reviews carry no outside endorsement or status decision.

## Isolation

Local branch `issue1655/resonant-reference`, parent
`2132234d97c878a75827fbc268fe8642d228f42d`, input tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All new files are in
`n1/research/overlap_formal_center_sector_20261230/resonant_reference/`.
The delivery ZIP records the result commit, repository tree, lane
tree, blob identifiers and incremental bundle hash in revision.json
outside the commit. No prior lane, shared formal or paper path,
score, ledger or ownership change. The manuscript and upstream
checkouts remain separate. No publication or remote write.

## Offline replay

From this folder use the standalone Linux Lean 4.19.0 distribution
at `6caaee842e9495688c1567e78c0e68dbb96942aa` with Std and
Python 3.12.14 with SymPy 1.14.0. No Lake resolution is required.
The donor has its own Lean 4.32.0 and Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`. The optional source
audit verifies this manifest without importing the donor.

~~~sh
export PATH=/tmp/lean-4.19.0-linux/bin:$PATH
python3 -I -B replay.py
python3 -I -B replay.py --sources /workspace/resonant /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /tmp/w4-november.pdf
~~~

The short command runs every theorem and exact test. The optional
long command produced [replay419.log](replay419.log). Replace
arguments in order by a Git object store with the main and historical
pins including #1639, donor Git store, seven ZIPs (Pfaffian, low_list,
positive_words, Flat incremental Git ZIP, Topology, Winding, Marked)
and the November PDF. [pins.json](pins.json) includes all expected
hashes. The Flat **Git ZIP** has SHA-256
`1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies file bytes checked against handoff.json.
For the other six packets each prescribed file is also checked
directly against the ZIP entry. Each verified incremental bundle
is read into a temporary bare repository with only the specified
base made reachable initially. All seven resulting commits must
have that exact parent. The script checks trees, blobs, the #907
input map and manuscript blob and SHA-256.

The earlier `low_rank_pressure` coordinating replay had a
compatibility caveat for optional source checking in a shallow
scratch repository. The pins were independently verified. Here
the scratch repository explicitly sets its own shallow boundary
and branch at the known prerequisite. The same replay was run
against a separate shallow object store with the six required
main-project pins, substituting `/tmp/marked-prereq-JSzdFU`
as the first path. This does not modify any prior packet.

The component invocations corresponding to the short command are

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Schur.olean" Schur.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Difference.olean" Difference.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_sheets.py
python3 -I -B -W error check_bare.py
python3 -I -B -W error check_difference.py
~~~

## Verified boundaries

* [Schur.lean](Schur.lean) verifies the triangular reduction,
  kernel, solves and inverse equivalence, the paired determinant
  and both Gram identities in additive spaces with a scalar
  coordinate interface. For (4) instantiate the domain by
  $Z_-\oplus R$, the codomain by $Z_+\oplus R$, take the actual
  two-sided inverse of $B_{RR}$ and supply the four spin
  intertwining relations and a compatible output frame to
  `Resonant.Block.resonant_pair`. Its result identifies the
  determinant with the first column's squared norm, including
  the zero case. It requires the frame data and an actual
  complementary pivot. The analytic proof of their availability,
  wedge normalization and full determinant factorization are in
  [block](block.md).
* [Difference.lean](Difference.lean) proves integer identities
  after clearing denominators. `Resonant.Difference.unique_inverse`
  handles arbitrary finite AP strings with the doubled forward
  equation and the endpoint condition. `ordered_pair` takes
  the two prefix sums as hypotheses. `missing_cost` uses a
  permutation, independence of the coefficient in omitted variables
  and a supplied bound on the remaining difference. `signal_difference`
  and `signal_margin` give the exact quartic factor and a triangle
  lower bound. Real and complex differentiation, dependence
  geometry, summability and Haar arguments are in [difference](difference.md).
* [Audit.lean](Audit.lean) checks all 43 plus 16 public named theorems.
  [The output](axioms419.txt) is verified byte for byte, including
  agreement with source enumeration. Dependencies are subsets of
  `propext`, `Quot.sound` and `Classical.choice`.
  No new axiom or proof placeholder is used.
* [check_sheets.py](check_sheets.py) checks all seven classes on
  side 96, corrected commutators, deck characters, real adjoint
  generators, Clifford signs and the full one-dimensional AP
  inverse. Four radius-three tents give the expected mixed
  determinant factor 4. Squaring gives a finite difference with
  factor 196 and zero multilinear Taylor coefficient. Interlacing
  axes or using a single axis kills the leading mixed signal.
  This check treats the leading model.
* [check_bare.py](check_bare.py) separately checks the two Wilson
  projector products and Schur subtraction with symbolic transverse
  vertices, rationally reduces (17) in both cases and checks the
  constants in the strip and geometric estimates in bare §§2–3.
  The analytic Fourier argument is in [bare](bare.md).
* [check_difference.py](check_difference.py) compares two evaluations
  of the cube sum on 496 assignments and includes a counterexample
  to omitting a distant decision read. It checks the relative
  error exponents of (14), with least gain $2/5$ in a power
  of $x$. The canonical outputs are in [exact.json](exact.json).

## Independent checks

The coordinating lane agent developed the separated-variation and
intermediate-level argument, wrote Difference.lean, the two tests
of Wilson and difference algebra, analysis and replay. The operator
agent supplied Schur.lean and the projected-column strengthening
in block §5. The diagnostics agent supplied the sheet
fixtures. Reviews separate from each contribution included these.

* The operator agent checked the conditional graph conjugation,
  factors in (11)–(16) and the bare Schur multiplier including
  the positive return term. This agent independently reran Lean
  on Difference.lean and the two corresponding Python checks.
  This agent also checked the direct inverse scale in block §5.
  The final writeup includes the $n^6\delta$ condition, the
  letter-weight margin and nonnegative fixed-link marginal.
* The locate agent reviewed the spectral calculation, recorded
  supports and Winding interfaces. The agent recompiled Schur.lean and checked the
  scope of its determinant and pivot conclusions. A separate pass checked
  [transfer](transfer.md) at the zero momentum Gram, the real
  matching ranges, strip and disk constants, period induction
  and marked hypotheses. The proof excludes the earlier gapped
  physical plus-map comparison throughout.
* The diagnostics agent reviewed the block and bare derivations,
  proposed the sharper two-axis estimates, checked the revised
  strip and cross-coefficient proof and replayed the exact sheet
  and bare checks. The basis convention in check_bare.py now
  specifies a unitary change in the minus space. A final review
  of README checked the source orientation and intervals. This
  agent also checked both projected-column bounds in block §5.

The next verification is to trace the actual unmarked labels and
negative decisions into (13), and the conditional gauge channels
into the fixed-link marginal in difference §3, for the selected
implementation. The [README](README.md) lists unproved analytic inputs. In
particular no fixtures certify a uniform component estimate or a
fixed-link marginal identity, and no conclusion about an arbitrary
prespecified common target is drawn from a maximum.
