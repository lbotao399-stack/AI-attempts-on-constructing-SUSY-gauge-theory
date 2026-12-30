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

Branch `issue1655/odd-terminal-centered-pair-budget` starts directly at
`2132234d97c878a75827fbc268fe8642d228f42d`, tree
`967f700802ecee881992ac170871f40dbf43e6eb`. All additions are inside
`n1/research/overlap_formal_center_sector_20261230/odd_terminal_centered_pair_budget/`.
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
python3 -I -B replay.py --sources /workspace/terminal /tmp/flatdon /tmp/pfsource.zip /tmp/lowsource.zip /tmp/possource.zip /workspace/scratch/issue1655-flat-dc826d33-git.zip /tmp/topsource.zip /tmp/windsource.zip /workspace/scratch/issue1655-marked-multiscale-7175e2ad.zip /workspace/scratch/issue1655-resonant-reference-1832ef3d.zip /workspace/scratch/issue1655-odd-sector-reference-3cae68a7.zip /workspace/scratch/issue1655-odd-branch-open-rows-36f5c076.zip /workspace/scratch/issue1655-odd-hard-group-payment-b96b53cc.zip /workspace/scratch/issue1655-odd-seed-free-e0b9ef4e.zip /workspace/scratch/issue1655-odd-unmarked-guard-3700069e.zip /workspace/scratch/issue1655-odd-occupied-pairs-b6c7d985.zip /workspace/scratch/issue1655-odd-additive-reset-7f1a515b.zip /workspace/scratch/issue1655-odd-inherited-comparison-3e32ac54.zip /tmp/w4-november.pdf
~~~

The short command checks all the formal and symbolic work.
The second also checks the source receipts. Its full output is
[replay419.log](replay419.log). The arguments are, in order, a Git
repository with the main and historical objects including #1639,
the donor repository, sixteen ZIPs (Pfaffian, low_list, positive_words,
Flat Git ZIP, Topology, Winding, Marked, Resonant, Odd, Rows, Hard, Seed, Guard, Pairs, Additive, Inherited) and the November PDF.
Each of the sixteen packets is checked by SHA-256 against
[pins.json](pins.json). Use the incremental **Flat Git ZIP** with
SHA-256 `1490b11ab9787935c7fb95996417eebc01fedce717891a47aa160909779250e2`.
Its bundle supplies bytes checked against handoff.json. For the other
fifteen the bundled blobs are also checked directly against the ZIP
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
commits in place of `/workspace/terminal`. Its output was identical.

The component commands run by the short replay are equivalent to

~~~sh
export LEAN_PATH=$(mktemp -d)
lean -DwarningAsError=true -o "$LEAN_PATH/Tree.olean" Tree.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Noise.olean" Noise.lean
lean -DwarningAsError=true -o "$LEAN_PATH/Budget.olean" Budget.lean
lean -DwarningAsError=true Audit.lean
python3 -I -B -W error check_tree.py
python3 -I -B -W error check_noise.py
python3 -I -B -W error check_terminal.py
~~~

## Finite statements and limits of formalization

All 40 theorems compile with warnings fatal. The complete
`#print axioms` output is in [axioms419.txt](axioms419.txt).
One uses `propext` alone, 36 use `propext` and `Quot.sound`,
and three use those and `Classical.choice`. There are no
new axioms, proof placeholders or native decisions.

* [Tree](Tree.lean) has 21 theorems. It proves the signed
  final-axis word rule, neighbor incidence, the four
  successive bounded sums starting with a delta and
  the exact cubic count, including its endpoint lower bound.
* [Noise](Noise.lean) has eight. It proves the quaternion
  adjoint trace, tilted comparison, mean and discrepancy
  algebra after clearing denominators. Spherical integration
  by parts, Haar symmetry and the real exponential inequality
  are analytic arguments of loss §3.
* [Budget](Budget.lean) has eleven. It proves last-axis
  incidence at most two, the scalar squared triangle and
  order factors, and the cleared implication giving (6)
  from the variance and edge bounds. It proves the slot
  recursion and depth-independent bounds at arbitrary
  finite lists for both versions of (15). In `joint_depths`
  the slot weight is the smaller $h'$. `d` there is the
  arithmetic denominator of a raw weight times an edge,
  unrelated to physical side. These statements use integer
  units. For a common slot scaling $S$, scale $g,m,h$ by
  $S$, and a raw weight of degree $l$ by $S^{-l}$,
  with edge weights scaled by $S^2$ before clearing
  remaining denominators. The edge times the child
  polynomial then has the required single power of $S$.
  For any finite depth one may clear finitely many rational
  inputs and majorants together. The direct real argument
  uses the same additions, products and order in (15).

Lean does not verify measure disintegration, Wick or
analytic continuation, the Fourier estimates, the
original shifted history or the RG hypotheses. The
link between these results and the written arguments
is described in [sources](sources.md).

## Exact diagnostics

The scripts emit canonical JSON matched against
[exact.json](exact.json) with warnings fatal.

* [Tree tests](check_tree.py) cover 52 odd box sizes,
  192 longer prefixes and all 216 internal adjacencies
  on a centered side-three cell. Two hard raw tree
  fixtures, each with two seam placements, test exact
  plateau clipping and undoing the tree gauge. For
  1944 samples and both a chosen comparison vector
  and the restricted barycenter the incidence bound
  holds. Dropping AP signs changes the energy on both
  wrap fixtures. No law of repaired outputs is simulated.
* [Noise tests](check_noise.py) check 121 series
  coefficients of the radial relation, quaternion
  orthogonality and the tilted mean, all paired-step
  index sets through depth 42 and both signed minimal
  cofactors with three higher-nullity fixtures. The latter
  use the paired local signs from A/words. They check
  consistency with the derivative and nonvanishing of
  higher terms, without independently deriving the
  microscopic Berezin signs.
* [Terminal tests](check_terminal.py) verify exact
  regular pseudoinverses, both mismatch types, displaced
  graph covariance and a failure of substituting the
  tilted projection at birth. Ten signed pairing examples,
  including a repeated word with zero moment and nonzero
  cumulant, compare partition inversion to integrals of
  tree-path minima. There are 108 distinct graph keys
  including parallel edges. Also tested are 50,625
  displacement pairs for the ordered swap count.
  These finite checks establish no asymptotic constants.

## Adversarial technical review

Three separate same-family Codex agents reviewed the
mathematical arguments. They also contributed bounded
finite components, so this is internal AI review. Each
review below was of a separately authored argument.

1. The reviewer contributing Tree.lean checked the
   raw versus repaired tree distinction against N/A,
   chronological sampling, edge orientation, incidence,
   noise tilt, product indices and cofactor signs. A
   separate pass checked physical (19)–(23) against
   Seed and F. This prompted the explicit uniform
   scalar requirement before using rates.
2. The reviewer contributing Noise.lean checked (9)–(12)
   against A/bands and Odd/bands, the mixed swap charge,
   Y block, Gram and absolute sums. A follow-up checked
   the right parametrix (12a)–(12b) and removal of the
   cover-radius loss at (13a). The labelwise assumption
   and the original $h>G$ margin are explicit.
3. The reviewer contributing check_tree.py checked
   support containment, shell count, signed tree
   extraction, factorials, prices and the fixed-fit
   window. A follow-up checked the weighted supremum,
   slot multiplicity, sharper criterion and Budget.lean.
   The text distinguishes two sufficient tests at (16).

No unresolved error was reported within these scopes.
These reviews do not certify existence of the required
calibration, full representation or any physical limit.
