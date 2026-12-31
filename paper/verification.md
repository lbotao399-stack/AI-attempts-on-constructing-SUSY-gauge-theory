# What has actually been checked?

[Steps and score](STATUS.md) · [Proof sources](SOURCE-MAP.md) · [November SU(5)](november.md#checking-the-november-release) · [November QCD](qcd.md)

The eight named proofs cover **01–04, 06, 07, 11 and 24**. The
[final proposition](../formal/overlay/Paper/Target.lean) has a checked
definition and fifteen tests. It has no proof. No theorem of existence
or convergence from a November manuscript is assumed by these eight
proofs.

## How to read the evidence

| Question | Check | Boundary |
|---|---|---|
| Are these the November files? | [Committed file digests and both import lists](check_release.py) | A matching archive alone establishes no theorem. |
| Does the original chiral proof work at finite volume? | [Separate build and replay](chiral-source.md#what-the-kernels-checked) of 2,659 theorems from 167 original modules | The normalized auxiliary statement selects a coefficient and times. The full construction and the identification of the manuscript's subtraction remain separate. |
| Which parts does the overlap proof use? | [Step 2 trace](check_november.py) through the types and bodies | All fourteen referenced November modules are byte-identical. The [two-link bound](regulator.md) is an additional calculation. |
| Can the missing positivity instance enter through an import? | [All project headers](check_imports.py) parsed with Lean | No selected file imports it, even indirectly. |
| What did the kernel check? | [Complete steps and axiom lists](../formal/receipt.json), then [replay](check_closure.py) from an empty kernel environment | Covers the named results, including the stated hypotheses of each lemma. |
| Can an independent kernel check the same proofs? | [Export and verified replay](check_export.py) with con-ron | Checks the exported mathematics. The agreement of the definitions with the physics needs a separate [reading](dictionary.md). |
| Does the November QCD calibration work? | [Twelve source results and five supplementary proofs](qcd.md#what-was-replayed) in both kernels | The convergence, separation and input errors are hypotheses. The one-flavor loss is identically zero. |

## The adjoint proof terms

The [root list](check_closure.py) fixes the eight step numbers
independently of the receipt. Each step contributes every theorem
listed for it in [claims.json](claims.json). The supplementary
theorems test specific parts of the argument. For example,
[the positive two-point function](chiral-weights.md) concerns two
specified **lattice** bilinears. It supplies no lower bound after
renormalization. [The interaction criterion](interaction.md) states
what a control of the short-distance limit would imply.

The [common plaquette bound](reviews/common-cap.md) illustrates the
distinction. Lean checks the polar estimate for the discarded gluino,
the straight path count and the local probability implication. The
derivation of the gauge Hessian and the geometry of the index proof
also use written arguments. For the [negative norm](reflection-test.md),
the kernel checks the radical bounds and the signed finite sum at
period four. The identification with the Pfaffian and the integration
over the intervening links are separate calculations.

For the [auxiliary vacuum](auxiliary.md), the two halves of the gauge
field have independent interior links. Their mixed matrix need not be
Hermitian. The [determinant proof](../formal/overlay/Paper/MixedDet.lean)
uses the two quaternionic pairings. [The gauge integral](../formal/overlay/Paper/EntryGauge.lean)
is strictly positive under the stated continuity, pairing and identity-field
hypotheses. The Wilson spin decomposition and the extraction of that
determinant from the exterior evolution are written calculations.
[Exact tests](check_auxiliary.py) check the ordered integral and selected
momenta on periods two, four and six.

For [every ordered gluino polynomial](occupied.md), the raw Fock
operator and the target Berezin integral agree at the initial Wilson
projection. The proof transports the seams and the color pairing,
fixes the sign at the reference projection and includes singular
massless backgrounds. The [phase cancellation](../formal/overlay/Paper/ChangeInitial.lean)
uses the slow paths and the size bound in the flow. The [sharp
cutoff](../formal/overlay/Paper/HardRoof.lean) and the [smooth cutoff](../formal/overlay/Paper/ConeWord.lean)
give separate integrated identities. Each keeps its own gauge weight.

For the [change of weight](gauge-weights.md), the replay includes
the exact fourth derivative in inverse curvature coordinates, the
polynomial remainder on SU(2) and the normalized change of measure
for every bounded measurable ordered polynomial. The
[probability bound](support.md) uses the full smooth law including
the gluino. The limiting test in **separating_test** depends on
the lattice size. **on_mesh** uses the November threshold function
with explicit growth hypotheses. These results give no convergence
of the normalized physical sources.

[Replay.lean](Replay.lean) reads the type and body of each selected
declaration, follows their constants recursively, includes the other
members of a mutual inductive definition and rejects unsafe or partial
declarations. It admits only **propext**, **Classical.choice** and
**Quot.sound**. Starting with an empty environment, Lean checks the
proofs again. The driver then compares every resulting type, universe
parameter list and body with the input, including private proofs.

The second run exports the same named results with their dependencies.
The driver checks the format, the presence and kind of every requested
body, the axiom names, the exact acceptance count in verified mode and
the export digest before and after checking. A single inductive export
record can generate several kernel declarations. The two totals below
therefore count different objects.

| Check on 31 December 2026 | Result |
|---|---:|
| Named steps, target tests, supplementary theorems, target definition | 8 + 15 + 569 + 1 = 593 |
| Declarations replayed from an empty Lean environment | 83,799 |
| Modules supplying those declarations, including Lean and Mathlib | 2,775 |
| Project modules among them | 420 |
| Export bytes | 814,888,559 |
| Records accepted by con-ron in verified mode | 82,086 |

Export SHA-256
**7a87f93705c6f19df023f333aabab1f76a5c87c9d098c9cb385ecef90780a29a**.
The [receipt](../formal/receipt.json) records a separate hash of the
formal sources. Rebuilding the selected modules used the pinned
Mathlib cache and existing build products. Kernel replay starts empty.
The verification points for the complete construction remain zero.

Of the 420 project modules, 205 equal their November inputs byte for
byte, 13 modify the file at the original path and 10 adapt modules of
**YM.CF.Cubes** to the index proof. The remaining 192 have new
project paths. The replay prints the classification of each file
and the original path of each adaptation.

## The first unverified inputs

The [positivity file](../formal/overlay/YM/SU5/FiniteGaugeData/LocalLimit/Positivity.lean)
postulates **exactTop_missing**. It installs an instance equating the
bare density with a finite auxiliary construction. Neither this file
nor this axiom occurs in the selected proofs. The header check parsed
16,759 project modules. The selected modules reach 1,351, including
imports from which no declaration is used.

For the flow build, six import patches replace the blanket Mathlib
import by its tactic and intermediate-value modules. They change
no proof text. The replay above gives no additional credit for a
partially built flow.

The files for Steps 08–10, 12 and 13 also avoid the positivity file.
Their individual import graphs contain 6,323 to 6,326 project modules.
That observation proves no flow estimate. Their
[bare density](../formal/overlay/Paper/Flow.lean) has a running hard
cutoff. After [matching the fermion integrals](occupied.md), the
gauge actions and the supports of their cutoffs still differ. A
comparison must track both vacuum constants after integration.
[Division at each fixed field fails](flat-modes.md). The
[exact quotient](gauge-weights.md#the-exact-comparison-after-integration)
retains both constants. Its limit for the physical fields is open.

The [Ward supplement](ward/README.md#reading-the-evidence) records a
separate Lean4Lean run at its own source revision. Its original report
has a different source digest. It does not certify the present tree.

## Reproduce the checks

Run from the repository root. Use a fresh working directory. The
[project pins](../formal/upstream.json) specify Lean 4.32.0 and the
upstream and Mathlib commits. The analysis below uses one worker.

```sh
work=$(mktemp -d)
export THREADS=1 LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
sh formal/setup.sh "$work"
export ELAN_HOME="$work/elan" PATH="$work/elan/bin:$PATH"
python3 -I -B paper/check_release.py "$work"
python3 -I -B paper/check_imports.py "$work"
python3 -I -B paper/check_november.py "$work"
python3 -I -B paper/check_closure.py "$work"
```

Use the [Lean 4.35.0 release](https://github.com/leanprover/lean4/releases/tag/v4.35.0)
for the second kernel. Set **checker** to the downloaded archive.
The driver accepts the Linux x86-64, Linux arm64 and macOS arm64
tar.zst archives by their pinned digests. It also accepts the
extracted macOS arm64 executable with SHA-256
**ea4213f72b8c124c1fe1802ae85a16fe60f6cdd73c3ede7bd38d07fdbab924b8**.
The export itself uses the same Lean 4.32.0 as the proofs.

```sh
exporter="$work/lean4export"
git clone https://github.com/leanprover/lean4export "$exporter"
git -C "$exporter" checkout --detach 4e7915201d3f9f04470d9eae002fa695f7cdc589
python3 -I -B paper/check_export.py "$work" "$exporter" "$checker"
python3 -I -B paper/check_chiral_source.py "$work" "$exporter" "$checker"
```

These checks leave the receipt untouched. Run the following only
when replacing the complete list of proved steps on this revision.
Omitting the step selection also attempts the five unverified ports.

```sh
python3 -I -B formal/receipt.py "$work" --steps 01 02 03 04 06 07 11 24
python3 -I -B paper/score.py --check
```
