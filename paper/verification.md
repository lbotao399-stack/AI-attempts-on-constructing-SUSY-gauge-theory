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
| Does Wilson reflection give a positive partition function? | [Both source proofs](qcd-reflection.md#what-the-two-kernels-checked) of the lower bound, with 1,506 theorem declarations across 78 modules | Strictness at exceptional mass $-4$ and the extension to bounded Borel coefficients use additional written arguments. |
| Do the fit and the two field identities use the same masses as the QCD target? | [4,265 frozen reference theorems and five deductions](qcd.md#the-frozen-reference) in both kernels | **Goal** enters as a hypothesis. No solution file is imported. |
| Does the November QCD calibration work? | [Twelve source results and five supplementary proofs](qcd.md#what-was-replayed) in both kernels | The convergence, separation and input errors are hypotheses. The one-flavor loss is identically zero. |

## The November analytic lemmas

A separate run of [the source checker](check_chiral_source.py)
with **--analysis** reads the entire
[Analysis directory](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis).
Only the fourteen original project modules and pinned packages
are on this run's import path. Each source is checked against its
Git object before compilation. No adjoint definition enters this run.

| Question | Original theorem | Input still required |
|---|---|---|
| Is the finite fit holomorphic? | [Posts.solve](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/Shooting.lean#L127) | The cost, reality and analyticity of the corrections in the enlarged box. |
| Does blocking propagate a lower point? | [barrier and hop](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/Ladder.lean) | A lower point on the first volume and the shifted comparison of the compensated integrals. |
| Can one coupling work for infinitely many periods? | [paid_points](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Vp929/Analysis/Pivot.lean#L73) | Both inequalities of (123.2) eventually in depth at each period. |

The 74 distinct public theorems have ordered list SHA-256
**4117b887fde4cde3b0162d13cdac3f2e3152eb4ca3187a2b63e20826f107ae93**.
Lean replayed 52,293 declarations from 1,723 modules.
The export contains 360,848,183 bytes with SHA-256
**6abac314d002dfb43c2f365584fad17d17156589b476915b109ed7584d0da978**.
The verified run of con-ron accepted all 50,999 records. The axioms
are **propext**, **Classical.choice** and **Quot.sound**.

This run and the [original finite calculation](chiral-source.md)
have separate root lists. Their totals include common library
dependencies. Neither run checks the entire chiral existence theorem.
The [larger tuning disk](tuning.md#how-large-is-the-holomorphic-disk)
and [exponential moment](selection.md) are additional proofs in the
adjoint project, counted below.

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
momenta on periods two, four and six. The [one-point condition](auxiliary-mass.md)
uses the written positivity proof for the integrated vacuum and the
[trace deficit](../formal/overlay/Paper/HoppingTrace.lean) on the
massless support. The massless physical theory is unchanged.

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
with explicit growth hypotheses.

For the [ten matrices at each matter site](readings.md),
**all_fields** proves the normalized identity after integrating
the unused variables. **projected_separation** tests whether the
matrices admit a sharp lift. **second_moment_diverges** excludes
a uniform square-integrability estimate for the normalized weight
when the inverse coupling also tends to infinity. None of these
tests establishes the limit of a fixed physical correlation.

For the [small singular values](low-modes.md#what-is-proved-in-lean),
**smooth_count** and **sharp_count** use the actual fine plaquettes,
seams and twelve spin-color components. The [trace bound](valence.md)
checks the inverse at nonzero mass and keeps the gluino vacuum massless.
The [integrated susceptibility](susceptibility.md#a-bound-at-every-period-from-three-on)
is at least $12/97$ for both cutoffs for $N\ge3$. The kernel also
checks the singular contribution and the lower bound using the inverse
at positive mass. The [longer walks](walk-bound.md), [summed mean-square
limit](valence.md#all-displacements-at-once) and limiting susceptibility
estimate use additional written arguments. The [moving-time proof](moving-times.md)
compares the inverses in mean square and uses groups of output slices.
Its logarithmic bound is a lower bound on the massless response.

The [real tuning proof](tuning.md) gives contraction by $1/3$ on the
closed box, given the one-step inequalities. [The comparison](../formal/overlay/Paper/Quarter.lean)
bounds the effect of changing the initial arrays with the same prescribed
coarse coupling. [Moving intervals](../formal/overlay/Paper/Window.lean)
allow the starting scale to vary in the average of the errors.
[Complex tuning](../formal/overlay/Paper/ComplexTuning.lean) gives
the contraction factor $1/800$ on the closed disk and the derivative
estimate on its interior. [Volume selection](../formal/overlay/Paper/VolumeSelection.lean)
uses a lower point and a disk upper bound. Neither the holomorphic
fit nor the selection proves the cutoff limit of the fields.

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
| Named steps, target tests, supplementary theorems, target definition | 8 + 15 + 902 + 1 = 926 |
| Declarations replayed from an empty Lean environment | 86,980 |
| Modules supplying those declarations, including Lean and Mathlib | 2,903 |
| Project modules among them | 465 |
| Export bytes | 859,070,005 |
| Records accepted by con-ron in verified mode | 85,249 |

Export SHA-256
**8a2b74f09df580f51beb6f6e721a0fd2896aaad5a44f96505ec7ddebadc57e00**.
The [receipt](../formal/receipt.json) records a separate hash of the
formal sources. Rebuilding the selected modules used the pinned
Mathlib cache and existing build products. Kernel replay starts empty.
The verification points for the complete construction remain zero.

Of the 465 project modules, 208 equal their November inputs byte for
byte, 13 modify the file at the original path and 10 adapt modules of
**YM.CF.Cubes** to the index proof. The remaining 234 have new
project paths. The replay prints the classification of each file
and the original path of each adaptation.

## Where does the November argument enter each step?

Of the 208 byte-identical files, **94** have a completely unchanged
tree of project imports. The other **114** load at least one change.
This is a property of the source tree. A theorem may use only a few
of the imported definitions.

The [comparison of compiled terms](ported-terms.md) finds 295
unchanged November declarations in Step 2. In other parts of the
argument even an unchanged expression can acquire a new meaning.
For example, [Joint.lean](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Joint.lean#L20-L25)
is unchanged. Its **turnX** applies **turn** at each site. The
[change to Slow.lean](../formal/edits/YM/CF/Lattice/Slow.lean.json)
replaces the defining action on a five-component vector by
[the trivial action](../formal/edits/YM/CF/Matter/Rep.lean.json)
on five auxiliary components. Hence **turnX** fixes the vector
at every site in the adjoint construction. Its
[Wilson pairing](../formal/edits/YM/CF/Matter/Pair.lean.json)
is independent of this vector. Reading the original theorem name
alone would miss the change.

The [step trace](check_inputs.py) starts with each theorem's
statement, then repeats the search with its proof included.
For either search it follows the types and bodies of referenced
project declarations and counts each source file once, including
the step file. The last column counts distinct project theorems
outside **Paper** referenced directly by a **Paper** declaration
in the second search. It excludes Lean and Mathlib.

| Step | Files reached from statement | Files including proof | Outside theorems |
|---|---:|---:|---:|
| [01](../formal/overlay/Paper/Step01.lean) | 1 | 1 | 0 |
| [02](../formal/overlay/Paper/Step02.lean) | 2 | 16 | 14 |
| [03](../formal/overlay/Paper/Step03.lean) | 11 | 48 | 37 |
| [04](../formal/overlay/Paper/Step04.lean) | 14 | 72 | 55 |
| [06](../formal/overlay/Paper/Step06.lean) | 42 | 47 | 33 |
| [07](../formal/overlay/Paper/Step07.lean) | 11 | 42 | 44 |
| [11](../formal/overlay/Paper/Step11.lean) | 29 | 73 | 46 |
| [24](../formal/overlay/Paper/Step24.lean) | 37 | 46 | 25 |

Step 2 reaches fourteen original files. Step 4 reaches 23 original
trees, four unchanged files loading changes, three edited files,
ten adaptations and 32 new files. The replay checks the actual
declarations in both cases.

## What can be compared at Step 14?

[Strict time ordering](../formal/overlay/Paper/Ordered.lean) makes
all sites distinct. The [site integral](../formal/overlay/Paper/Disjoint.lean)
allows any prefix and suffix of disjoint insertions, with no inverse of
the massless gluino matrix. Hence a nonzero term has total chirality
equal to the index at each gauge field. The [table of examples](ordered.md)
includes the exact zero of every odd product of bilinears on both
regulators. The [finite projection](../formal/overlay/Paper/IndexIntegral.lean)
works also on gauge fields with unpaired zero modes. The comparison
of normalized correlations in the allowed indices remains open.

For two opposite chiralities [the unequal-time estimate](time-separation.md)
is a written argument on the physical massless integral. The
[long-distance tail in lattice units](time-tail.md) uses the written
valence limit. The [finite test](check_time_separation.py) checks spin
traces, signed displacements, rational constants and 216 projections.
It does not certify the limits.

## The first unverified inputs

The [positivity file](../formal/overlay/YM/SU5/FiniteGaugeData/LocalLimit/Positivity.lean)
postulates **exactTop_missing**. It equates the bare density with a
finite auxiliary construction on every matrix insertion. [Two readings](finite-column.md)
give a written contradiction, even after arbitrary scalar multiplication.
The [surface bound](plane-deficit.md) rules out a uniform replacement
by scalar kernels that preserve all positive forms. The
[finite tests](check_finite_column.py) check 30 scalar and rank-one
examples, 128 spin traces and ten full time-chain inverses.
Neither the postulate nor its file occurs in the selected proofs. The header check parsed
16,801 project modules. The selected modules reach 1,397, including
imports from which no declaration is used.

For the flow build, six import patches replace the blanket Mathlib
import by its tactic and intermediate-value modules. They change
no proof text. The replay above gives no additional credit for a
partially built flow.

The files for Steps 08–10, 12 and 13 also avoid the positivity file.
Their individual import graphs contain 6,323 to 6,326 project modules.
Together they reach 6,328 files. Of these, 3,340 have original trees,
2,735 are unchanged but load changes, 178 are edited, ten are
adaptations, 30 retain imports alone and 35 are new.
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
python3 -I -B paper/check_imports.py "$work" --trace YM.CF.Lattice.Joint
python3 -I -B paper/check_november.py "$work"
python3 -I -B paper/check_closure.py "$work"
python3 -I -B paper/check_inputs.py "$work" --names
python3 -I -B paper/test_compile.py
python3 -I -B paper/check_time_separation.py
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
python3 -I -B paper/check_chiral_source.py "$work" "$exporter" "$checker" --compare
python3 -I -B paper/check_chiral_source.py "$work" "$exporter" "$checker" --analysis
```

The three QCD runs start in separate empty directories. Each checks
the frozen reference and submission manifests before reading imports.
They test the [mass fit](qcd.md), the [Wilson reflection and saturation
proofs](qcd-reflection.md) and the [deductions from the frozen
statement](qcd.md#the-frozen-reference), in that order.

```sh
git clone https://github.com/yang-mills-group/OpenAI-QCD-20261104 "$work/qcd"
git -C "$work/qcd" checkout --detach 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7
python3 -I -B paper/check_qcd.py "$work/qcd" "$work" "$exporter" "$checker"
python3 -I -B paper/check_qcd.py "$work/qcd" "$work" "$exporter" "$checker" --finite
python3 -I -B paper/check_qcd.py "$work/qcd" "$work" "$exporter" "$checker" --target
```

These checks leave the receipt untouched. Run the following only
when replacing the complete list of proved steps on this revision.
Omitting the step selection also attempts the five unverified ports.

```sh
python3 -I -B formal/receipt.py "$work" --steps 01 02 03 04 06 07 11 24
python3 -I -B paper/score.py --check
```
