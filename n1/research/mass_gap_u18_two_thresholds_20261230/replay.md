# Reproduction and trust boundary

**Draft status, 31 December 2026 UTC.** The source checks and
finite calculations cover 497 selected-sector modules and
2,062 requested local reports. The 1,671 modules needed for the
compact application compiled with Lean 4.19.0 at `--trust=0`
in an incremental build with source and transitive dependency
checks. The complete verification below is pending.

The standalone `LatticeDag.Freeze` check in the reduced environment
gave **120 differing fingerprints among 130 entries**. For example,
`BoundsSplit.Grid` produced `15164852965348337235` instead of
`2940162502921039998`. The same reduced imports reproduced this
difference without grouping. Expanding the Mathlib imports changed
the implicit module and additive-group instances for `LatticeGap.Raw`
and changed the fingerprint again. No frozen value was replaced.
This check is separate from the application import closure and is
required by `verify.py --fresh`. The ungrouped build with the
original whole-Mathlib imports is the reference check.

For diagnosis, with that standalone check set aside, the reader
rebuilt the contract apart with identical object bytes and produced
2,253 individual and 9,895 aggregate reports with only the three
permitted axioms. The charge traversal covered 65,486 constants,
including the Lorentz shears and the single closed kernel, without
using a gap theorem. The earlier revisions `ec01833f5` and `de86b6190`
passed empty-kernel replay under this reduced diagnostic, including
the conditional claim, with 104,865 and 104,894 constants and
1,909 and 1,921 individual reports, respectively.
These observations do not count as a passing verifier run.

In the first diagnostic of the grouped prescription, the reader
defined its dependency check without invoking it. The corrected
traversal passed separately on the same objects, with 44,453 input
constants and 101,796 proof constants. The source check now compares
declared and invoked checks. At runtime the driver requires every
named traversal to report exactly once. The corrected grouped replay
also passed on `69c5ebeee`, with 105,107 constants and 1,984
individual reports. The additional jet and
mixed-square traversals passed individually. The latter covered
45,172 selected input constants and 72,200 constants for the square
itself, with neither the independent square nor the gap in this
derivation. The reflected panel traversal also passed separately,
covering 45,328 selected inputs and 41,626 constants in the
finite scalar. No point function or reconstructed field is an
input to this scalar.

For the stress application, the separate traversal passed with
45,382 selected input constants, 41,691 in the lattice expression
and 59,129 in the argument recovering the three laws. It checked
that the forward proof does not call the converse or its
normalization result. Full kernel replay for this revision is
pending.

An earlier compiled reader exhausted the stack during
the reverse dependency traversal. The current search records a
vertex when it is enqueued and runs separately from the loader.
An earlier direct proof also used a bundled result that mentioned a
second running argument. The common selection result is now factored
out, and the reader rejects the old wrapper on the direct route.

## Pinned inputs

Run in this directory with full Git history, Python 3.9 or later
and Lean 4.19.0. [verify.py](verify.py) reads Git blobs into private
staging directories. It checks the tree or blob IDs of the inputs,
including the following commits.

| Source | Commit |
|---|---|
| GoT, its replay kernel and native H1 lock | `3eff9b49f71c7342e4506a3a77fe5f5326bd45fb` |
| Early statement and decomposition for the historical review | `5e0a80ac9646c4de27b73fde7bcdbe25926dc53e` and `3b4b143103c9c123521f2939e79d91f960b9a9ae` |
| Native circle endpoint and its source manifest | `87ad622d2ea42bf9364c64fb61274cfc7c801cbb` |
| Positive mass and finite words | `9a6fbae9b207f9d4c0c0db2e30a10c344a724fb5` |
| Active lattice decomposition, reconstruction, open leaves and registry | `054078e2c41532315882e23cc7970c1adfa3d2df` |
| Comparison with the free criterion in #2105 and #2108 | `c1f4aedb6ec6b669fe2daf58684cc4cb98cbdb0d` |
| All-weight rank proof in #2121, adopted by #2126 | `b3649010169620f46e24fd8449670f902ea6cc95` |
| Finite charge calibration and stress contrast, #2302 | `45f55bfccafff3ef7bada9b9412e876b29fdabe8` |
| Scalar averaging input, #2102 | `8a888ab19218a5b403edfe86024dfbc5860cbc37` |
| Lattice symmetry data and current uniqueness, #2334 | `69741617af3ad3a14c29454b15122bd1d0c7cca6` |
| Slope selection and its lattice endpoints, #2368 | `d82facbfa5eec80d161e8c663fdbabb0d06d2254` |
| Mixed action and rotation weights, #2414 | `b2804609ed02cdde364dfff973abe5a04d256f14` |

The staging code compares the GoT Lean files, verifier and compiler
inputs across the two builds. It checks the original
[carrier, registry and terminal hashes](../mass_gap_u18_actual_selected_E4_application_dec29/PEER_REVIEW.md)
and the native conclusion. The historical source lock and the
additional E4 closure have overlapping modules. Every such overlap
must agree byte for byte. Further imports are listed in the script
and in [registry.txt](registry.txt), [commutant.txt](commutant.txt)
and [purity.txt](purity.txt). Header changes limited to the relevant
projection and shell dependencies are explicit in the staging code.
The comparison with Guo Shaoyang's `RnkClaim.lean` checks its blob,
the statement and decomposition trees and the text of the proposition
`FreeIndependent`. The proof in #2105 is not an import.
The rank application uses the 33 files in the dependency closure
of `PhysicalSector.FreeRank` in #2121 and eight additional `MassLift`
files. The statement and DAG tree IDs are checked again at that pin.

The additional charge branch imports 38 modules and compares 226
shared suppliers. The allowed `FieldNodes` difference is checked
after removing the comments. The slope branch takes 50 modules
with their published hashes, three scalar inputs and ten identical
shared direct suppliers. It uses `SlopeSelection.lattice_limits`
and `SlopeSelection.endpoints` directly.

## Commands

The source check runs the finite calculations, including the current,
charge domain, projected comparison, zero-list, ordinary-contact,
quartic, grouped-derivative, classical jet and rational-window tests. It does not compile Lean.

```sh
python3 -I -B -W error check_review.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --sources-only --compact
```

For the Lean checks, use the pinned packages in
[the formal project](../mass_gap_formal_20261227/). The verifier
expects them in its `.lake/packages` directory. Use the pinned
manifest and an intact build of its libraries. To reproduce the ungrouped
check with separate object output, run the following here.

```sh
(cd ../mass_gap_formal_20261227 && lake build +Mathlib:olean)
python3 -I -B -W error -u verify.py --fresh --shared-reports --compiled-reader \
    --jobs 4 --out /tmp/sector-full
```

The compact variant uses fewer library objects. It remains useful
for checking individual changes, subject to the fingerprint issue above.

```sh
here=$PWD
mods=$(python3 -I -B -c 'import runpy
m = runpy.run_path("compact.py")
print(" ".join(sorted(m["DIRECT"].union(*m["LOCAL"].values()))))')
(cd ../mass_gap_formal_20261227 && lake build $(cat "$here/mathlib.txt") $mods)
python3 -I -B -W error -u verify.py --fresh --compact --jobs 4 --out /tmp/sector-compact
python3 -I -B -W error -u verify.py --replay-only /tmp/sector-compact --compact --jobs 4
```

Use an initially absent output directory for each build. The `--objects` option can reuse a trusted standard GoT
build only in the ungrouped version. Scripts check the staged sources
for `--replay-only`, but objects used for elaboration should be from
a trusted build. A clean `--fresh` run avoids this reliance.

Two optional switches can accompany either build or replay. For example,

```sh
python3 -I -B -W error -u verify.py --compact --shared-reports --compiled-reader \
    --replay-only /tmp/sector-compact
```

* `--shared-reports` traverses the dependencies specified in Lean
  4.19.0's `Lean/Util/CollectAxioms.lean`. Starting from each axiom
  in the union it follows reverse edges to find all requests reaching
  it, including through cycles. The output includes an axiom list for
  each requested name. A pilot compared the resulting sets with Lean's
  `#print axioms` for twelve core names and four application results.
  All sixteen agreed across five different sets. Omitting this switch
  uses literal commands for the individual pass.
* `--compiled-reader` uses the pinned Linux `lean` and `leanc` to
  compile the reader itself, including the replay driver. It provides a
  stack limit of at least 256 MiB for this process. The usual 8 MiB
  failed during a trial load. Omitting this switch uses `lean --run`.
  In both cases the kernel checks the proof terms, and the same
  rejection of native proof shortcuts applies.

## What the compact build changes

[compact.py](compact.py) retains every new module separately and
groups older modules by [groups.txt](groups.txt). It validates the
partition, preserves intra-group order, wraps each member in a section
and checks the redirected import graph. Whole-Mathlib imports use
[the submodule manifest](mathlib.txt). `compact.LOCAL` adds parity
for the sign of an SL₂ matrix in `GoT.Defs`, characteristic
polynomials for `MatrixFlow`, finite dimensionality of multilinear
maps for `LatticeDag.Compact` and `LatticeDag.SectorNodes`, countable
derivation for `SectorNodes`, homogeneous polynomials for `Ring.Frame`,
finite intervals for functions in `Ring.FreeModel`, continuity of polynomial evaluation
for `WardLib.Sl2Highest` and `WardLib.PolyFin`, polynomial extensionality
for `WardLib.PolyFin`, Hilbert module simplifications for
`GoT.Lib.Point`, `GoT.Proof.TransferSupport`, `GoT.Proof.StaticField`
and `GoT.Proof.VacuumValue`, and differentiation under an interval
integral for the last two. The script checks each step to the original
blanket import before narrowing it.
`compact.DIRECT` tracks additional direct Mathlib imports, including
the three-lines theorem on the slope-selection branch.
The spectral-measure proof needs the C*-algebra continuous linear
map instance. The sum of module elements for the current flux proof
has its own import. Separate groups keep unrelated local field,
boundary, OPE and free-field notation and instances out of scope.
The blanket tactic import is narrowed. The Schwartz kernel groups
keep the extra normed-group instance in `Jets` out of `Compact`,
and the measurable-space instance in `Points` out of `Pair`.
These are separate import paths in the source. There is no
additional grouped heartbeat setting.
`compact.SYNTH_SIZE` allows an instance of size
up to 256 in the `XuGap.RadialDirection` section. The trace for
`ballVolume_ae` shows that the volume instance of `NoAtoms` has size
148 in this environment, above the default of 128. The section for
`GoT.Proof.StaticField` also gives the simplifier the existing Mathlib
lemma `inner_smul_left` locally. In the restricted imports the final
`simp [mul_comm]` in `even_scalar` applied the rule on the right but
missed the conjugation on the left after rewriting the field adjoint.
The section closes before the next member. For the single declaration
`GoT.WardLib.FieldsForm.bl_growth`, the instance projection
`SMulZeroClass.toSMul` receives local priority 2000 so that Lean
can infer both arguments of `norm_smul_le` on operators.
In `Recon.Proof.WedgeKernelsBase` the compact version obtains
the same unit-integral Schwartz function from the already imported
`kernels_of_nodes` proof. The repeated norm elaboration of the
original witness timed out in this environment. The transformation
checks the digest of exactly the replaced proof fragment. The
ungrouped version retains the original fragment. The source and
dependency checks precede grouping.
Grouping increases the set of declarations in scope and narrowing
can decrease it. Successful replay here would certify this build.
Reproduction in the original ungrouped environments is a separate test.

Qualified historical `#print axioms` commands are collected for a
single traversal of their dependency union. The verifier checks
each requested root exists and rejects any axiom outside the core
allowlist. The new application reports and the statement and map
checks have an additional individual pass. The bounded list of
permitted axioms is `propext`, `Classical.choice` and `Quot.sound`.

## Exact proposition and replay

The final check rebuilds [Contract.lean](SectorGap/Contract.lean)
apart and compares the object bytes. It uses the unmodified loader,
dependency traversal and replay kernel of the pinned GoT verifier
with [a different main routine](ReplayTail.lean.in). The raw theorem
must originate in `SectorGap.Application` with type literally
`SectorGap.Claim` from `SectorGap.Contract`. The latter is the local
conditional definition. A dependency check requires the original
selected applications, the construction of their inputs and the new
anomaly and interaction arguments. It excludes shortcuts through the
previous final theorems or the stronger running hypothesis.

Among the additional traversals, three inspect the main inputs. The first requires the
actual A and P correlation functions, test derivatives, finite
cover, calibration, interpolation and scalar minor inequalities in
`Fit.Paired`. It excludes a coefficient solver, simultaneous
feasibility, the reconstructed reading, the choice of
theory, point kernels and named continuum expansion and limit
predicates. The second checks that `Blueprint` uses the paired test
and excludes the three transfer predicates. The third requires the
vacuum moment test in the proof and checks that the test uses the
vacuum and has no quantification over local word states through
`Theory.localVectors`. The proof traversal
requires the interpolation, maximum determinant and Helly arguments
that supply them.

The other traversals check the current, moment, zero-list,
calibrated and projected alternatives, the charge product domains,
and the use of the actual coefficient correction in the ordered
programme. For the grouped option the traversal requires axial
cancellation, the graded deletion recursion, the site and polynomial
identities, the coefficient estimate and the centered comparison.
Its input must avoid the residual contact or full contact assumption.
For the jet route, check the actual commutator, the classical
evaluation, the finite projection, the three raw symmetries, the
coefficient bound and the unchanged plus insertion. The input must
avoid the grouped support assumption. The independently replayed
results include the strict minimum, the low-word comparisons and
the magnetic pair and test identities.
The rational-pair application must include the direct
ratio derivative, sign transfer, slope selection and actual registry.
Its family input may not mention the energy or its limiting estimates.
The proof must avoid both the old growth supplier and the finite
current calibration. The alternative panel proof must use the
calibration and the converse sign argument.

The check reads objects as data, rejects unsafe, partial and native
proof shortcuts, starts from an empty kernel environment and checks
the literal prerequisites followed by the entire closure of the
application and the named additional results. It compares the accepted
constant information with that read. No claim about the consistency
or physical availability of the assumptions follows from replay.
