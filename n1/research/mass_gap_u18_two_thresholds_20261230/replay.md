# Reproduction and trust boundary

**Draft status, 30 December 2026 UTC.** The compact source checks
and finite calculations cover 274 new Lean modules and
1,045 requested reports. The project build and the final empty-kernel
replay remain pending.
A source check, an individual module check and a replay of an
auxiliary subset are all insufficient to certify the main implication.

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

## Commands

The source check runs the signed four-point, collision, matrix
price, free-jet, signed plaquette moment, joint word and time-axis checks. It does
not compile Lean.

```sh
python3 -I -B -W error check_review.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --sources-only --compact
```

For the Lean checks, use the pinned packages in
[the formal project](../mass_gap_formal_20261227/). The verifier
expects them in its `.lake/packages` directory. Use the pinned
manifest and an intact build of its libraries. For a compact build
the following suffices once the packages are present.

```sh
here=$PWD
(cd ../mass_gap_formal_20261227 && lake build $(cat "$here/mathlib.txt") \
    Mathlib.Data.Fintype.Parity Mathlib.LinearAlgebra.Charpoly.Basic \
    Mathlib.LinearAlgebra.Multilinear.FiniteDimensional \
    Mathlib.Analysis.CStarAlgebra.Module.Constructions \
    Mathlib.Analysis.Calculus.ParametricIntervalIntegral \
    Mathlib.Topology.Algebra.MvPolynomial Mathlib.Algebra.MvPolynomial.Funext \
    Mathlib.Analysis.NormedSpace.Multilinear.Basic Mathlib.LinearAlgebra.Basis.VectorSpace \
    Mathlib.Topology.Baire.BaireMeasurable Mathlib.Analysis.Convex.Radon \
    Mathlib.Analysis.Normed.Module.Convex Mathlib.Data.Complex.FiniteDimensional)
python3 -I -B -W error -u verify.py --fresh --compact --jobs 4 --out /tmp/sector-compact
python3 -I -B -W error -u verify.py --replay-only /tmp/sector-compact --compact --jobs 4
```

For the separate ungrouped version, build `Mathlib` itself and run
`verify.py --fresh` with a different, initially absent output
directory. The `--objects` option can reuse a trusted standard GoT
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
`compact.DIRECT` also tracks the six direct Mathlib imports used by
the period and joint fit modules outside the shared manifest.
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
The theorem statements,
proof commands and input files are unchanged. The source and dependency
checks precede grouping.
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

Three additional traversals inspect inputs. The first requires the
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

The check reads objects as data, rejects unsafe, partial and native
proof shortcuts, starts from an empty kernel environment and checks
the literal prerequisites followed by the entire closure of the
application and the named additional results. It compares the accepted
constant information with that read. No claim about the consistency
or physical availability of the assumptions follows from replay.
