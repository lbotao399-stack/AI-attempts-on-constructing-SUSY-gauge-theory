# Replaying the local index result

Use a Git checkout with the indicated trees, the pinned
[Lean toolchain](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_formal_20261227/lean-toolchain)
and built libraries in
`../mass_gap_formal_20261227/.lake/packages`.
I used Lean 4.19.0, commit `6caaee842e94`, Python 3.12.14
and the revisions in the
[project manifest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_formal_20261227/lake-manifest.json).
Run the commands from this directory.

## Clean build

```bash
sha256sum -c SHA256SUMS
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --lattice --sources-only
build=$(mktemp -d)
python3 -I -B -W error -u verify.py --jobs 2 --out "$build/probe"
python3 -I -B -W error audit_build.py "$build/probe"
python3 -I -B -W error -u verify.py --jobs 2 --lattice --out "$build/graph"
python3 -I -B -W error audit_build.py "$build/graph"
```

Each build creates its own **new** output directory.
Omit `--out` for temporary storage. `--without-git`
omits Git tree comparisons in an archive while retaining
the source locks. It gives a weaker provenance check.
`--replay-only "$build/probe"` repeats the joint
inventory check and kernel replay on the retained files.
Use `--lattice --replay-only "$build/graph"` for the
other variant. The [arithmetic and geometry tests](tests.md)
are separate from Lean.

## Dependency checks

[`pins.py`](pins.py) hashes the entire one-probe set
of 66 Lean files, its input list and its verifier at
[`77716e569`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/README.md)
before using the input inventory. That inventory checks
its own inputs. Starting with `XuGap.TransportAll` we
keep exactly the reachable files. The default model
includes 236 input modules with 1,398 axiom queries
and 47 new modules with 237 queries. The 236 are a
subset of the 246 input and local modules of the
one-probe proof.

The graph build uses the
[actual statement module](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean)
and the [original DAG shim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/Shims/CommonFieldsInput.lean)
at `99e6d7ae6`. We check byte identity of the declaration
block in the two forms. In the graph build the shim has
exactly one import and no declarations. Its original 39
questions are asked in a separate client. This variant
has 237 input modules with the same query count.
It permits importing the graph and these results together.

[`verify.py`](verify.py) checks the inventory and driver
hashes, builds in import order with `--trust=0` and
prints the axioms of all new declarations twice. All
new modules and the joint client treat warnings as
errors. The local queries must agree by name and kind
with the explicit declarations. The joint client checks
`XuGap.LocalIndex.full : XuGap.LocalIndex.FullClaim`.
It repeats every one of the 237 queries. There are 163
theorems, 68 definitions and six structures. The totals
count named declarations, without separately counting
generated recursors, projections or other auxiliaries.

## Kernel check

[`kernel.py`](kernel.py) takes the kernel replay program
of the [pinned gap proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/gap_of_theory_20261227/Replay.lean)
and changes its entry, statement, project paths and root
inventory. It checks that each named constant is of the
declared kind and comes from the expected module. It
requires the conclusion to be a closed proposition
constant and the proof to have exactly that type.
The driver takes the transitive constant closure of
**all 237** names and the original core literals.
It rejects extra axioms, unsafe, partial and specified
native constants and rechecks the definitions and
proofs in an initially empty Lean kernel environment.

[`audit_build.py`](audit_build.py) imports neither
the verifier nor its helpers. It checks the locked
manifest, walks the import graph, rehashes the staged
sources, checks that object files are present, recounts
the local declarations and verifies both query lists,
the two sets of answers, the driver hash, roster and
kernel result. This last step is a check on retained
records. Run the kernel replay itself to recheck proofs.

The optional `--input-objects DIRECTORY` mode reuses
the 236 or 237 upstream objects of a matching retained
build after checking its corresponding source bytes.
It **always** rebuilds the 47 local modules, the
joint client and the kernel check. It does not attest
to the compilation history of reused objects. For a
new independent verification use the clean commands
above. In particular, do not mix the two variants'
`CommonFieldsInput` objects.

## Locked records

| Data | SHA-256 |
|---|---|
| Default manifest | `069f85f179b236851c65cea087c95169aeb4ccb849c151d85ae45dcd5751540a` |
| Lattice manifest | `cebc1016bff6ee96082b201a682ba957f8bbf8990e810704d1d8ee7d2bcab54c` |
| Root report dictionary | `abcdcc00ec23e80f7ad892558e167fb47703daa3190a9b8d4a0b3943b1978a0d` |
| Kernel program | `3bb25bbcc9d46ed63a5fd052a45bfb38070bdb81d5db8ca8e297de1192c2cbbf` |

## My runs

For the first model I used the one-probe verifier's
`inventory(True)` and `replay` with one job and a
retained temporary directory, starting without
upstream project objects. All 253 compilations passed,
including seven public clients repeating 265 reports.
I used the matching 236 inputs for this build.

```bash
python3 -I -B -W error -u verify.py --input-objects /workspace/scratch/tc-inputs --jobs 2 --out /workspace/scratch/tc-main
python3 -I -B -W error audit_build.py /workspace/scratch/tc-main
```

The default model passed with 283 sources and 429
direct import edges in this project. The kernel
accepted **47,387 constants** with 8,227 modules in
the import environment. The independent audit confirmed
all source and report checks, including the final
digest checks added to the verifier during this run.

All 237 queries matched in the local and joint checks.
Three have empty axiom sets and the remaining 234 have
exactly `propext`, `Classical.choice` and `Quot.sound`.
The terminal result was

```text
replay: the kernel accepts XuGap.LocalIndex.full : XuGap.LocalIndex.FullClaim; axioms #[propext, Classical.choice, Quot.sound]
PASS XuGap.LocalIndex.full : XuGap.LocalIndex.FullClaim, 237 checked declarations
```

For the lattice variant I first built the 237
dependencies from source together with 40 local
modules of the first part. The 207 reports and the
first conclusion passed the kernel. I then used
exactly the 237 unchanged objects from that directory
and **rebuilt all 47** local modules.

```bash
python3 -I -B -W error -u verify.py --lattice --input-objects /workspace/scratch/tc-full --jobs 2 --out /workspace/scratch/tc-graph
python3 -I -B -W error audit_build.py /workspace/scratch/tc-graph
```

The lattice build passed with 284 sources and
430 direct import edges. The kernel checked **47,538
constants** in an environment with 8,228 modules.
All 237 local and joint reports agreed with those of
the first model. The audit originally restricted
object reuse to the smaller manifest. It now checks
the full ordered difference of the locked inventory
and the new modules on either build. I reran both
audits successfully. On copies of each set of records
I checked that omitting, adding, repeating or
reordering input names gives a rejection.
See also the [joint import test](integration.md).

These are proofs of the [listed implications](formal.md).
In particular a source lock, an axiom report and a
kernel run do not discharge any missing physical
hypotheses.
