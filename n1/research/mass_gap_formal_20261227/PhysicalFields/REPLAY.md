# Reproducing the radial measurement argument

[Statement](README.md) · [Radial estimates](RADIAL.md) · [Lifted measurements](MARKED.md) · [Angular measurements](OBSERVED.md) · [Compact rotations](CIRCULAR.md) · [Euclidean tests](EUCLIDEAN.md) · [Shell measurements](SHELL.md) · [Scalar relation](RELATION.md) · [Dotted spin](MODES.md) · [Energy bands](WINDOWS.md) · [Reference measurements](REFERENCE.md) · [Physical rays](LABORATORY.md) · [Currents](CURRENTS.md) · [Observable quotient](QUOTIENT.md) · [Sample conditions](SAMPLES.md) · [Trace and quantifiers](MEASUREMENT.md) · [Field sources](Sources.sha256) · [Earlier bounds](../LocalBounds/ProofSources.sha256)

The proof layer contains 563 source files with 1,843 public theorems. Of these, 216 files and 700 theorems were present in the [tensor reduction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7b72523421c6cbf519dd818ef1742df0d329fef5/n1/research/mass_gap_formal_20261227/PhysicalFields/REPLAY.md). The angular reduction added 88 files and 268 theorems. The subsequent compact measurements and stress argument add 45 files and 134 theorems. The physical ray argument adds 23 files and 55 theorems. The matrix-element reduction adds 8 files and 23 theorems. The reference-frame reduction adds 17 files and 75 theorems. The energy-band reduction adds 10 files and 28 theorems. The dotted spin reduction adds 10 files and 57 theorems. The weak charge and parity-sample reduction adds 16 files and 36 theorems. The field action and quotient add 22 files and 58 theorems. The construction of the currents adds 11 files and 34 theorems. The scalar relation argument adds 17 files and 75 theorems. The two-insertion shell argument adds 9 files and 28 theorems. The Euclidean shell argument adds 18 files and 86 theorems. The compact stabilizer argument adds 9 files and 35 theorems. The angular measurement argument adds 15 files and 56 theorems. The projected angular measurement argument adds 12 files and 38 theorems. The radial measurement argument adds 17 files and 57 theorems. The following counts include the pinned inputs.

| Graph | Parent modules | Earlier local bounds | Field sources | Import lists | Total modules | Public theorems |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Prior](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3854b445723dc42df7d2602ccdbc5ff6c3feaca7) | 259 | 98 | 563 | 2 | 922 | 4,611 |
| [Extended](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a726649c896765f332f6d4f447f0c0ca4ac64dc9) | 374 | 98 | 563 | 2 | 1,037 | 5,250 |
| [Continuum H1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3f3877b758b0e6fb4d3ba88ab20580d445d37749) | 1,347 | 98 | 563 | 2 | 2,010 | 8,449 |

The [source verifier](verify_fields.py) pins three historical parents and the corresponding verification programs. Use the archives below to reproduce the exact graphs. Each version keeps the 19 original imports in the prelude used by the older proofs. The final aggregate imports the additional modules. It incorporates all three extra import lines for the extended parent and all 57 extra lines for the continuum H1 parent.

Two integration details matter. The proof in [RaySpan](LocalBounds/RaySpan.lean) uses `ring_nf` directly in four branches to avoid suggestions in the 4.19 output. A first 4.19 run failed on name resolution in [AngularSamples](LocalBounds/AngularSamples.lean). The source now names `BoostCover.angular_cover` explicitly. All results below use the same corrected inputs.

## Prepare the three source trees

Use Bash from the repository root, Python 3.10 or later and a local clone containing the three parent commits. For a source check alone set `tmp=$(mktemp -d)`. For the incremental replay first follow [the small-region instructions](../../../../lean/replay_432/REGIONS.md) through the `regions.py` step. Keep its `tmp`, `mode`, `lean` and `math`. Use a separate scratch directory for each Lean version.

```bash
set -euo pipefail
d=n1/research/mass_gap_formal_20261227
q="$d/PhysicalFields"
r=lean/replay_432
snap=$(git rev-parse HEAD)
for graph in prior extended h1
do
  if test "$graph" = prior
  then
    pin=3854b445723dc42df7d2602ccdbc5ff6c3feaca7
  elif test "$graph" = h1
  then
    pin=3f3877b758b0e6fb4d3ba88ab20580d445d37749
  else
    pin=a726649c896765f332f6d4f447f0c0ca4ac64dc9
  fi
  git cat-file -e "$pin^{commit}"
  mkdir "$tmp/$graph"
  git archive "$pin" -- lean "$d" | tar -x -C "$tmp/$graph"
  git archive "$snap" -- "$r" "$d/LocalBounds" "$q" | tar -x -C "$tmp/$graph"
  python3 -I -B -W error "$tmp/$graph/$q/verify_fields.py" \
    "$tmp/$graph-sources" --sources-only
done
(
  cd "$tmp"
  sha256sum -c - <<'PINS'
db3d79d2bbf8863250edc19992619811fa96100fc0d8f4a4ebecae5194ea232e  prior-sources/inputs.json
05fff6cb87b6d9a438fc2db1f9f5557abee32c051f6ba609ab90059d26001a6a  extended-sources/inputs.json
88686711ba83e66966aa49f42dee4fe1c53b75f292bfedc63410d8f417b55df2  h1-sources/inputs.json
PINS
)
```

Each `inputs.json` records module digests, imports and public theorem names. The two generated import lists have no declarations. The source check alone does not start Lean.

## Clean Lean 4.19.0 replay

Set `lean` to the absolute path of the Lean 4.19.0 executable (commit `6caaee842e94`) and `math` to the absolute path of a built Mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Use only its dependency libraries. No earlier project objects are required.

```bash
libs="$math/.lake/build/lib/lean"
for path in "$math"/.lake/packages/*/.lake/build/lib/lean
do
  if test -d "$path"
  then
    libs="$libs:$path"
  fi
done
for graph in extended h1
do
  PATH="$(dirname "$lean"):$PATH" LEAN_PATH="$libs" \
    python3 -I -B -W error -u "$tmp/$graph/$q/verify_fields.py" \
      "$tmp/clean-$graph" --jobs 4 --threads 2
  cmp "$tmp/clean-$graph/inputs.json" "$tmp/$graph-sources/inputs.json"
  sha256sum "$tmp/clean-$graph/audit.json"
done
```

## Incremental replay and environment audit

The incremental path covers the prior and extended parents only. The [driver](../../../../lean/replay_432/fields.py) starts from the audited local output of `regions.py`. It checks the source and object hashes, retained import closure, per-module reports and the final environment. Use a trusted local build for the prerequisite. A manifest shipped with a cache only establishes consistency with that manifest.

```bash
python3 -I -B -W error -u "$tmp/prior/$r/fields.py" --mode "$mode" \
  --lean "$lean" --mathlib "$math" --base "$tmp/inc" \
  --out "$tmp/fields" --jobs 4 --threads 2
python3 -I -B -W error -u "$tmp/extended/$r/fields.py" --mode "$mode" \
  --lean "$lean" --mathlib "$math" --base "$tmp/fields" \
  --out "$tmp/join" --supplement --jobs 4 --threads 2
for stage in fields join
do
  cat "$tmp/$stage/verified.json"
  sha256sum "$tmp/$stage/public.json" "$tmp/$stage/audit.jsonl"
done
```

Repeat the preparation and incremental steps for `mode=419` and `mode=432`. The latter uses Lean 4.32.0 at `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`. It applies [82 field edits in 57 modules](../../../../lean/replay_432/field_edits.jsonl) and [79 supplemental edits in 36 modules](../../../../lean/replay_432/supplement_edits.jsonl) in scratch space, with `-Dbackward.isDefEq.respectTransparency=false`. Two of the field edits use `simpa using!` in [ComplexAxis](LocalBounds/ComplexAxis.lean#L55) for conversion at the complex additive group instance. Four more edits in [ComplexJet](LocalBounds/ComplexJet.lean) and [OrbitJet](LocalBounds/OrbitJet.lean) use `using!` or `convert!` for the same elaboration change. [CartanWords](LocalBounds/CartanWords.lean#L65) omits a redundant simplification in the 4.32 scratch copy. [EuclideanJet](LocalBounds/EuclideanJet.lean) uses pointwise addition, scalar multiplication and multiplication at the function level. [EuclideanSeries](LocalBounds/EuclideanSeries.lean#L31) unfolds function composition. [EntireFields](LocalBounds/EntireFields.lean) uses `using!` at four conversions involving function spaces. [WilsonTrace](LocalBounds/WilsonTrace.lean) and [WilsonModes](LocalBounds/WilsonModes.lean) use three additional simplifier adjustments in Lean 4.32. [RotationEigen](LocalBounds/RotationEigen.lean) uses the new Mathlib matrix spectrum import path, the eigenvector unitary property and a conversion adjustment. [ComplexColumn](LocalBounds/ComplexColumn.lean) and [CompactAction](LocalBounds/CompactAction.lean) adjust conversion and function multiplication. The driver checks the import list after identifying the two matrix spectrum paths. [GraphDamping](LocalBounds/GraphDamping.lean) and [WilsonWidth](LocalBounds/WilsonWidth.lean) use the 4.32 import paths. The extension proof moves its density and uniform embedding arguments to the evaluation lemma. [IntegerTable](LocalBounds/IntegerTable.lean) drops a redundant summability argument. [IntegerMeasurable](LocalBounds/IntegerMeasurable.lean) and [RadialWord](LocalBounds/RadialWord.lean) use the updated criterion for integrability of constants. Both versions use `--trust=0`. The driver compares each public name and its reported axioms to the environment scan. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

## Verified runs

The continuum H1 run rebuilt all 2,010 modules from source with Lean 4.19.0 and `--trust=0`, using 20 jobs with one thread each. The logs contained 5,062 parent, 1,544 local-bound and 1,843 field theorems. An independent pass checked 8,449 unique names, each log digest, each allowed axiom set and the absence of warnings. This checks coexistence in one import environment. It leaves the physical hypotheses of both arguments in place. The SHA-256 digest of `clean-h1/audit.json` is `d3a341a540f47fbaf40303a44dd0bb77694aeb826a5536f8a301dafff869cac3`.

The extended 4.19 build checked all 1,037 modules from source, with zero warnings. Its 5,250 public theorem reports split into 1,863 parent, 1,544 local-bound and 1,843 field theorems. The public name and axiom map agreed byte for byte with both extended incremental runs.

| Graph | Lean | Reused | Built | Constants | Theorem occurrences | Distinct theorem names | Warnings in built modules |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Prior | 4.19 | 358 | 564 | 16,321 | 11,066 | 11,056 | 0 |
| Prior | 4.32 | 358 | 564 | 17,092 | 11,592 | 11,566 | 786 |
| Extended | 4.19 | 921 | 116 | 18,298 | 12,436 | 12,422 | 0 |
| Extended | 4.32 | 921 | 116 | 19,183 | 13,022 | 12,991 | 88 |

The scans include generated theorems. A few generated names such as `eq_1` and `congr_simp` occur in multiple modules. The occurrence count keeps the module index. No public theorem name is repeated. The public counts in the first table are the names declared and audited by the project. The warning column counts diagnostics from the newly compiled part of each run. Both 4.32 stages retain warnings.

The checks above use modest example job counts. The extended clean run used 14 jobs with four threads each. The incremental runs used 14 jobs with four threads in 4.19, ten with three in 4.32 and ten native scan shards. The following SHA-256 values identify the checked outputs. File order in environment dumps may depend on the scanner and its shard count.

```text
36bd17d0f6be040d3daada1811fdee7d6c5ba40d7312c956fbb047b7c77a0a94  clean-extended/audit.json
3408f4516d2399262db15cf76a574391caf8c702214d483afbc36bb7a3fc5e0c  prior/public.json (both versions)
6fc559855689bed7e16e455a93dc73d21e72b54a46a89cb8d927b1ca8080df18  extended/public.json (both versions)
0fdfa0c16844b49bf5da2a8416422a39b9ec722dbd145b161bd9e1727990be18  prior-419/audit.jsonl
783ebc29d439228b3a62446d822a3c1788618622768cd4d77d3bd3fc115a29fa  prior-432/audit.jsonl
f2d48230fcf7850cd0ee7476eade9d0599402cbfd037e1318c6c93f2111e8139  extended-419/audit.jsonl
4738d62f7f26b5b9f82b5ae04b1dde19b71c1afde250c440a13133af8de81db5  extended-432/audit.jsonl
```

These runs check the Lean implications and their allowed axioms. Verifying the interpretation of the physical inputs requires a separate mathematical review.
