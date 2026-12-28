# Reproducing the field implication

The [statement and remaining hypotheses](README.md) explain the scope of this check. [Sources.sha256](Sources.sha256) fixes 216 new files. The 98 earlier sources are pinned in [ProofSources.sha256](../LocalBounds/ProofSources.sha256). The only files generated in the project namespace are import lists in a separate output directory.

## When the scoring files have changed

The direct commands below target the historical parents. On a checkout
with rubric 2.0 or more parent modules, use the
[snapshot driver](../replay_field_snapshot.py) for the extended graph.
Use Python 3.10 or later with commit
`f1b7f485d01a3095e0da8b4bd8fd6dcefec9ce3e` in the local Git history.
Run from the repository root with the locked dependencies installed.

```sh
set -eu
cd n1/research/mass_gap_formal_20261227
tmp=$(mktemp -d)
python3 -I -B -W error test_field_snapshot.py
python3 -I -B -W error replay_field_snapshot.py "$tmp/src" --sources-only
lake env python3 -I -B -W error -u replay_field_snapshot.py "$tmp/native" --jobs 1 --threads 2
```

This replays **only** the historical 690-module graph. The driver
retrieves the hash-checked `evidence.json`, `XuGap.lean` and `verify.py`
of #1119 in a temporary tree. It checks the 374 current parent pins
against that manifest, takes all 688 proof sources from the checkout
and runs the unchanged field verifier. The two import wrappers are
as described below. The expected `inputs.json` SHA-256 is
`bc596a8b2ac56e80474012ba7913e028eb5f489dcfeab2d268bd57f9e098fc99`.
For the two-version incremental procedure below, use a separate clean
checkout of the same #1119 revision with the prerequisites specified
there. Later additions require their own joint check.

Run the [active verifier](../verify.py) separately for the current
score and active proof set. Passing the historical check gives no H1
or U1 credit.

## Two import graphs

| Input | Upstream | Earlier | Here | Import lists | Modules | Public theorems |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Earlier snapshot](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3854b445723dc42df7d2602ccdbc5ff6c3feaca7) | 259 | 98 | 216 | 2 | 575 | 3,468 |
| [Extended snapshot](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a726649c896765f332f6d4f447f0c0ca4ac64dc9) | 374 | 98 | 216 | 2 | 690 | 4,107 |

The checkout at #1119 uses the extended snapshot. Its upstream project tree after the merge of [#1097](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1097) matches the extended input exactly (Git tree `11cd0dc30b345d3fd07c8a396fc250e57a898c1c` before the two proof directories are added).

The extended snapshot adds 115 modules and three final imports to `XuGap.lean`. Importing the larger prelude into old proofs changes name resolution in `Common` and `Domain`. The verifier checks the exact suffix, gives those consumers the original 19 imports, and moves the three new imports (`PhysicalLift`, `SmallMeasurement` and `HookWord`) into `AllPhysicalFields`. It verifies the hash of the shorter prelude. All 115 additional modules are present in the final environment. This keeps the old elaboration context while testing whether all declarations can be imported together. Compiling the old sources against a globally widened prelude is a different test and failed.

## Check sources and run Lean 4.19.0

Run at the repository root. Use fresh output directories. Source checks require Python 3.10 or newer. For a full replay use the locked Lean and built Mathlib dependencies, with no project objects on the library path.

```sh
set -eu
d=n1/research/mass_gap_formal_20261227
f="$d/PhysicalFields"
r=lean/replay_432
tmp=$(mktemp -d)
python3 -I -B -W error "$f/verify_fields.py" "$tmp/sources" --sources-only
(
  cd "$d"
  lake env python3 -I -B -W error -u PhysicalFields/verify_fields.py \
    "$tmp/native" --jobs 4 --threads 2
)
```

The [source verifier](verify_fields.py) checks the module graph, source pins and theorem names and builds each module with `--trust=0`. A full run writes `records.jsonl`, `audit.json` and `verified.json`. The two wrappers have no declarations. Guarded diagnostics in the earlier `Small` source do not enter the public count.

The commands above cover the 690-module graph. To check the earlier 575-module graph separately, overlay the two proof directories and replay tools on its pinned parent. Use only the locked Lean and Mathlib dependencies from the built package.

```sh
earlier=3854b445723dc42df7d2602ccdbc5ff6c3feaca7
git cat-file -e "$earlier^{commit}"
mkdir "$tmp/prior"
git archive "$earlier" -- lean "$d" | tar -x -C "$tmp/prior"
git archive HEAD -- "$r" "$d/LocalBounds" "$f" | tar -x -C "$tmp/prior"
python3 -I -B -W error "$tmp/prior/$f/verify_fields.py" \
  "$tmp/earlier-sources" --sources-only
(
  cd "$d"
  lake env python3 -I -B -c '
import os, sys
from pathlib import Path
here = Path(".lake/build/lib/lean").resolve()
entries = os.environ["LEAN_PATH"].split(os.pathsep)
os.environ["LEAN_PATH"] = os.pathsep.join(
    p for p in entries if p and Path(p).resolve() != here)
os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error", "-u", *sys.argv[1:]])
' "$tmp/prior/$f/verify_fields.py" "$tmp/earlier-native" --jobs 4 --threads 2
)
```

## Incremental replay with the environment audit

Use [the ball and lift instructions](../../../../lean/replay_432/REGIONS.md) through the `regions.py` step for each version. Keep the resulting `"$tmp/inc"`, use the same `mode` (`419` or `432`), `lean` and `math`, and repeat the archive commands above to put the earlier checkout under that temporary root. Include the replay tools in the overlay as shown. The first call reads the earlier checkout and reuses 358 objects. The second reuses the 574 identical modules of the first graph. Each call builds a new final aggregate.

```sh
python3 -I -B -W error -u "$tmp/prior/$r/fields.py" --mode "$mode" \
  --lean "$lean" --mathlib "$math" --base "$tmp/inc" \
  --out "$tmp/fields" --jobs 4 --threads 2 --native-jobs 4
python3 -I -B -W error -u "$r/fields.py" --mode "$mode" \
  --lean "$lean" --mathlib "$math" --base "$tmp/fields" --supplement \
  --out "$tmp/combined" --jobs 4 --threads 2 --native-jobs 4
cat "$tmp/fields/verified.json" "$tmp/combined/verified.json"
```

[The incremental driver](../../../../lean/replay_432/fields.py) checks input hashes, import closure, retained objects, theorem names, per-file reports and the joint environment. Use trusted, locally generated prerequisite builds. A cache and its own manifest are not a signature of origin. The environment audit checks that the axiom sets are contained in `{propext, Classical.choice, Quot.sound}`. This is a check on the formal implication, including its premises. It does not produce witnesses for them.

### Lean 4.19.0 results

The earlier graph reused the 358 audited modules, compiled 217 more with zero warnings, and checked all 575 together. A second run used the same 574 non-aggregate objects and the 115 extra objects from a build of the extended snapshot. That build had failed on the widened prelude for two older consumers. Only successfully compiled extra modules whose own import graph was unchanged were reused. We verified their source and object hashes, compiled the combined aggregate, and queried the axioms for the 639 extra public theorems and the two entry points `gap_from_weights` and `gap_from_tensors`. We then scanned the full environment again. We also ran the published incremental driver with only the 574 unchanged modules from the earlier graph. It rebuilt all 115 upstream additions and the aggregate with zero warnings. Its environment scan and public lists match the separate replay byte for byte. Both public name lists match their Lean 4.32.0 counterparts byte for byte.

| Quantity or SHA-256 | Earlier | Extended |
| --- | --- | --- |
| Constants checked | 13,298 | 15,275 |
| Theorems including internal ones | 8,782 | 10,152 |
| Public axiom reports | 3,468 | 4,107 |
| `audit.jsonl` | `c10cae0cd3d0eaaa7a454d530bed663d7ec5c5932a45fdc6bf60ee102deb9cdf` | `cd4a3889cecc87853e49a947db480a4a16cb94f7fa81edbf2f43561c0198e0f9` |

We also ran the extended `verify_fields.py` from a fresh output directory using only the pinned Mathlib and Lean dependencies. It built all 690 modules from source with no warnings. Its `audit.json` has SHA-256 `ab7ffa1f91d370fc4f75d6caae9e666a30cebcdb4497203421fda6f71f49478b`. The 1,863 upstream, 1,544 earlier and 700 new theorem reports agree name by name and axiom by axiom with both extended environment scans. The clean run checks the public declarations. The separate environment scans also count internal declarations.

The table counts the whole import graph. In particular the extra 639 statements already belong to the extended input. The count of new public theorems in the 216 sources is the same for both graphs.

### Lean 4.32.0 results

The [field changes](../../../../lean/replay_432/field_edits.jsonl) and [supplemental changes](../../../../lean/replay_432/supplement_edits.jsonl) are exact source replacements in scratch space. They are applied after the base port. The field changes have 31 records across 24 modules. The supplemental changes have 79 records across 36 modules. These include an explicit Mathlib import for continuous linear extensions and the existing `partial432` directional derivative abbreviation in `TimeChainRule`. The command uses `-Dbackward.isDefEq.respectTransparency=false` with `--trust=0`.

| Quantity | Earlier | Extended |
| --- | ---: | ---: |
| Rebuilt in this step | 217 | 116 |
| Total constants checked | 14,066 | 16,157 |
| Theorems including internal ones | 9,309 | 10,739 |
| Public axiom reports | 3,468 | 4,107 |
| Warnings in the rebuilt sources | 320 | 88 |

There were 210 instance reducibility warnings, 100 deprecations and 10 unused simplification arguments in the first step. The added modules gave 71 deprecations, 16 unused simplification arguments and one simplification suggestion. The incremental and scratch runs of the supplemental sources agreed on all three hashes below. Record order and elapsed times can vary.

| Output | Earlier SHA-256 | Extended SHA-256 |
| --- | --- | --- |
| `inputs.json` | `81bf1b9ead14735e08e39be8327ea15739c363b0869c6958410e1ede58acc65e` | `bc596a8b2ac56e80474012ba7913e028eb5f489dcfeab2d268bd57f9e098fc99` |
| `public.json` | `efdabc95acf6ca5a88d27174dfb80482f290043243d2c47b9db8ac546b95331a` | `bf28c012da4948dbc346ea9044499a3e868da4c013ca1896386c8f2a27e07ec1` |
| `audit.jsonl` | `377e66c4daa0c30706aa827f4461bb9974daf075b7548104614cfe2c9fbc65f6` | `5e9b750b2184c7d71553f7bd2d9c3d1234b4ea9914bce858df801410fc39debb` |

The first graph was run before adding the supplemental switch and the two public digest checks. The extended run used the published driver, including the recheck of the first graph.
