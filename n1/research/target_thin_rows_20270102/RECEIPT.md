# Verification of the effective rows and their integral estimates

The proof uses [the lattice rank comparison](../target_thin_rank_20270102/README.md) at `336e54e8d2ab1a3cbd659f77bd76f02dc455e49c`. Its tree `d92785e700f3b0ae83dbd9825ebce3667ccfee30` was adopted unchanged in [#3084](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3084) at `4bc2dc21a59ad2a8aa93520eb3ba95fc47bd1faa`. The [input inventory](upstream.tsv) has SHA256 `86a828ae35ca29f60da8f9d14e34f35a9e6ed508d7ef47daad1f3c4160000af3`. We compared 1,528 repository files at the adopted revision and all 1,623 files in the assembled tree against that inventory. The latter includes the 95 files from the formal assembly described below.

## What was run

The author-side checks used Lean 4.32.0 on x86-64 Linux, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. The 45 new proof modules and [joint import](CheckThinRows.lean) were built with `-j1 --trust=0 -DwarningAsError=true` in each of two empty output directories. The second excluded the first from its search path. Both runs verified the sources and the objects of the 1,623 upstream modules. We checked the direct project imports read from the upstream object headers against the order in the list. The two builds agreed byte for byte on all 46 objects and on the joint report.

The separate check `leanchecker -v --fresh CheckThinRows` replayed the import from an empty kernel environment and exited successfully in 22:16.07. This check complements elaboration. It does not independently establish the interpretation of the hypotheses.

The upstream cache was reused. The 52 modules on the rank comparison came from the checked build in the donor packet. They use the same 1,571 earlier inputs. Upstream modules were allowed their existing linter warnings. The stricter warning setting was enforced for this packet. The public inventory covers the explicit top-level declarations. It excludes internal and automatically generated names.

* [Source order and hashes](MODULES.sha256) has SHA256 `3b368adb8f6ca129918c4036fbbfb6116d153edbbf29a58737716fafce35778a`.
* [All 161 axiom reports](axioms.json) have SHA256 `98e0376f20deef9ed8c00e1dbac2f15f555abf376c51131a2cd64cd4485df89e`. There are 108 theorems, 43 definitions, eight structures and two abbreviations. Every report uses a subset of `propext`, `Classical.choice` and `Quot.sound`.
* [Run record](VERIFIED.txt) has SHA256 `0a455aadadde35d0e00082963cb7dcd9169ea2ae511cf67fffb0030757dde048`. It includes digests of the [packet object list](outputs.sha256) and [upstream object list](upstream-objects.sha256). Object hashes describe this particular environment.

## How to check

From the indicated repository with this packet installed, run `python3 -IB n1/research/target_thin_rows_20270102/verify.py` for the repository side, or pass `--project DIR` pointing to the assembly below as well. We ran the full source comparison using `--stock DIR` with a single tree of sources arranged by module names and `--audit LOG` pointing to the output of the joint import. No other import with the same module name is needed.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_thin_rows_20270102"
scratch="$(mktemp -d)"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB "$pkg/verify.py" --repo "$repo" --project "$scratch/project" \
  --math "$MATH" --lean "$LEAN" --rebuild "$scratch/result"
```

The complete rebuild command is supplied for reviewers. The reported cold run rebuilt this packet, reusing the audited upstream cache. No CI result, scientific score or physical hypothesis follows from the replay.
