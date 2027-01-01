# Reproducing the fitted seed calculation

The source snapshot is `a1b16de1a27df73692c86585263f887174391fa8` on [the separated words submission](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3014). The [generation argument](../target_generation_words_20270102/README.md) has tree `10f0e69e5b25369424527f59da046bfc1b0aaf64`. The [fitted seed package](../target_bare_seeds_20270102/README.md) has tree `1498c50d1b4e8ce331b7e0e335050ac4fb978275`. The tree of the [original reconstruction](../target_reconstruction_20261230/README.md) is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. The [product bridge](../target_product_bridge_20261231/README.md) has tree `011ba185e8506db78b4b993b863368c909a23aa9` and the [centered columns](../target_bare_clover_20270101/README.md) have tree `0186443a9a29929946e8f1f58cba8dba2c143941`. All 1,289 repository sources in [the input list](upstream.tsv) were compared to their Git blobs. They were also matched to main `413bffce342c50171b4ca1279fac2ce00ca17a4b` after [adoption of the preceding packet](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3019). Another 95 entries use the external formal assembly below. The input list has SHA256 `411374eeef624f74a911d4b382308bef57cd80b9265f3c2fb313e6d9c382b26c`.

## What was run

The author-side checks used Lean 4.32.0 on x86-64 Linux, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. The 36 new proof modules and [joint import](CheckGenerationSeeds.lean) were built with `-j1 --trust=0 -DwarningAsError=true` in each of two empty output directories. The second excluded the first from its search path. Both runs verified the sources and the objects of the 1,384 upstream modules. We checked the direct project imports read from the upstream object headers against the order in the list. The two builds agreed byte for byte on all 37 objects and on the joint report.

The separate check `leanchecker -v --fresh CheckGenerationSeeds` replayed the import from an empty kernel environment and exited successfully in 22:09.54. This check complements elaboration. It does not independently establish the interpretation of the hypotheses.

The upstream cache was reused. The 41 modules on bare seeds and 38 on separated words were independently checked against their respective previous builds. They share 1,305 earlier inputs. Upstream modules were allowed their existing linter warnings. The stricter warning setting was enforced for this packet. The public inventory covers the explicit top-level declarations. It excludes internal and automatically generated names.

* [Source order and hashes](MODULES.sha256) has SHA256 `dde93a8254f3ddc1a5101e8f5807b330979d722d69593af6aa8c2347ff9c537f`.
* [All 116 axiom reports](axioms.json) have SHA256 `8ce575d865cc8835ca55cf661dbff214042b6b9653ac3f5dfedb72eb8f1c86aa`. There are 89 theorems, 26 definitions and one abbreviation. Every report uses a subset of `propext`, `Classical.choice` and `Quot.sound`.
* [Run record](VERIFIED.txt) has SHA256 `efa63861fed960bcd1f38485c171b173216e1a542777920805d1a7ca6bf45c25`. It includes digests of the [packet object list](outputs.sha256) and [upstream object list](upstream-objects.sha256). Object hashes describe this particular environment.

## How to check

From the indicated repository with this packet installed, run `python3 -IB n1/research/target_generation_seeds_20270102/verify.py` for the repository side, or pass `--project DIR` pointing to the assembly below as well. We ran the full source comparison using `--stock DIR` with a single tree of sources arranged by module names and `--audit LOG` pointing to the output of the joint import. No other import with the same module name is needed.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_generation_seeds_20270102"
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
