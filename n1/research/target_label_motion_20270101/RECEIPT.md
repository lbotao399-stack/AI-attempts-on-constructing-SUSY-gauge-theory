# Verification of the one-array label argument

Source base `4cb04e07e01212917649858b5c2544891379f615`. The tree of `n1/research/target_reconstruction_20261230` is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 165 sources of this repository and 95 of the assembled formal project. The import boundary is `TargetReconstruction.Statements.OneInputs` and the lemmas used below it, including the actual actions on the finite labels. This test does not rebuild the root theorem.

## Checks performed

On Linux x86-64 I elaborated the 32 modules and [Check.lean](Check.lean) with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. Every new file was run with `-j1 --trust=0 -DwarningAsError=true`. For the second run I copied the frozen sources to a new directory without any objects from the first run on the search path. All 33 emitted objects and the entire joint query output agreed byte for byte. Both runs used the same pinned upstream objects. I verified all upstream sources and objects before and after the run. A separate invocation of `leanchecker -v --fresh Check` replayed the import closure from an empty kernel environment, exit 0 in 20 minutes 58.80 seconds. This is a computational check by the author. A separate mathematical review is still needed.

The 124 named public queries cover 93 theorems, 28 definitions, two abbreviations and one structure. The inventory omits generated names and private helpers. Two queries have no axioms and every other list is a subset of `propext`, `Classical.choice` and `Quot.sound`. The count does not include a new theorem for the import file.

* [Module order](MODULES.sha256) has SHA256 `dea160208b347e8118b0d39f4b4424df345b6296440619f759f3249750aa1296`.
* [Parsed axiom output](axioms.json) has SHA256 `4dd7ac4bd435876b19d8a5ae0560dba3636e607cbb86ae9cb1c020e1c1638676`.
* [Run record](VERIFIED.txt) has SHA256 `4aaffe6656df831ec9c97daa982bc6ef074149de55fd25c7eb7f75db0c554613`. It includes hashes of [local outputs](outputs.sha256) and [upstream objects](upstream-objects.sha256). The latter describe the build environment. Source hashes and kernel replay are the portable checks.

## Reproduction

The lightweight verifier accepts `--stock DIR` for upstream sources already arranged by module. I ran it on all 260 such files with `--audit` on the joint output. Running it without an external project verifies only the repository side, as indicated in its output.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_label_motion_20270101"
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
