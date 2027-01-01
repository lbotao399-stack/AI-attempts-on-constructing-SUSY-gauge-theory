# Reproducing the shift of the fitted coupling

The upstream snapshot is `b9090bd9b2adb6546cd7c5c822001cecb36c51c7`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 180 sources in this repository and 95 in the assembled formal project. It includes the original schedules and the dependent Step 13 and Step 14 fit modules.

## Checks

On x86-64 Linux the 31 new proof modules and [CheckSuffix.lean](CheckSuffix.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 32 emitted objects and both joint reports agreed byte for byte. The two builds reused the 275 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckSuffix` replay from an empty kernel environment. The latter took 20 min 46 s and exited with status 0. This is an author-side computational check.

There are 142 public names in the joint audit. They consist of 95 theorems, 38 definitions and nine structures. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries. A preliminary shell check also matched the theorem name `admits`. I checked the unchanged output with exact tokens, then ran the clean build and kernel replay.

* [Source order and hashes](MODULES.sha256) has SHA256 `558f519807d80719e6aeaa2d8a8c0868cbfe357bb825eee9a210b49f70c889cb`.
* [Parsed axiom output](axioms.json) has SHA256 `422fc4f9afc445bdeac568f6d80b604435e499378ffe869751e8c1ec738fb28c`.
* [Run record](VERIFIED.txt) has SHA256 `23814f5e180e48d7b1ab618baaa85be867d625cfdbb62982a416546e9f6c51d2`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR` with the 260 base sources in module order under that directory and a sibling directory `fit-source` for the 15 additional Step 13 and Step 14 files. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_schedule_suffix_20270101"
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
