# Reproducing the two finite vacuum continuations

The upstream snapshot is `e57439d65897c0c73278e994f0797dd04f39ef48`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 165 sources in this repository and 95 in the assembled formal project. This includes the original schedules and the Step 3 and twisted-vacuum proofs.

## Checks

On x86-64 Linux the 26 new proof modules and [CheckContinuation.lean](CheckContinuation.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 27 emitted objects and both joint reports agreed byte for byte. The two builds reused the 260 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckContinuation` replay from an empty kernel environment. The latter took 20 min 11.60 s and exited with status 0. This is an author-side computational check.

There are 104 public names in the joint audit. They consist of 81 theorems, 22 definitions and one structure. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `92cb4f71445295ccf476ad29a9ed00a23087ef43385015b3e7957ee22d3a10d0`.
* [Parsed axiom output](axioms.json) has SHA256 `9d2618b190c4519a25efaaf53b6c1cce134d16e486cf81f4a5c389d09a4705c9`.
* [Run record](VERIFIED.txt) has SHA256 `e5c4ad85779c5ad20b5d1aa6565d5b641201f5f20382fdefe0d120e862a06f06`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR` with the 260 pinned sources arranged by module name under that directory. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_vacuum_continuation_20270101"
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
