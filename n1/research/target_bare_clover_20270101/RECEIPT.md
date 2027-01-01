# Reproducibility of the centered columns and the finite-lattice tests

Source pin `b9090bd9b2adb6546cd7c5c822001cecb36c51c7`. The tree of `n1/research/target_reconstruction_20261230` is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. The previous [label argument](../target_label_motion_20270101/README.md) has tree `b8fa14cbf673a9b1781674d1c45b261b325bbf65`. [upstream.tsv](upstream.tsv) identifies 282 sources in this repository and 95 in the assembled formal project. This includes the statements for `OneInputs` and their dependencies. The [free label](../target_label_free_20270101/README.md) and [bare transport](../target_bare_transport_20270101/README.md) trees are `c2d47ce988b3c5bb2f5ac0cb4e899e8698bab17f` and `bd1ffae67f8069591a84221f777efb44824ee5fd`. The check ends at the original `OneInputs` type and does not require re-elaborating the entire root theorem.

## Checks

On x86-64 Linux the 45 new proof modules and [CheckClover.lean](CheckClover.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 46 emitted objects and both joint reports agreed byte for byte. The two builds reused the 377 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckClover` replay from an empty kernel environment. The latter took 20 minutes 40.39 seconds and exited with status 0. This is an author-side computational check.

There are 291 public names in the joint audit. They consist of 217 theorems, 69 definitions and five abbreviations. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `9deb6f205fe6b122730d1fe0b6828a761bbf5c0c5e36a0e239ffebc8d5ffe102`.
* [Parsed axiom output](axioms.json) has SHA256 `a9b7249624243c5de55d1c24a3655b6eb8b8aeebece94c43658715bf4b75280a`.
* [Run record](VERIFIED.txt) has SHA256 `67d3038f7f1aaf454158d87f3359ba26f4df33ecb7276d3cfc50f8149b6d19ab`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR` with the 260 base sources in module order under that directory and four sibling directories, `check` for the 32 previous label sources, `present` for the 21 additional upstream files, `short` for the 40 free label sources and `iso` for the 24 bare transport sources. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_bare_clover_20270101"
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
