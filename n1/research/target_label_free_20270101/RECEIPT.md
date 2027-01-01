# Reproducibility of the two-point test

Source pin `75a7d9687b39d5b1a1c87ec65411cc70f4350875`. The tree of `n1/research/target_reconstruction_20261230` is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. The previous [label argument](../target_label_motion_20270101/README.md) has tree `b8fa14cbf673a9b1781674d1c45b261b325bbf65`. [upstream.tsv](upstream.tsv) identifies 197 sources in this repository and 95 in the assembled formal project. This includes the statements for `OneInputs` and their dependencies. The check ends at the actual energy clause and does not require re-elaborating the entire root theorem.

## Checks

On x86-64 Linux the 40 new proof modules and [CheckFree.lean](CheckFree.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 41 emitted objects and both joint reports agreed byte for byte. The two builds reused the 292 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckFree` replay from an empty kernel environment. The latter took 20 minutes 37.55 seconds and exited with status 0. This is an author-side computational check.

There are 233 public names in the joint audit. They consist of 141 theorems, 83 definitions and nine abbreviations. Seven have no reported axioms, and the remaining reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `81c4a2ec57faa11bf8a87c7923c25abcf3fecb70d3bfcc7ca6903f2a010c1660`.
* [Parsed axiom output](axioms.json) has SHA256 `625a450ce041fff2bb823b69f37de7272bf2a3d81dfd40de943a1a9eedfd128e`.
* [Run record](VERIFIED.txt) has SHA256 `7d62e8ad076f80d7bf7faf34bbeeb546e09983531d0f913dc1c894e9e54e586b`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR` with the 260 base sources in module order under that directory and the 32 previous label sources under a sibling directory `check`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_label_free_20270101"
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
