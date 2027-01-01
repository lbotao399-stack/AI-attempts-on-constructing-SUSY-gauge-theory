# Reproducing the finite magnetic positivity proof

The upstream snapshot is `4adef1e53c35a28c1d3fcdcfb2923e1d58246c7b`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 184 sources in this repository and 95 in the assembled formal project. This includes the original schedules and the Step 3 and twisted-vacuum proofs, and the 19 imports from #2876 through `Strip`.

## Checks

On x86-64 Linux the 23 new proof modules and [CheckMagnetic.lean](CheckMagnetic.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 24 emitted objects and both joint reports agreed byte for byte. The two builds reused the 279 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckMagnetic` replay from an empty kernel environment. The latter took 20 min 37.94 s and exited with status 0. This is an author-side computational check.

There are 75 public names in the joint audit. They consist of 63 theorems and 12 definitions. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `18f188cfc58bb9e068ef5ab612b10a6d36178616c5d6a63dbbd2d664e7037057`.
* [Parsed axiom output](axioms.json) has SHA256 `48e0d688b4dc558b85c81c9c0e73a2b9622a17a13366c55b11dda8f450ea69d5`.
* [Run record](VERIFIED.txt) has SHA256 `bde8ae205e013967819e96f1738c4980fe0f4ccd078f5d8239a72b973f71dc7f`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR --continuation PKG` with the first 260 pinned sources arranged by module name in `DIR` and the 19 continuation sources in `PKG`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_magnetic_support_20270101"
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
