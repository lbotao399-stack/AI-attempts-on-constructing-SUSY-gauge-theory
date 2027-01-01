# Reproducing the stored-link derivative and its two-slot application

The upstream snapshot is `f1e28f1ec186cfaca1361868f8a3976617406df0`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 235 sources in this repository and 99 in the assembled formal project. This includes all 39 proof modules of [the mass coefficients packet](../target_mass_coefficients_20270101) on top of its 295 dependencies.

## Checks

On x86-64 Linux the 31 new proof modules and [CheckOverlapRow.lean](CheckOverlapRow.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 32 emitted objects and both joint reports agreed byte for byte. The two builds reused the 334 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckOverlapRow` replay from an empty kernel environment. The latter took 20m40.21s and exited with status 0. This is an author-side computational check.

There are 112 public names in the joint audit. They consist of 91 theorems and 21 definitions. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `0e5fc9f89d6179c8d67adad8ee7a8317370bf692b3ff44e599ed1a81b807f04f`.
* [Parsed axiom output](axioms.json) has SHA256 `c25efb1ddd7c80eb6f465cc0abbc81f856879c3230db4afbc64c041e86c94d21`.
* [Run record](VERIFIED.txt) has SHA256 `a10c9c02c14ef63d7aa38a81625b93daef6f7aa50d70327a80b855dc821fb882`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR --extra PKG --centered DEP --coeff MASS` with the first 260 pinned sources arranged by module name in `DIR` and the extra four `Paper` sources in `PKG`, together with the sources of `TargetCenteredSusceptibility` in `DEP` and `TargetMassCoefficients` in `MASS`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_overlap_row_20270101"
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
