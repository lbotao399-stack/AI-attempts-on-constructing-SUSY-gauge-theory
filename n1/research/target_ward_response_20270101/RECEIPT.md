# Reproducing the separated supersymmetry response and the column estimate

The upstream snapshot is `b989e63933a5e758179cbd9327619081d25d1a5a`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 292 sources in this repository and 99 in the assembled formal project. This includes all 26 proof modules of [the force and fermion packet](../target_force_contacts_20270101) on top of its 365 dependencies.

## Checks

On x86-64 Linux the 23 new proof modules and [CheckWardResponse.lean](CheckWardResponse.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 24 emitted objects and both joint reports agreed byte for byte. The two builds reused the 391 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckWardResponse` replay from an empty kernel environment. The latter took 20 min 46.80 s and exited with status 0. This is an author-side computational check.

There are 79 public names in the joint audit. They consist of 64 theorems and 15 definitions. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `ced62ddf87f9928e776fa71298971d73f66c07643faa827ef6cc3753e6b1275e`.
* [Parsed axiom output](axioms.json) has SHA256 `6fa4395802edff461059c3d8c6ce19a74edbf5c208ba78b11f4df24a3c6da299`.
* [Run record](VERIFIED.txt) has SHA256 `c88de9e11ab951cb192ec544050acc15e31c842a3e9d118ea6b3304f275f966b`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR --extra PKG --centered DEP --coeff MASS --overlap ROW --force FORCE` with the first 260 pinned sources arranged by module name in `DIR` and the extra four `Paper` sources in `PKG`, together with the sources of `TargetCenteredSusceptibility` in `DEP`, `TargetMassCoefficients` in `MASS`, `TargetOverlapRow` in `ROW` and `TargetForceContacts` in `FORCE`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_ward_response_20270101"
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
