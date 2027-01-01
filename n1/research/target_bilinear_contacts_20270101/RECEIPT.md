# Reproducing the local bilinear reading and the first mass correction

The upstream snapshot is `ef028f1aa341545b6f1ce88d8b82fdaa1d67f859`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 324 sources in this repository and 99 in the assembled formal project. This includes the 391 dependencies and 23 proof modules of [the response packet](../target_ward_response_20270101) together with six additional bare-array and three additional [transport](../target_bare_transport_20270101) modules.

## Checks

On x86-64 Linux the 30 new proof modules and [CheckBilinearContacts.lean](CheckBilinearContacts.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 31 emitted objects and both joint reports agreed byte for byte. The two builds reused the 423 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckBilinearContacts` replay from an empty kernel environment. The latter took 20 min 40.71 s and exited with status 0. This is an author-side computational check.

There are 119 public names in the joint audit. They consist of 90 theorems, 28 definitions and one abbreviation. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `6510fd95fb471fc96fb4015df92e4c7d0ddb9915b41c2c5c5e34b85799c5fa74`.
* [Parsed axiom output](axioms.json) has SHA256 `a73d49bcdf3ca4920f31322d49187a5ebf3924c85d2fc614d194c4e9ed4afe94`.
* [Run record](VERIFIED.txt) has SHA256 `8e267175c6586d86b921bcea892499ef2b11c10fbc6aa215ee5165e140a57f31`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR --extra PKG --centered DEP --coeff MASS --overlap ROW --force FORCE --ward WARD --bridge BARE` with the first 260 pinned sources arranged by module name in `DIR` and the extra four `Paper` sources in `PKG`, together with the sources of `TargetCenteredSusceptibility` in `DEP`, `TargetMassCoefficients` in `MASS`, `TargetOverlapRow` in `ROW`, `TargetForceContacts` in `FORCE`, `TargetWardResponse` in `WARD` and the nine extra bare-array and transport modules in `BARE`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_bilinear_contacts_20270101"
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
