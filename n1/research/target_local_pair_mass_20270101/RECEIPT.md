# Reproducing local occupation positivity and the raw window comparison

The upstream snapshot is `c841020fe6c15360d6b98dc1c8c52249acd657e7`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 358 sources in this repository and 99 in the assembled formal project. This includes the 423 dependencies and 30 proof modules of [the contact packet](../target_bilinear_contacts_20270101) and four Step 8 modules in [packet 103](../native_physical_referee_packet103_20261230) and [packet 104](../native_referee_linear_gaussian_packet104_20261230).

## Checks

On x86-64 Linux the 21 new proof modules and [CheckLocalPairMass.lean](CheckLocalPairMass.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 22 emitted objects and both joint reports agreed byte for byte. Both packet builds used 457 verified upstream objects. The four Step 8 sources were first elaborated in that order with the same flags and their source hashes and object hashes checked. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckLocalPairMass` replay from an empty kernel environment. The latter took 21 min 33.68 s and exited with status 0. This is an author-side computational check.

There are 71 public names in the joint audit. They consist of 58 theorems, 12 definitions and one abbreviation. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `e12aa9127fca3b9bfe3b6266dd3e8e6c780bc6db983c565e403e55edcd3ebc28`.
* [Parsed axiom output](axioms.json) has SHA256 `823eeacacfe10d22f65fca2b6b46dda1d5f24aeef21b34320180ca3eaa92df43`.
* [Run record](VERIFIED.txt) has SHA256 `086867b0e0ca0defc65b7fb716d1ac7812a35155b2c022299e92ecb34697d2e8`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR --extra PKG --centered DEP --coeff MASS --overlap ROW --force FORCE --ward WARD --bridge BARE --contact CONTACT --pairs PAIRS` with the first 260 pinned sources arranged by module name in `DIR` and the extra four `Paper` sources in `PKG`, together with the sources of `TargetCenteredSusceptibility` in `DEP`, `TargetMassCoefficients` in `MASS`, `TargetOverlapRow` in `ROW`, `TargetForceContacts` in `FORCE`, `TargetWardResponse` in `WARD`, the nine extra bare-array and transport modules in `BARE`, the contact modules in `CONTACT` and the four Step 8 sources in `PAIRS`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_local_pair_mass_20270101"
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
