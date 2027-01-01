# Reproducing the occupation expansion of the centered mass

The upstream snapshot is `869b49a68bf6b573554fedcc0d04a658b9bebb1c`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 404 sources in this repository and 99 in the assembled formal project. These include the 423 dependencies and 30 proof modules of [the contact packet](../target_bilinear_contacts_20270101) and four Step 8 modules in [packet 103](../native_physical_referee_packet103_20261230) and [packet 104](../native_referee_linear_gaussian_packet104_20261230). The remaining inputs are the 21 proof modules for [local pair positivity](../target_local_pair_mass_20270101) and the 25 modules for [distinct contacts](../target_distinct_pair_contacts_20270101).

## Checks

On x86-64 Linux the 22 new proof modules and [CheckOccupationCoefficients.lean](CheckOccupationCoefficients.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 23 emitted objects and both joint reports agreed byte for byte. Both packet builds used 503 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckOccupationCoefficients` replay from an empty kernel environment. The latter took 21 min 33.87 s and exited with status 0. This is an author-side computational check.

There are 84 public names in the joint audit. They consist of 70 theorems and 14 definitions. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `2901d834c106257f2604cd1e925f5932bd72918b0235afff4f0c37c48b08047d`.
* [Parsed axiom output](axioms.json) has SHA256 `97d53a28dd3cc55b73f69556c240e92529f73c78b2e61825ea4539185ec1c1c9`.
* [Run record](VERIFIED.txt) has SHA256 `0b68be56aba4dac4bb891aa84b286fe0ac4461e01d89e29d3c9170d553b642c6`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR --extra PKG --centered DEP --coeff MASS --overlap ROW --force FORCE --ward WARD --bridge BARE --contact CONTACT --pairs PAIRS --local LOCAL --distinct DISTINCT` with the first 260 pinned sources arranged by module name in `DIR` and the extra four `Paper` sources in `PKG`, together with the sources of `TargetCenteredSusceptibility` in `DEP`, `TargetMassCoefficients` in `MASS`, `TargetOverlapRow` in `ROW`, `TargetForceContacts` in `FORCE`, `TargetWardResponse` in `WARD`, the nine extra bare-array and transport modules in `BARE`, the contact modules in `CONTACT` and the four Step 8 sources in `PAIRS`. The local pair proof sources are in `LOCAL` and the distinct-slot sources in `DISTINCT`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_occupation_coefficients_20270101"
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
