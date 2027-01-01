# Reproducing the centered force identities and fermion contact estimate

The upstream snapshot is `d471540715fbb1a887fa45e4257e74779a942261`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. [upstream.tsv](upstream.tsv) pins 266 sources in this repository and 99 in the assembled formal project. This includes all 31 proof modules of [the stored-link derivative packet](../target_overlap_row_20270101) on top of its 334 dependencies.

## Checks

On x86-64 Linux the 26 new proof modules and [CheckForceContacts.lean](CheckForceContacts.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. A second build started in an empty packet directory with the first packet's objects excluded from the search path. All 27 emitted objects and both joint reports agreed byte for byte. The two builds reused the 365 verified upstream objects. The joint run also verified the pinned inputs before and after a separate `leanchecker -v --fresh CheckForceContacts` replay from an empty kernel environment. The latter took 20 min 52.88 s and exited with status 0. This is an author-side computational check.

There are 79 public names in the joint audit. They consist of 62 theorems and 17 definitions. All reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The inventory omits private and generated names. The import file only imports and queries.

* [Source order and hashes](MODULES.sha256) has SHA256 `f3e7d28b416abd61095d2555d676b6ae37f92e3dc5d057c6b69b61dc095430ec`.
* [Parsed axiom output](axioms.json) has SHA256 `73c8f113a5d3a4c52c33cbe52091b109bfc4a910c2c934d87fdd4777a97b0df2`.
* [Run record](VERIFIED.txt) has SHA256 `6a8f66c3667ecc9fad982c5703dc185a58c2ce8de2a8d0edcb2cdb50255e08ab`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this build environment.

## Reproduction

I checked the entire source list using `--stock DIR --extra PKG --centered DEP --coeff MASS --overlap ROW` with the first 260 pinned sources arranged by module name in `DIR` and the extra four `Paper` sources in `PKG`, together with the sources of `TargetCenteredSusceptibility` in `DEP`, `TargetMassCoefficients` in `MASS` and `TargetOverlapRow` in `ROW`. The option `--audit LOG` compares the joint Lean output with the saved report. Without external sources the verifier checks the repository side only.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_force_contacts_20270101"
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
