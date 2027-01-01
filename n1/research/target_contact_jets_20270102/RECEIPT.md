# Reproducing the common coefficients and the diagonal distribution

The source snapshot is `6918a44058210b1390e2ecf4390368110dde54b7`. Its `n1/research/gap_theorem_432_20261230` tree is `f2b8fe3bf2212bc6f994ecf976db58cafbadff81`. The four Euclidean files and the three [Step 16 inputs](../overlap_step16_lean_20261230/joint/TorusReconstruction.lean) come from that snapshot. The original [WardSectorJets.lean](../overlap_adjoint_20261205/WardSectorJets.lean) was elaborated there without edits under Lean 4.32.0 (source SHA256 `617e9080b19400f9da768496193e37061c710a02102d39256c608cb3454237b4`). The 101 modules of the three preceding packets match `07419240d869578bc0a4c3d32ccb72360d9d603c`. The complete source list and digests are in [upstream.tsv](upstream.tsv). The [mathematical source](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) has SHA256 `9fc2b199a2fb1bdfe694388f37025178a810706aaf86d223c07e7fc1a95316d6` at that snapshot.

## Recorded run

On x86-64 Linux the 32 proof modules and [CheckContactJets.lean](CheckContactJets.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. Both source builds of this packet started in empty directories and used the same 109 pinned upstream objects. The first output directory was excluded from the second build's search path. All 33 emitted objects and both reports agreed byte for byte. A separate `leanchecker -v --fresh CheckContactJets` replay from an empty kernel environment passed in 21 min 12.75 s. This is an author-side computational check.

The 149 public names comprise 90 theorems, 49 definitions, five abbreviations and five structures. Each report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The [inventory](declarations.tsv) omits private and generated names. The joint entry imports the modules and queries the names.

* [Packet source order and hashes](MODULES.sha256) has SHA256 `edcca6cf3eb40a2910d6e7aa4a27e376955d1dfebad69cd47919ac332600a651`.
* [Axiom output](axioms.json) has SHA256 `4cd25d1ac48b8521bb5f28dbefd5e5f63113f6ca7ea617e08c1b2c27cf8a2b36`.
* [Run record](VERIFIED.txt) has SHA256 `da9a1a194db77ce947076ff3b58fec8b00821f12c75fb00f7cb295632b92f1e5`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this environment.

## Reproduction

Run the verifier from the repository root. The first command checks all source pins and the declaration inventory. To compare a saved joint Lean log as well, supply `--audit LOG`. The recorded run checked the same sources on the build host using `--stock DIR` for the verified upstream tree. Warning-as-error checks in prior packets are recorded in their individual receipts. The warning-as-error setting applies to all new modules.

The second command below is an alternative that rebuilds all 109 donors and this packet in a new directory and replays the result. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_contact_jets_20270102"
python3 -IB "$pkg/verify.py" --repo "$PWD"
python3 -IB "$pkg/verify.py" --repo "$PWD" --math "$MATH" --lean "$LEAN" \
  --rebuild "$(mktemp -d)/result"
```

The computational result covers the stated implications. The [physical inputs](PROOF.md) still require separate justification.
