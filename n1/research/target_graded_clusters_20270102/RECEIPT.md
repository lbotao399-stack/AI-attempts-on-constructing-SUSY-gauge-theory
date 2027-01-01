# Reproducing the ordered connected bound and the box moments

The source snapshot is `6918a44058210b1390e2ecf4390368110dde54b7`. Its `n1/research/gap_theorem_432_20261230` tree is `f2b8fe3bf2212bc6f994ecf976db58cafbadff81`. The four Euclidean donors come from that tree. Three Step 16 donors come from `n1/research/overlap_step16_lean_20261230/joint` at the same snapshot. The 40 modules from [the enclosing test](../target_enclosing_test_20270102/README.md) match commit `46debee0e6af33c0d31c345e7081710d8d5019ee` with module manifest `98ebe9ec567cb22b8631b1a736deebb14139a7718ba2078bb5f6e111faee8182`. The complete source list and digests are in [upstream.tsv](upstream.tsv). The [mathematical source](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) has SHA256 `9fc2b199a2fb1bdfe694388f37025178a810706aaf86d223c07e7fc1a95316d6` at that snapshot.

## Recorded run

On x86-64 Linux the 31 proof modules and [CheckGradedClusters.lean](CheckGradedClusters.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. Both source builds of this packet started in empty directories and used the same 47 pinned upstream objects. The first output directory was excluded from the second build's search path. All 32 emitted objects and both reports agreed byte for byte. A separate `leanchecker -v --fresh CheckGradedClusters` replay from an empty kernel environment passed in 19 min 54.21 s. This is an author-side computational check.

The 128 public names comprise 87 theorems, 37 definitions and four abbreviations. Each report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The [inventory](declarations.tsv) omits private and generated names. The joint entry imports the modules and queries the names.

* [Packet source order and hashes](MODULES.sha256) has SHA256 `027dc78ff23819cfbaadb5b6ec638c5affa071214e30ba9368c58521cec9d6f8`.
* [Axiom output](axioms.json) has SHA256 `e6bd628e92720016344be7f4cb2a608f4b4013e660facde5e01d1b512b05b068`.
* [Run record](VERIFIED.txt) has SHA256 `ce401dcd37e75779459679c2d60b0448ee4a0aab4ad67e1f50075cbca8188e65`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this environment.

## Reproduction

Run the verifier from the repository root. The first command checks all source pins and the declaration inventory. To compare a saved joint Lean log as well, supply `--audit LOG`. The recorded run checked the same sources on the build host using `--stock DIR` for the verified upstream tree. Donor warnings are allowed during reproduction. The warning-as-error setting applies to all new modules.

The second command below is an alternative that rebuilds all 47 donors and this packet in a new directory and replays the result. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_graded_clusters_20270102"
python3 -IB "$pkg/verify.py" --repo "$PWD"
python3 -IB "$pkg/verify.py" --repo "$PWD" --math "$MATH" --lean "$LEAN" \
  --rebuild "$(mktemp -d)/result"
```

The computational result covers the stated implications. The [physical inputs](PROOF.md) still require separate justification.
