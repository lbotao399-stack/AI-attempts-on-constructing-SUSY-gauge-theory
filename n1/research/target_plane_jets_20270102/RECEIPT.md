# Reproducing the conserved-plane derivatives and incident pullbacks

The source snapshot is `6918a44058210b1390e2ecf4390368110dde54b7`. Its `n1/research/gap_theorem_432_20261230` tree is `f2b8fe3bf2212bc6f994ecf976db58cafbadff81`. The four Euclidean donors and the three [Step 16 inputs](../overlap_step16_lean_20261230/joint/TorusReconstruction.lean) are taken from this snapshot. The other 71 proof modules match the [enclosing](../target_enclosing_test_20270102/README.md) and [graded](../target_graded_clusters_20270102/README.md) packets at `0b1d945ac25a87e048741fe5ec28e5e268666c1a`. The complete source list and digests are in [upstream.tsv](upstream.tsv). The [mathematical source](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) has SHA256 `9fc2b199a2fb1bdfe694388f37025178a810706aaf86d223c07e7fc1a95316d6` at that snapshot.

## Recorded run

On x86-64 Linux the 30 proof modules and [CheckPlaneJets.lean](CheckPlaneJets.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. Both source builds of this packet started in empty directories and used the same 78 pinned upstream objects. The first output directory was excluded from the second build's search path. All 31 emitted objects and both reports agreed byte for byte. A separate `leanchecker -v --fresh CheckPlaneJets` replay from an empty kernel environment passed in 19 min 52.58 s. This is an author-side computational check.

The 142 public names comprise 94 theorems, 44 definitions and four abbreviations. Each report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The [inventory](declarations.tsv) omits private and generated names. The joint entry imports the modules and queries the names.

* [Packet source order and hashes](MODULES.sha256) has SHA256 `1ba075acdca8dc76afc9cb2bd6683c1e7c3c26bc7e607bbf543431f3e375e9f6`.
* [Axiom output](axioms.json) has SHA256 `92ce473d200c78390984d91456c497989580ea2a953231f742a35149107ea737`.
* [Run record](VERIFIED.txt) has SHA256 `aa062e31863a8ba6d748ee6c6dd9822dfa4fd5abb6759f70d3206cd3280da33d`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this environment.

## Reproduction

Run the verifier from the repository root. The first command checks all source pins and the declaration inventory. To compare a saved joint Lean log as well, supply `--audit LOG`. The recorded run checked the same sources on the build host using `--stock DIR` for the verified upstream tree. Warnings in earlier donors are permitted. The warning-as-error setting applies to all new modules.

The second command below is an alternative that rebuilds all 78 donors and this packet in a new directory and replays the result. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_plane_jets_20270102"
python3 -IB "$pkg/verify.py" --repo "$PWD"
python3 -IB "$pkg/verify.py" --repo "$PWD" --math "$MATH" --lean "$LEAN" \
  --rebuild "$(mktemp -d)/result"
```

The computational result covers the stated implications. The [physical inputs](PROOF.md) still require separate justification.
