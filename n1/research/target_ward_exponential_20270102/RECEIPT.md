# Reproducing the ordered substitution, null bands and reflection

The source snapshot is `6918a44058210b1390e2ecf4390368110dde54b7`. Its `n1/research/gap_theorem_432_20261230` tree is `f2b8fe3bf2212bc6f994ecf976db58cafbadff81`. The four Euclidean files and three [Step 16 inputs](../overlap_step16_lean_20261230/joint/TorusReconstruction.lean) are taken from this snapshot, as is [WardSectorJets.lean](../overlap_adjoint_20261205/WardSectorJets.lean). The 133 preceding modules from the four packets on enclosing tests, graded clusters, plane jets and contact jets are pinned through `7ecc941b891db2cf7d29bdb6c69ebcef4ad0dd87`. The complete source list and digests are in [upstream.tsv](upstream.tsv). The [mathematical source](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) has SHA256 `9fc2b199a2fb1bdfe694388f37025178a810706aaf86d223c07e7fc1a95316d6` at that snapshot.

## Recorded run

On x86-64 Linux the 42 proof modules and [CheckWardExponential.lean](CheckWardExponential.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. Both source builds of this packet started in empty directories and used the same 141 pinned upstream objects. The first output directory was excluded from the second build's search path. All 43 emitted objects and both reports agreed byte for byte. A separate `leanchecker -v --fresh CheckWardExponential` replay from an empty kernel environment passed in 20 min 28.04 s. This is an author-side computational check.

The 206 public names comprise 153 theorems, 48 definitions, three abbreviations and two structures. Each report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The [inventory](declarations.tsv) omits private and generated names. The joint entry imports the modules and queries the names.

* [Packet source order and hashes](MODULES.sha256) has SHA256 `01bde5079d731600ec14bb64443002ae547d0ddc265e66aa0c493983b63b96fc`.
* [Axiom output](axioms.json) has SHA256 `fd852dc13c3ff556d3e74fbdf94b43208d52d513ff00a5b34a9e03b70b31d754`.
* [Run record](VERIFIED.txt) has SHA256 `24f99326166367987d61c54824c87ea4ca07fbd049d91041d9fff8057ac571cc`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this environment.

## Reproduction

Run the verifier from the repository root. The first command checks all source pins and the declaration inventory. To compare a saved joint Lean log as well, supply `--audit LOG`. The recorded run checked the same sources on the build host using `--stock DIR` for the verified upstream tree. The preceding packets record their upstream checks separately. The warning-as-error setting applies to all new modules.

The second command below is an alternative that rebuilds all 141 donors and this packet in a new directory and replays the result. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_ward_exponential_20270102"
python3 -IB "$pkg/verify.py" --repo "$PWD"
python3 -IB "$pkg/verify.py" --repo "$PWD" --math "$MATH" --lean "$LEAN" \
  --rebuild "$(mktemp -d)/result"
```

The computational result covers the stated implications. The [physical inputs](PROOF.md) still require separate justification.
