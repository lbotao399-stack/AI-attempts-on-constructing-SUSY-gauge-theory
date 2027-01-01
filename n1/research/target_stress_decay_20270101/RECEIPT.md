# Reproducing the single-insertion stress estimate

The source snapshot is `6918a44058210b1390e2ecf4390368110dde54b7`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. All 51 [upstream Lean files](upstream.tsv) are in that tree. The [mathematical source](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) has SHA256 `9fc2b199a2fb1bdfe694388f37025178a810706aaf86d223c07e7fc1a95316d6` at that snapshot.

## Recorded run

On x86-64 Linux the 42 proof modules and [CheckStressDecay.lean](CheckStressDecay.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. Both source builds of this packet started in empty directories and used the same 51 pinned upstream objects. The first output directory was excluded from the second build's search path. All 43 emitted objects and both reports agreed byte for byte. A separate `leanchecker -v --fresh CheckStressDecay` replay from an empty kernel environment passed in 20 min 8.06 s. This is an author-side computational check.

The 175 public names comprise 134 theorems, 36 definitions and five structures. Each report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The [inventory](declarations.tsv) omits private and generated names. The joint entry imports the modules and queries the names.

* [Packet source order and hashes](MODULES.sha256) has SHA256 `60a3a41038b0b2c4836f388f9bf8dac5823f871ae95fa998eb5325ced569a7a6`.
* [Axiom output](axioms.json) has SHA256 `c3df758fda2aff20108d63e5ad3db5ec7866b656ea4fc31b7b7c65672c3cebad`.
* [Run record](VERIFIED.txt) has SHA256 `0bcd4269959426dab7f86c2fc1b3629b39fa3e82e0c1df4dd5086e48e78efe21`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this environment.

## Reproduction

Run the verifier from the repository root. The first command checks all source pins and the declaration inventory. To compare a saved joint Lean log as well, supply `--audit LOG`. The recorded run checked the same sources on the build host using `--stock DIR --native EXTRA` for an assembled donor tree and a separate root containing `Recon.Stmt.Fields` and `Recon.Proof.HeatSymm`.

The second command below is an alternative that rebuilds all 51 donors and this packet in a new directory and replays the result. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_stress_decay_20270101"
python3 -IB "$pkg/verify.py" --repo "$PWD"
python3 -IB "$pkg/verify.py" --repo "$PWD" --math "$MATH" --lean "$LEAN" \
  --rebuild "$(mktemp -d)/result"
```

The computational result covers the stated implications. The [physical inputs](PROOF.md) still require separate justification.
