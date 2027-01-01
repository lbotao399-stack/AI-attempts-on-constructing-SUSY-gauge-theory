# Reproducing the stress transfer estimates

The source snapshot is `8f32209d063c7bc294085a3cdd08cdcd20ff79d9`. Its `n1/research/target_reconstruction_20261230` tree is `4fec4146cc4a385c7ce7b3372f98642fab95ab4f`. The [source list](upstream.tsv) uses 53 files in that tree and 42 from `target_stress_decay_20270101`, tree `d563d7ea7fa316e3e65ca00d0472c8255eaf3709`. The [mathematical source](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md) has SHA256 `9fc2b199a2fb1bdfe694388f37025178a810706aaf86d223c07e7fc1a95316d6` at that snapshot.

## Recorded run

On x86-64 Linux the 36 proof modules and [CheckStressTransfer.lean](CheckStressTransfer.lean) were elaborated with Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, using `-j1 --trust=0 -DwarningAsError=true`. Both source builds of this packet started in empty directories and used the same 95 pinned upstream objects. The first output directory was excluded from the second build's search path. All 37 emitted objects and both reports agreed byte for byte. A separate `leanchecker -v --fresh CheckStressTransfer` replay from an empty kernel environment passed in 20 min 18.66 s. This is an author-side computational check.

The 148 public names comprise 108 theorems and 40 definitions. Each report uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The [inventory](declarations.tsv) omits private and generated names. The joint entry imports the modules and queries the names.

* [Packet source order and hashes](MODULES.sha256) has SHA256 `36ae833114dd27bab2cc10f16b7730952d416461764df6e901000eb02c12a148`.
* [Axiom output](axioms.json) has SHA256 `ade35dbe1ea7d9ccc5a88881150549080c8a077eb19fb657a678ba1c69955aac`.
* [Run record](VERIFIED.txt) has SHA256 `ea600b545326fbdc7401b581c34d9221d1ac07d5bb227748d7a6d57bfb5840e6`. It includes hashes of [packet objects](outputs.sha256) and [upstream objects](upstream-objects.sha256). Object hashes document this environment.

## Reproduction

Run the verifier from the repository root. The first command checks all source pins and the declaration inventory. To compare a saved joint Lean log as well, supply `--audit LOG`. The recorded run checked the same sources on the build host using `--stock DIR --native EXTRA --tests PRESENT --decay PRIOR` for the assembled donor tree, its separate reconstructions of `Recon.Stmt.Fields` and `Recon.Proof.HeatSymm`, the two `D4Bridge` test modules and the previous stress packet.

The second command below is an alternative that rebuilds all 95 dependencies and this packet in a new directory and replays the result. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_stress_transfer_20270102"
python3 -IB "$pkg/verify.py" --repo "$PWD"
python3 -IB "$pkg/verify.py" --repo "$PWD" --math "$MATH" --lean "$LEAN" \
  --rebuild "$(mktemp -d)/result"
```

The computational result covers the stated implications. The [physical inputs](PROOF.md) still require separate justification.
