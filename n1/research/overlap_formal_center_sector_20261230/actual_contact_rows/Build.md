# Reproduction and declaration boundaries

## Pinned inputs

[Source hashes and package revisions](pins.json) · [Prior client in Library, 4,343 Base64 lines](https://chatgpt.com/api/library/files/libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740/download)

| Source | Commit | Tree |
|---|---|---|
| [Main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Port P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| Previous `actual_pf_client` | `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `f5989d6302e7c8907ecfb4755ef3afe4f1668192` |
| Its fixed-row `pfaffian` dependency | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | `107c3cb5267cb9b1d944ebf92c5cbbdc157573cf` |

The previous client ZIP SHA-256 is `b34d228a5a2df4b64424c4ff481730f74342217605b6b409577f91e96291bf0d`. It includes the earlier dependency ZIP. The local read used successive 500-line Library text windows, checked contiguous line numbers and alphabet, joined them and decoded the exact pinned bytes. Its internal receipt and all lane files are checked by [replay.py](replay.py). P's assembled source-only tree with 16,547 files is `c7e69ac4ebaedb01cbee8e89bdcf4886e12ee671`. The manifest SHA-256 is `357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826`, with Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997`.

I read issues #1655 and #907. A read-only refresh during this lane at 01:49 UTC on December 30, 2026 returned main `373b9d492b2b61ca2f368438e932fe07c28f9c23` and PR #1639 head `8757e63716e14272c5301d99d98d2c37ea8e71e3`. Only COORDINATION and the research index changed among the 21 recorded main inputs. All claims and replay here retain P and the original main pin. The exact branch command was

```sh
git worktree add -b local-1655-actual-contact-rows /workspace/scratch/issue1655-contact 2132234d97c878a75827fbc268fe8642d228f42d
```

## Assemble and reproduce

The machine retained a previously checked disposable assembly in `/tmp/ftboot`. To recreate, use a fresh directory with `REPO` pointing to a clone that has P. The donor must be clean at its pin. These commands describe the original preparation. Install the official Linux Lean archives in that directory. Their SHA-256 digests are `6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe` for 4.19.0 and `fca846f3588724a38ad19ee40292c67cb7438d7555903372e3308eef795ba516` for 4.32.0.

```sh
git init -q donor
git -C donor fetch --depth 1 --no-tags https://github.com/yang-mills-group/OpenAI-chiral-20261115.git 986dd35e0c0c930b90b0cd5886fb066ff7126be0
git -C donor checkout --detach FETCH_HEAD
git -C "$REPO" archive f16318c1a7f9c442db24e901d70bd5e6a54a14a5 formal | tar -xf -
python3 -I formal/port.py assemble donor project
export PATH="$PWD/lean-4.32.0-linux/bin:$PATH"
cd project
```

Use the prior client's `RUN.md` shallow checkout recipe for the nine manifest packages. Keep the original manifest. Its 4.32 version is a real dependency. A consolidated equivalent of the successful staged Mathlib builds follows.

```sh
LEAN_NUM_THREADS=4 lake build Mathlib.Data.Matrix.Mul Mathlib.Data.Fintype.Powerset \
 Mathlib.LinearAlgebra.Matrix.Defs Mathlib.Algebra.Module.LinearMap.Defs \
 Mathlib.Data.Nat.Factorial.Basic Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Finset.Basic \
 Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Complex.Basic Mathlib.Tactic.Ring \
 Mathlib.LinearAlgebra.Matrix.Notation Mathlib.Tactic.FinCases \
 Mathlib.Algebra.Polynomial.Eval.Defs Mathlib.Algebra.Polynomial.Eval.Coeff \
 Mathlib.Algebra.Polynomial.Roots
```

From the added lane with `lean` at 4.32.0 on PATH, run the following. Replace absolute paths as appropriate. The second argument is the prior client, supplied either as a ZIP or the indicated text. In an extracted lane outside a main checkout also pass `--base /path/to/main-pin`. The two final arguments check additional donor and port files.

```sh
python3 -I -B -u replay.py /tmp/ftboot/project /tmp/contact/pf.b64.txt /tmp/ftboot/lean-4.19.0-linux/bin/lean --donor /tmp/ftboot/donor --port /tmp/ftboot
```

The driver stages the original three supplier modules and 13 finite client modules into a temporary directory. It verifies the original client's dependency pins, tracked package state, and the selected file SHA-256 values. It generates `PFSlice.lean` only in temporary storage with that client's unchanged `slice.py`. No donor source, generated declaration body, oleans or caches are included in this lane. It then compiles our modules with `lean -j1 -DwarningAsError=true`, generates the complete theorem audit and runs `python3 -I -B contact_checks.py`. The standalone matching derivative module has an additional 4.19.0 replay. The rest use 4.32.0.

## Exactly which bridge was checked

* [P's spin/gamma source location in the donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L10-L34), assembled `Matter/Rep` 29 and `Matter/Pair` 23 supply the slot types, spin intertwiner, grading and symmetric color pairing. P changes the matter declarations. Use P's assembled bytes. The selected path also uses `Operator/Basic` 19, `Fock/Coord` 12, 15, 25–26 and `Fock/Pairs` 13–14. The generated input hash is `f12d42f59b934c483e733feb48a6508909c91b9b675cda4d72d248cc4faecb79`.
* `Actual1655.Slice.pinned_put`, `pinned_coupl`, `pairing_match` and `pinned_top` are reused verbatim as theorems. [Inverse.lean](Inverse.lean) proves $(-C)C=1$ via all twelve local slot partners. [PinnedContact.lean](PinnedContact.lean) uses `insertRows put false (raw coupl ...)`, including the positive matrix powers. It discharges the callback for every fixed ordered word, then [Client.lean](Client.lean) applies the physical normal recursion at every mass. `Sᵀ K = K S` remains the selected-mode hypothesis on the supplied Wilson sign. The assignment $b=N^4$, even side, and all four AP shifts are external to that hypothesis. `port_orientation` checks the actual equal-even mass-one vacuum sign.
* **Full imports remain unverified here.** [YMHook.lean.in](YMHook.lean.in) is a separate candidate for `Actual1655.Physical.massMatrix` and `Actual1655.inserted false`. It is intended to transport `physicalFrame U` and the original `Fock.pf` through the prior client's `pencil`, `insertion_coefficient` and `original_column`, under the represented `PlaqBound matter U (1/60)`. Never import `PFSlice` in this path. The earlier cache request reached HTTP 403 and this lane stopped the large direct build early to prioritize the selected declaration proof. The previous client's direct verification is its own receipt. In an already built complete P project run the above driver with `--direct` to exercise the new hook. The required additional Lake targets are `YM.CF.Fock.Laplace YM.CF.Lattice.Slow YM.CF.Lattice.Overlap YM.CF.Lattice.Anti YM.CF.Matter.Mass`. There is no shared-project edit.

## Credits

OpenAI Codex `/root` implemented the operator and contact matching proof, moving and fixed-row calculus, ordinary all-order assembly, kernel, band and source interfaces and packaging. `/root/bootstrap` built the pinned prerequisites and supplied the Bernstein and finite-difference lemmas adapted in `AllOrders.lean`. `/root/flat` supplied the exact symbolic tests. `/root/gf2` independently checked signs by translation, ran extra adversarial cases and audited the specified modules. These are separate same-model AI checks, without an external human or cross-family sign-off. The requested variant was GPT-6.3-Astra. The runtime identifies itself as GPT-6-based Codex without an independently verifiable subvariant.

## Verification record

The previous client and this lane both use the same official Lean 4.32.0 executable. The first build target `YM.CF.Fock.PfMinor` was stopped early when the preceding archive identified the actual finite modules. That unsuccessful attempt is excluded from the theorem counts. The initial Roots build was interrupted to prioritize matrix notation, then resumed to completion. The five completed source builds reported 1,019, 1,180, 1,213, 1,254 and 1,441 jobs on overlapping Lake graphs. The following SHA-256 values fingerprint the full scratch logs, which are omitted from the compact packet.

| Last target or group | SHA-256 |
|---|---|
| Finite imports through `Mathlib.Tactic.Ring` | `914421a48c4feaa89af41fbe67cdaaae784e1b1b77c3516fb0a63fe20fdc17f9` |
| `Mathlib.Algebra.Polynomial.Eval.Defs` | `0cc370d1ac011ec69cac907b365e2eef7701384ddde62ac08fe0be54ca867d54` |
| Matrix notation and FinCases | `e7f8e7cf2ef2a726d68cf32d5d4f18f894110ce2387a1bbb2d1509d2e40c75e5` |
| `Mathlib.Algebra.Polynomial.Eval.Coeff` | `7042d1cbee24978710878343657c8a4b45b465189fcae1eef81eb21c4b906946` |
| `Mathlib.Algebra.Polynomial.Roots` | `a83a83537fb905bf5124724ae17b3d0736de844e1416f45e0eac7e1dd94382f0` |

During development, sign and power rewrites needed explicit exponent grouping. The polynomial adapter initially failed to rewrite under an unapplied lambda. Simplification and a local proof of infinitude of ℂ resolved the remaining elaboration requirements. No proof checker is disabled. The driver was first run with `--finite-core`, then with the full command above in a fresh directory. [replay.txt](replay.txt) records the latter actual stdout. Its axiom check covers every top-level theorem in the 14 supplied Lean modules. The five 4.19 theorems are a subset of the 110 checked at 4.32. Prior client and generated declaration checks are counted separately. This packet makes no change to the previous lane or to any shared formal or paper path.
