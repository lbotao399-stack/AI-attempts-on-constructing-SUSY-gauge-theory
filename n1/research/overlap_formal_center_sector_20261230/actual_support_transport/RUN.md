# Reproduction and review

[Main result and limits](README.md) · [Inputs](pins.json) · [Offline verifier](replay.py) · [Recorded run](replay.txt)

## Scope and versions

Task `overlap-formal-center-sector-20261230`, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), `adjoint_overlap`, D11/A09 finite supplier. [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907) and [#936](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/936) are earlier D11 work. The maintainer owns [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639). The first missing inputs to the original ordered client were the represented cap from corrected gauge support and the actual source basis. Only `n1/research/overlap_formal_center_sector_20261230/actual_support_transport/` changes on `local/1655-support-transport`. The ZIP's `RECEIPT.json` supplies the exact output commit, tree, lane tree, blobs and incremental bundle. The bundle requires the main basis below.

| Input | Commit | Tree |
|---|---|---|
| [Main basis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [Frozen port P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [November donor D](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [Later port L](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8757e63716e14272c5301d99d98d2c37ea8e71e3/formal) | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |
| Prior `actual_pf_client` | `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `f5989d6302e7c8907ecfb4755ef3afe4f1668192` |
| Underlying `pfaffian` | `b052ad2d600422a39d28ff89a068b74c13c8c0de` | `107c3cb5267cb9b1d944ebf92c5cbbdc157573cf` |

The direct parent of the new commit is the main basis. The other lanes are **external dependencies**. Use `Issue1655-actual-pf-e3e62d0e2e.zip`, SHA-256 `b34d228a5a2df4b64424c4ff481730f74342217605b6b409577f91e96291bf0d`. The Library ZIP is `libfile_fde3_f-222f732fe52c8191941ae631fd9443d7_ac4d8ffdf50881918bae4c0128691740`. Its recoverable ASCII Base64 is `libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740`. Decode with `base64 --decode` if needed. The lane tree is `d1a5c4b42af495e04ef8d6f9eb4520ed3ac68207`. That packet already contains the exact supplier ZIP under `dependencies/pfaffian.zip`, SHA-256 `ba81f9980e1c22fcfdd7ca7e8575d2dc829b3174a9fa7dddcba015071a8ba1bd`, lane tree `32c76aa8c37427a9606dbdf83c8e3dfc2ae71874`. No upstream donor source, build products or secrets are distributed.

Read-only GitHub and Git readback on 2026-12-30 found #1655 open under Renko6626. Initial main `00127d9dee63e326ffd064cd3e2f9d3d77dc93bc` advanced to `65625ed4d8b970d8d785778065b49f3aa0ce8c2f`, tree `d598feecef223632c113954c63b271fdd2a9fb92`. [PR #1791](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1791) integrated the reviewed first-wave suppliers from #1788. The `pfaffian` subtree matches the pin above. The final readback had neither `actual_pf_client` nor `actual_support_transport`. Among the thirteen base hashes only `COORDINATION.md` and the generated research index differed. The named regulator and D11 inputs were unchanged. The owner PR still pointed to L. All 39 selected YM files and the three metadata files agree between assemblies P and L. The replay uses **P**. No assertion is made about the rest of L.

## Source interfaces

Paths here refer to the assembled P project at the hashes in `pins.json`. The prior packet also records the D and L comparison files. These are the declaration boundaries relevant to this extension.

| Assembled source | Connection |
|---|---|
| `YM/Gauge/MatrixGroup.lean:194–200` and `YM/Lattice/Path.lean:84,103` | `probHaar` with its probability instance, `square` and `travel` on periodic links. |
| `YM/CF/Matter/Rep.lean:27–31,79–130`, `Pair.lean:23`, `Mass.lean:38` | Fundamental two, three symmetric coordinates, one replica, `rt`, `each`, `triple`, `matter`, port pairing and `central_matter`. The faithful chiral SU(5) donor's color action cannot replace this one. |
| `YM/CF/Operator/Blocks.lean:92–105`, `Gap.lean:39–48,217`, `Series.lean:37–44,72–95` | Replica norm, Kronecker multiplication, `WilsonFrame.H` and `bounded`, `Safe`, `Safe.good` with $511/512$, and continuity of the sign series. `Safe.bound` alone gives 16. The bound 13 comes from `WilsonFrame.bounded`. |
| `YM/CF/Lattice/Cliff.lean:34,56–66`, `Frame.lean:27–72,90,120`, `Anti.lean:67`, `Overlap.lean:52` | Charge, signed shifts and spin matrices, `PlaqBound` and `band`, all four `anticut` positions and half-overlap. |
| `YM/CF/Fock/Pairs.lean:23,42,55`, `Quant.lean:60`, `Grade.lean:45`, `Volume.lean:32`, `Laplace.lean:34–35` | Continuity, `pair_cov`, `paired_vac`, `quant_create`, `quant_grade`, `volume`, `pf`, `pf_spread`. |
| Prior `Direct.lean`, `Wilson.lean`, `LatticeClient.lean` and `LinkSigns.lean` | Original ordered creation client, charge skewness, site/spin/color equivalence and four AP cuts. `original_input` consumes the actual Laplace expansion. `adjoint_client` still has the explicit cap argument. This lane supplies it. |

## Offline replay

The official Lean 4.32.0 Linux toolchain commit is `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. Mathlib is `81a5d257c8e410db227a6665ed08f64fea08e997`. The other eight packages are pinned in `pins.json` and P's manifest. The target here is the original YM 4.32 interface. There is no 4.19 compatibility claim. Python 3.12.14 and SymPy 1.14.0 were used.

This run reused the exact original source-built graph from `actual_pf_client`. It ran no network dependency update or cache substitution. For a clean bootstrap, the prior packet's `RUN.md` contains the exact project assembly, manifest check, package checkout commands, official Lean archive digest, cache failures and bounded source builds. With already authorized local checkouts at D, P and L the assembly step is as follows, using fresh destinations. The second assembly is needed only for the optional comparison.

```sh
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
python3 -I /tmp/frozen1655/formal/port.py assemble /tmp/donor1655 /tmp/assembled1655
python3 -I /tmp/formal/port.py assemble /tmp/donor1655 /tmp/new1655
```

Prepare the manifest packages at the pinned revisions as in the prior instructions. The principal source targets in `/tmp/assembled1655` include the following. The Bochner import was already compiled in this graph.

```sh
LEAN_NUM_THREADS=2 lake build YM.CF.Fock.Laplace YM.CF.Lattice.Slow \
  YM.CF.Lattice.Overlap YM.CF.Lattice.Anti YM.CF.Matter.Mass \
  Mathlib.MeasureTheory.Integral.Bochner.Set
```

For the exact replay from this lane, the following command was run. Use your corresponding absolute paths. `--base` is the checkout at the main basis or at the delivered commit with unchanged inputs. `--port` is P. `--later` is the assembled L. These three and `--donor` are extra file-hash comparisons. The two positional arguments are required.

```sh
cd /workspace/transport1655/n1/research/overlap_formal_center_sector_20261230/actual_support_transport
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
python3 -I -B -u replay.py /tmp/assembled1655 /workspace/scratch/Issue1655-actual-pf-e3e62d0e2e.zip \
  --base /workspace/transport1655 --donor /tmp/donor1655 --port /tmp/frozen1655 \
  --later /tmp/new1655 > /tmp/transport-replay.log 2>&1
cmp /tmp/transport-replay.log replay.txt
```

`replay.py` checks the dependency ZIP digest and CRC, pinned receipt, hashes and sizes before loading the sibling verifier. That verifier checks the underlying supplier ZIP, Lean version, selected project file bytes, Git package heads and tracked changes. The readback commits document coordination history. They are not extra build inputs. The toolchain and prebuilt third-party and YM objects are trusted. To avoid relying on previously built objects use a fresh assembly and source build. This is an individual module replay, with no whole-port build claim.

Each supplier, sibling dependency and new module is compiled in dependency order with `LEAN_NUM_THREADS=1` and `lean -j1 -DwarningAsError=true -o <fresh-object> <module>.lean`. The search path is constructed from fresh temporary objects and the assembled project's build directories. No manual dependency declarations or fallback slices enter the replay. The three original supplier modules compile silently. The seventeen additional sibling modules give 168 checked axiom reports. The eleven new modules give **146 reports for 143 public and three private theorems**. Each report is checked against the allowlist `propext`, `Classical.choice`, `Quot.sound`. The log includes every new report and hashes of the earlier module outputs. The full log SHA-256 is `0d7d552e9cf8831e1214927c558169f23b9f0d955eedc875cbd36b2dbea148ce`.

## Exact checks, failed approaches and review

`python3 -I -B check.py` checks free matrix entries, the normalized Lie pairing, both center lifts and seam signs, forward and backward color hops and an independent Pfaffian expansion. For a unit quaternion and $f=\lVert\pm U-I\rVert$, the symbolic Gram calculation gives $\lVert\mathrm{Ad}(U)-I\rVert^2=f^2(4-f^2)$ and `57599/207360000` at $f=1/120$. This sharper formula is a symbolic calculation. Lean proves the required factor-two bound directly. The Lie trace ratio is four. The single-site charge sign is $-1$, while the $2^4$-site sign is $+1$.

A deliberately singular rank-10 algebraic pencil with 12 slots has zero constant Pfaffian and massless two-field coefficient $(9+12i)/25$. Sources first give its negative. Substituting $T^T$ for $T^\dagger$ in the covector lift gives $(-9+12i)/25$ in that convention and fails the comparison. Nonunit determinant and singular row maps are also tested. This pencil is an algebraic control, with no physical field or asymptotic estimate inferred.

During development, direct rewriting of an operator congruence under the curried numerator failed because Lean inferred different matrix and function multiplication instances. The final proof applies congruence to the numerator as a typed function of the operator. Unannotated scalar actions in the continuity proof led to unresolved instances and a deterministic reduction timeout. Giving the constants and domains explicitly solved it. The earlier broad cache attempt and first missing YM import belong to the prior source build and are recorded in its `RUN.md`. There was no unsolved import failure in this lane.

Renko6626 is the human operator. The batch was requested as GPT-6.3-Astra. The runtime identifies OpenAI Codex based on GPT-6 without a separately attested suffix. The lead Codex instance supplied tensor compression, frame and field transport, basis specialization, support composition, integrability and integrated coefficients, packaging and replay. Independent same-family AI instances supplied and cross-reviewed parts of the argument. `blocking` supplied the Pauli proof and reviewed the row, Fock, extraction and integration proofs and verifier. `registry` supplied the Haar support proof and replayed the field and combined clients. `audit1655` supplied the Fock transport, coefficient extraction and symbolic tests and reviewed the support, tensor, Pauli and integration arguments. The checks distinguished the necessary cap from exact support, the raw from the linear mass test, the single-block sign from the total determinant, and fixed rows from equation and contact derivatives. This is technical AI review. It carries no human refereeing, independent-family score approval or claim of scientific acceptance.

For eventual integration, keep all three verified sibling supplier modules and the earlier direct client's imports available. Follow current repository instructions at that time, including the L requirement to run `python3 -I docs/maintenance/classify_research.py` after `python3 -I -B docs/maintenance/research_index.py`. No shared files were regenerated. No prior lane, ledger, grade, registry, issue, comment, PR, remote, maintainer-owned formal or paper path was changed by this task.
