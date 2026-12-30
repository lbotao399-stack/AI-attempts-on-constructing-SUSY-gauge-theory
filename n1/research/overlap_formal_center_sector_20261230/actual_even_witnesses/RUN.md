# Reproduction, immutable inputs and technical review

[Results and assumptions](README.md) · [Pin table](pins.json) · [Preparation](prepare.py) · [Local replay](replay.py) · [Recorded outputs](replay.txt)

## Scope

Task `overlap-formal-center-sector-20261230`, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), route `adjoint_overlap`, D11/A09. The missing supplier was an actual nullity-zero witness for external even classes in the signed massless normalization of [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907). The operator is Renko6626. The requested model label was GPT-6.3-Astra. The runtime attests GPT-6 Codex. The local branch is `local/1655-even-witnesses`. Only `n1/research/overlap_formal_center_sector_20261230/actual_even_witnesses/` changes. The enclosing ZIP's `RECEIPT.json` records the exact output commit, Git trees and blobs. Its Git bundle needs the direct parent below. `SHA256SUMS` covers the unpacked payload including that bundle and receipt.

Read-only GitHub checks on 2026-12-30 found #1655 open and assigned to Renko6626, #907 open and the maintainer's [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639) open at L. A final readback found main at `b3c00a3b9b59297afdf0e27f9d092e8d37af45f5`, tree `4287da9faefdc4475d9c7818ad6b0adcf23b0046`. Only coordination and the research index differ among the thirteen pinned base files. The topology primitive and first-wave flat tree match the earlier readback. The owner PR remained at L. No issue comments, pushes, ownership, grades, registry, shared files or earlier supplier lanes were changed. Eventual integration belongs to the owner. L asks for `python3 -I docs/maintenance/classify_research.py` after `python3 -I -B docs/maintenance/research_index.py`.

| Basis | Commit | Tree |
|---|---|---|
| [Main parent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [November D](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [Frozen port P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| [Later L](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/8757e63716e14272c5301d99d98d2c37ea8e71e3/formal) | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |
| [Topology and flat readback](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230) | `6368cc44e605f9aba49d433187a4075580a5194e` | `18478d1b6332113d6a63628d1a5642577ea2c919` |

The topology subtree is `809011a94f463e54772099f4a527fca8af8c73cc`. [Cubical.lean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230/topology/Cubical.lean#L303-L336), blob `15fa5fd3bd7161c6ae6c26abcce7ff750a556066`, SHA-256 `8b7ecb0adc74d46cc836721b364090b02debab2e607c3b4d2803dc7adc10cc3c`, is compiled separately, including `Torus.explicitPrimitive` at 303 and `Torus.classify` at 323. The flat tree is `e4d64ce62525fe82a65cce9b43215c4b046f6e8c`. Its `deformation.md` sections 1–3 supply the path convention and proposed spin coefficient, SHA-256 `3b875cc8fd898936d551a3f31fb54531cff6f59168a57f4f2d7cf4c15e25c4fd`. The D11 [independent volume anchors](../../overlap_d11_nonexact_center_flux_20261226/independent_volume/anchors.md) lines 16–29 have SHA-256 `35d4d90ef912f6b7a168568f98597111410d65aab20368df0faad161036f378b` at the main parent. See also [gauge weight](../../overlap_adjoint_20261205/gauge_weight.md), [spectral normalization](../../overlap_adjoint_20261205/spectral_mass.md) and [D11 source rules](../../overlap_d11_nonexact_center_flux_20261226/sources.md).

## Original interfaces and dependency packets

Within P, `YM/CF/Matter/Rep.lean:27–31,79–130` and `Pair.lean:23` fix the represented action and pairing. `YM/Lattice/Path.lean:84,103` and `YM/Gauge/MatrixGroup.lean:194–200` fix oriented travel and Haar. Under `YM/CF/`, `Lattice/Cliff.lean:14–34` gives the spin matrices, `Frame.lean:27–72,90,120` the shift and band, `Anti.lean:67–96` the four cuts and waves, `Frequencies.lean:31–42,74–105` the full unitary and shift-column formulas. The rectangular proof uses `Operator/Series.lean:18–35,77–97` with $\rho=511/512$, `Lattice/Overlap.lean:52–58` and `Lattice/Symbol.lean:110,147`. `Lattice/Bare.lean:73` treats the four-AP identity links. The new client invokes `BZ.inverseMode` on each mixed momentum. `Fock/Laplace.lean:34`, `Fock/Volume.lean:32` and `Fock/PfMinor.lean:52` enter through the ordered coefficient and spectral clients. The original chiral SU(5) faithful-action inference is absent.

The original graph is P. The checked 42 YM files and three project metadata files agree with L. Comparisons with D use the actual donor hashes including the five files changed by the port. No donor source is redistributed. The separate client inputs are pinned by exact commit, tree, lane tree and ZIP SHA-256 in `pins.json`.

| File and commit | Library ZIP | Base64 alternative |
|---|---|---|
| `Issue1655-actual-pf-e3e62d0e2e.zip`, `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `libfile_fde3_f-222f732fe52c8191941ae631fd9443d7_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740` |
| `Issue1655-support-transport-cf6cf90452.zip`, `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `libfile_fde3_f-014acd4351a08191836c1264893f3f1e_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740` |
| `Issue1655-spectral-mass-863ebcae41.zip`, `863ebcae41a0d6cfca0b2ce6a9da2fa39205e1bf` | `libfile_fde3_f-231bd3c7158c8191993d83cd5da3964a_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-2f6e8bff88188191a35753c7560711b3_ac4d8ffdf50881918bae4c0128691740` |

The first ZIP already contains `dependencies/pfaffian.zip` at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. If needed decode the alternatives with `base64 --decode`.

## Exact local replay

Python 3.12.14, SymPy 1.14.0, official Lean 4.32.0 Linux `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Nine package pins are checked. No Lean 4.19 compatibility claim for this actual YM client.

The setup used the existing source-built graph. For a fresh bootstrap use the exact official toolchain, package checkout and bounded build instructions in `actual_pf_client/RUN.md` plus the additional targets in `actual_spectral_mass/RUN.md`. The original cache request in that work was refused by the proxy. The three packet clients here are compiled anew. The graph's trusted inputs include the installed Lean, package and assembled YM objects. The initial project setup used the following commands on authorized local source checkouts. The second assembly is for comparison only.

```sh
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH XDG_CACHE_HOME=/tmp/cache1655
python3 -I /tmp/frozen1655/formal/port.py assemble /tmp/donor1655 /tmp/assembled1655
python3 -I /tmp/formal/port.py assemble /tmp/donor1655 /tmp/new1655
cd /tmp/assembled1655
LEAN_NUM_THREADS=2 lake build YM.CF.Fock.PfMinor
LEAN_NUM_THREADS=2 lake build YM.CF.Lattice.Bare
```

The following commands replay this lane. Use fresh destinations for `ev-deps` and `ev-fresh`. Substitute paths as needed. The four named options add full checks against the checkouts. The source extraction used `refs/port_map/evmain`, which resolved to the immutable revision shown here. There is no online download in either verifier.

```sh
cd /workspace/even1655/n1/research/overlap_formal_center_sector_20261230/actual_even_witnesses
mkdir -p /tmp/evobj
git show 6368cc44e605f9aba49d433187a4075580a5194e:n1/research/overlap_formal_center_sector_20261230/topology/Cubical.lean > /tmp/evobj/Cubical.lean
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
unset LEAN_PATH
python3 -I -B -u prepare.py /tmp/assembled1655 /workspace/scratch/Issue1655-actual-pf-e3e62d0e2e.zip /workspace/scratch/Issue1655-support-transport-cf6cf90452.zip /workspace/scratch/Issue1655-spectral-mass-863ebcae41.zip /tmp/ev-deps --base /workspace/even1655 --donor /tmp/donor1655 --port /tmp/frozen1655 --later /tmp/new1655 > /tmp/ev-prepare.log 2>&1
python3 -I -B -u replay.py /tmp/ev-deps /tmp/ev-fresh /tmp/evobj/Cubical.lean > /tmp/ev-fresh.log 2>&1
python3 -I -B -u replay.py /tmp/ev-deps /tmp/ev-fresh /tmp/evobj/Cubical.lean --final > /tmp/ev-complete.log 2>&1
cat /tmp/ev-prepare.log /tmp/ev-fresh.log /tmp/ev-complete.log > replay.txt
```

The combined log has SHA-256 `d74cd9d414525b914fb0fdb9f564b64740b39c19f741f15e316a448a4f7069f4`. The first stage checks and compiles 49 dependency objects, verifies 168, 146 and 161 prior audit reports, and audits six original declarations. The second stage compiles the exact cubical input and the first 17 modules with fresh objects. Its log matched another independent fresh build byte-for-byte. The final stage checks the receipt against the core sources and objects, compiles three more modules and runs `python3 -I -B check.py` and `python3 -I -B jet.py`. Concurrency is bounded by two single-threaded Lean processes. Every new module uses `lean -j1 -DwarningAsError=true`. The older `Cubical.lean` needs `-Dlinter.unusedSimpArgs=false` for a clean 4.32 replay. Its code is unchanged. All 181 new theorem declarations and the `kernel_equiv` definition carry checked `#print axioms` reports. The allowlist is `propext`, `Classical.choice` and `Quot.sound`. No tolerance-based test, admitted result, new axiom or native decision procedure supplies a proof.

## Tests, failures and review

The side-two exact [checker](check.py) evaluates every ordered pair of holonomy rows, all 16 combined sign meshes, 256 spin symbols, 15 distinct pencil shapes, the one-Pfaffian mass-one orientation, the cube and plane conditions, and 2,484 compensated lift checks. It covers omitted spin signs and a changed winding as negative controls. At zero flux, dependent pairs in this family have nullity zero or eight. This is why the flux label alone cannot identify the flat link holonomies.

[The quadratic check](jet.py) uses the active $x,z$ colors and transverse constants. This subspace is invariant since the profiles are transverse-independent and the adjoint rotations leave $y$ invariant. On the side-two longitudinal grid all nonconstant periodic waves have a nonzero Wilson overlap. The AP $x$ block has constant positive root $r$. For the Wilson operator $A=U\mathcal R$ the code solves the order-one and order-two coefficients of $\mathcal R^2=A^\dagger A$ and $U\mathcal R=A$ on the needed rows and columns. It verifies exhaustion of the first-order couplings in both directions. For the shifted inverse the quadratic entry is $D_{2,PP}-D_{1,PQ}D_{0,QQ}^{-1}D_{1,QP}$. All seven complete spin blocks agree with the proposed expression, and reversing the sine profile in case `110011` reverses its sign. The output is the ordinary $t^2$ coefficient, half the second derivative. The test is separate from the formal limit hypothesis.

An initial attempt to reuse only `periodic_K` would impose the wrong mesh. The proof instead retains every seam and uses the per-symbol inverse. Early elaboration failed on rectangular associativity, nondefinitional transport between equivalent side descriptions and a substitution through a projected natural number. Explicit linear maps, transport by equality and typed inequalities resolved those failures. A first inventory check rejected the extra audit of the linear equivalence because it was a definition. The verifier now checks that definition explicitly as well as all theorems.

Attribution is same-family AI development and review. The lead authored `Intertwine`, `WaveSlots`, `ColorKernel`, `EvenAnchor`, `SeamChoice`, `ExternalEven`, `Reduction`, `LiftTest`, the verifiers and `jet.py`, and made the resonance frame explicit. The `blocking` collaborator authored `MixedFourier`, `Resonance`, `SmallRank`, `CutSpin` and `check.py` and reviewed the scalar criterion and position-space calculation. The `audit1655` collaborator authored `QSeam`, `SheetPeriods`, `PeriodChange` and `CutPath` and separately reviewed the cochain transport, symbolic tests, rank reduction and spin convention. The `registry` collaborator authored `ChangeFaces`, `TorusBridge`, `CutLabels` and `ParityNear` and reviewed the Fourier, Pauli, period, witness and matrix arguments. These reviews confer no human or cross-family sign-off.

The remaining formal task for the cuts is one nonzero entry arbitrarily close to zero on the displayed path. The earlier nonflat argument is a guide to that step. Neither this local result nor the side-two coefficients establish a uniform gauge-law estimate, an odd-sector input, a continuum limit or a new scientific grade.
