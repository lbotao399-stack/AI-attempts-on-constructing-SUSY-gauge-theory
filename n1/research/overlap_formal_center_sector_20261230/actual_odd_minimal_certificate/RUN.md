# Replay and review

[Mathematical certificate](README.md) · [Lean entry](OddMinimal.lean) · [Pins](pins.json) · [Audited outputs](replay.txt) · [Lean and exact arithmetic runner](replay.py)

## Task and boundary

Task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`, D11/A09, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907). The first missing input after the typed odd Cartan lift was a successful charged-line minimality certificate on a side in the strict physical gauge support. This is a standalone local supplier for that step. Renko6626 is the operator and issue assignee. The requested setting was GPT-6.3-Astra Ultra. This runtime identifies as GPT-6 Codex and I made no configuration change. This branch is local, `local/1655-odd-minimal`, adding only `n1/research/overlap_formal_center_sector_20261230/actual_odd_minimal_certificate/`. The outer ZIP's `RECEIPT.json` gives the exact local output commit, tree, lane tree, blob IDs and byte digests. The enclosed incremental Git bundle requires the direct parent in the first row below. `SHA256SUMS` includes the receipt and bundle. No donor source or compiled objects are shipped.

Read-only checks on 2026-12-30 found #1655 assigned to Renko6626, #907 open and [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639) in the maintainer's scope. During this wave I checked main at `3c80dac0af98798939790de341e08ff360f54f12`, M3 and M4. The owner advanced from R2 to R3. The readbacks changed no instructions or files in this new lane. No remote, ownership, grade, registry, previous supplier, formal or paper edits were made. Integration belongs to the owner. Eventual shared index maintenance uses `python3 -I -B docs/maintenance/research_index.py` and `python3 -I docs/maintenance/classify_research.py` under the owner's guidelines. Neither was run in this isolated lane.

| Input | Commit | Tree |
|---|---|---|
| [Main parent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [Frozen P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| Earlier owner L | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |
| [Owner C](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b9162c61bbe5ad916515d6cb21d6e8b3774c0e29/formal) | `b9162c61bbe5ad916515d6cb21d6e8b3774c0e29` | `9c370a90e7f04e96862acb4c1cf6e0bb2e94fe4b` |
| Owner R | `9b4a075ac676957eeae1d4a3c5d6f56f9d46634b` | `3d717d408931bb8faef1548c4f2c6afa67bec51e` |
| [Owner R2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a3e3cbcdd8b6eb18e4b310459c72a2757ae210e6/formal) | `a3e3cbcdd8b6eb18e4b310459c72a2757ae210e6` | `2f1d4c4fa1d946a3820d636499746520de0bf985` |
| Main M | `bd5c3781ac4c7a386ee93e23b2113bff7ab86106` | `7a04942cf34608a45383a9b90634e86c03dee9fa` |
| Main M2 | `d8e36655addeb1e8727385fb3095ba1ad7f9190b` | `a7c3f4b91ec870d19a45bd971700ae851f459772` |
| [First-wave inputs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230) | `6368cc44e605f9aba49d433187a4075580a5194e` | `18478d1b6332113d6a63628d1a5642577ea2c919` |
| Main M3 | `6fec8cf8cda3684b84a4db604b8ee37c4e481ef0` | `f812a7837835e987f4e32fdc105759392d082985` |
| Main M4 | `dd3ade675d07e30041f78b5fd8980122e17fa238` | `316ba8262f775f6165f6c84414657c6b69677bc0` |
| [Owner R3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e3f7d964af36d23cd31dde5954e4de9acea295d4/formal) | `e3f7d964af36d23cd31dde5954e4de9acea295d4` | `ca447a7dd4511645eab2ebcbe7bc2e043f6e359e` |
| Cartan supplier | `d091dda70d87269f13d7a7a43aacafcb099b07cf` | `4a454e35910ee1b6617a609a284ef228c329f795` |

P gives the actual graph. `YM/CF/Matter/Rep.lean:27–31,79–130` and `Pair.lean:23` specify the adjoint and pairing. Under `YM/CF/Lattice/`, see `Cliff.lean:14–34`, `Frame.lean:27–72,90,120`, `Anti.lean:67–96`, `Frequencies.lean:31–42,74–105` and `Overlap.lean:52–58` for actual spin, shifts, four negative seams, flat normalization and half-overlap. `YM/CF/Operator/Series.lean:18–35,71–97,138–139` supplies the sign and safe band. `YM/CF/Fock/Laplace.lean:34`, `Volume.lean:32`, `PfMinor.lean:52` and `YM/Gauge/MatrixGroup.lean:194–200` enter through the ordered Pfaffian and Haar clients. No use is made of faithfulness of chiral matter on the center.

C adds `YM/CF/Index/Mod4.lean:131–151`, with `index_four` and `index_mod_four` for `Ample` and `Guard` on a particular domain. These declarations are outside the compiled imports. This work makes no inference from those conditions to an arbitrary corrected center background. R added `YM/CF/Index/BlockMod4.lean:124–145`, with rank congruence for the block projector under `enoughV` and two `Guard` hypotheses. R2 adds `Paper/Pfaffian.lean` and `Paper/Step02.lean:22,69,118,181`. The latter uses **adjoint** regularity at $1/60$, distinct from a small fundamental cap. The previous fundamental obstruction does not rule out that adjoint criterion. Integration should identify the precise Step01 Pauli representation and Step02 grading and cut with the existing transported frame before using their theorem. No R2 Paper declaration or unproved comparison enters the present proof. For R and R2 I separately assembled against the donor. All 42 YM input files agreed with P in each case. Among the three project metadata files only `lakefile.toml` changed, adding the `Paper` library. The comparison does not compile the new owner modules.

At R3, `Paper/Index.lean:166–168` states `index_multiple` for fermion links derived from a sufficiently smooth fine field with an uncorrected fundamental plaquette bound on its own domain. Its hypotheses do not follow from the corrected Cartan collar. The new `Paper/ZeroMode.lean` concerns the free field. I used neither, nor any owner claim of positivity for a distinct measure. R3 was also independently assembled and compared against P for the 45 pinned files. All 42 YM files matched, with the same single metadata delta as R2. These are read-only comparisons. The exact graph for the present Lean build remains P.

The first-wave `topology/Cubical.lean` blob is `15fa5fd3bd7161c6ae6c26abcce7ff750a556066` with SHA-256 `8b7ecb0adc74d46cc836721b364090b02debab2e607c3b4d2803dc7adc10cc3c`. The main parent supplies [Flux.lean](../../overlap_d11_nonexact_center_flux_20261226/Flux.lean#L10-L25), blob `ed64559aa61054e63e4bdbf8613901deeb0ac12e` with SHA-256 `cdc1c7ceb38cfebc518cbc2b9bdf8a21beff3331ebf46c39861406cc6ba4e678`. Also see [D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md#L109), [source rules](../../overlap_d11_nonexact_center_flux_20261226/sources.md), [gauge weight](../../overlap_adjoint_20261205/gauge_weight.md), [spectral mass](../../overlap_adjoint_20261205/spectral_mass.md) and [smooth tests](../../overlap_adjoint_20261205/smooth_thermal_singular_values.md) on that parent.

I read the separate `odd_sector_reference` packet at `3cae68a71c6904de6283e9d423bcdba8bf9a1e8b`, tree `1946b4c61450a31c60d26b37baab7d2b597650e6`, lane `abac24aeceaf210f50598d0a41a78ace04ba4acd`. Its Library Base64 `libfile_fde3_f-173ec52bae60819186d1c6b341462cf2_ac4d8ffdf50881918bae4c0128691740` decoded to ZIP SHA-256 `77ff3bd66719ee13026e534f08336bf1372b35b4b4b4eb580d5431e7838dd660`. It provides analytic context only. No other lane is modified, and no cut-jet object is required.

## Prerequisites

Each packet's commit, tree, lane tree, path and ZIP hash are in `pins.json`. Inputs are separate for review. No merge of previous lanes is needed.

| Packet commit | Library ZIP | Library Base64 text |
|---|---|---|
| `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `libfile_fde3_f-222f732fe52c8191941ae631fd9443d7_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740` |
| `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `libfile_fde3_f-014acd4351a08191836c1264893f3f1e_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740` |
| `863ebcae41a0d6cfca0b2ce6a9da2fa39205e1bf` | `libfile_fde3_f-231bd3c7158c8191993d83cd5da3964a_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-2f6e8bff88188191a35753c7560711b3_ac4d8ffdf50881918bae4c0128691740` |
| `2b107162d1df866554214fd5acec0e7c8973f3ef` | `libfile_fde3_f-3f729f36572c81918e430219cd4bba45_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-cbaf1e4be0208191a737ae4215e20fd0_ac4d8ffdf50881918bae4c0128691740` |
| `d091dda70d87269f13d7a7a43aacafcb099b07cf` | `libfile_fde3_f-1764659b55e481919218b38a5794e6be_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-e566b7b962108191a93428f4bb44e0a0_ac4d8ffdf50881918bae4c0128691740` |

The Cartan ZIP has SHA-256 `81a0c2c4d4136f715922d3cec60b613a2c664c58f4551483c936b6f9cdbd7e99`, lane tree `a91bb12f53fbe86080e71885289d62a74d102bad`. Key inputs are `MagneticLift`, `CartanPhase`, `MagneticShift`, `CartanTransport`, `ChargedIndex`, `OddCoefficient`, `FiniteTest.firstLine` (in namespace `Actual1655.EvenFlux`) and `HolonomyIndex`. The successful new proof uses no `PinTest` and supplies no numerical inverse.

The first ZIP contains `dependencies/pfaffian.zip` at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. The even-witness ZIP has SHA-256 `facef70eec4fcbc4599006274d4065ab4b01528e19f0b2fca2b6eab690559dc8`. Its `ExternalEven.lean:19–54` supplies the exact label and sheet cochain. `ChangeFaces.lean:100–176,190,244ff` supplies sign recentering, Haar transport and the fixed-row source pullback. `LiftTest` imports that graph. The spectral packet `TraceIndex.lean`, `Chiral.lean`, `Leading.lean:28–68` and `Supported.lean` supply the finite trace, chiral counting, integrated leading criterion and strict positivity on support. `Factor.lean` and `Vacuum.lean` fix the oriented single Pfaffian. The prior support packet `Pauli.lean`, `Rotate.lean`, `TensorBound.lean`, `Collar.lean` and `Integral.lean` give the basis, represented cap and actual gauge density. The original scalar frame, `Safe` eigenvalue calculus and `Series.lean:46–79` provide the polynomial truncation bound.

## Exact replay

Python 3.12.14 and SymPy 1.14.0 were used here. The graph uses official Linux Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The prerequisite build checks nine manifest revisions. This is a 4.32 client, with no 4.19 compatibility claim. The trusted setup consists of the previously source-built P, packages and compiler. A fresh setup uses the authorized donor and P's `formal/port.py assemble` with the bounded source build instructions in `actual_pf_client/RUN.md`, `actual_spectral_mass/RUN.md` and `actual_even_witnesses/RUN.md`. Include `lake build YM.CF.Fock.PfMinor` and `lake build YM.CF.Lattice.Bare`, each with `LEAN_NUM_THREADS=2`. No binary cache access is required.

The prerequisite command block through the Cartan comparison reproduce the already built input graph. The new build reused those objects in place. Replace local roots as necessary. Generate `Cubical.lean` with `git show 6368cc44e605f9aba49d433187a4075580a5194e:n1/research/overlap_formal_center_sector_20261230/topology/Cubical.lean` if it is absent. `/tmp/assembled1655` and `/tmp/new1655` are P and L assembled against the same donor. Start with fresh output directories when recreating each graph. The second even replay with `--final` extends its first output directory.

```sh
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
unset LEAN_PATH
cd /workspace/scratch/even-review.cpY2E93Q/n1/research/overlap_formal_center_sector_20261230/actual_even_witnesses
nice -n 5 python3 -I -B -u prepare.py /tmp/assembled1655 /workspace/scratch/Issue1655-actual-pf-e3e62d0e2e.zip /workspace/scratch/Issue1655-support-transport-cf6cf90452.zip /workspace/scratch/Issue1655-spectral-mass-863ebcae41.zip /tmp/jet-deps --base /workspace/jet1655 --donor /tmp/donor1655 --port /tmp/frozen1655 --later /tmp/new1655 > /tmp/jet-prepare.log 2>&1
nice -n 5 python3 -I -B -u replay.py /tmp/jet-deps /tmp/jet-base /tmp/evobj/Cubical.lean > /tmp/jet-core.log 2>&1
nice -n 5 python3 -I -B -u replay.py /tmp/jet-deps /tmp/jet-base /tmp/evobj/Cubical.lean --final > /tmp/jet-core-final.log 2>&1
cat /tmp/jet-prepare.log /tmp/jet-core.log /tmp/jet-core-final.log | cmp - replay.txt
cd /workspace/odd1655/n1/research/overlap_formal_center_sector_20261230/actual_odd_cartan_witness
python3 -I -B -u replay.py /workspace/scratch/Issue1655-even-witnesses-2b107162d1.zip /tmp/jet-deps /tmp/jet-base /tmp/odd-joint /workspace/odd1655/n1/research/overlap_d11_nonexact_center_flux_20261226/Flux.lean > /tmp/odd-joint.log 2>&1
cmp /tmp/odd-joint.log replay.txt
cd /workspace/minimal1655/n1/research/overlap_formal_center_sector_20261230/actual_odd_minimal_certificate
unset LEAN_PATH
python3 -I -B -u replay.py /workspace/scratch/Issue1655-even-witnesses-2b107162d1.zip /tmp/jet-deps /tmp/jet-base /tmp/min-fresh /workspace/scratch/Issue1655-odd-cartan-d091dda70d.zip /tmp/odd-joint > /tmp/min-fresh.log 2>&1
cmp /tmp/min-fresh.log replay.txt
```

The prerequisite Cartan log hash is `adf20d682ca8738f9c743ba58e028b928e49350140c735ddfcd44d5918e5477a`. The new clean build log has SHA-256 `a447f9fd0d05f2d318c78deae212fff0f15519962f818d9211140e046de785dc`. `replay.py` verifies the two input ZIPs, receipts, logs and 101 supplier objects, including `Flux`. Absolute package paths are inherited from `build.json`. Regenerate the prerequisites after moving them. The exact object hashes target this Linux build. The original assembled YM and package builds are trusted setup. Compare the log to verify the source digests, and check the outer ZIP's `SHA256SUMS` and `RECEIPT.json` for the rest of the packet.

All 29 modules compiled with `lean -j1 -DwarningAsError=true` using at most two parallel processes. All 165 lemmas and theorems were audited with `#print axioms` and reported exactly `propext`, `Classical.choice` and `Quot.sound`. There are no new axioms, placeholders or native decisions. The fresh objects also matched the individual development builds byte for byte. `import OddMinimal` imports the whole lane. Its `LEAN_PATH` starts with `/tmp/min-fresh:/tmp/odd-joint:/tmp/jet-base:/tmp/jet-deps:` followed by the colon-joined `paths` in `/tmp/jet-deps/build.json`.

The read-only R3 comparison used the following commands from the new lane.

```sh
set -eu
dir=$(mktemp -d /tmp/min-latest.XXXXXXXX)
git -C /workspace/minimal1655 archive e3f7d964af36d23cd31dde5954e4de9acea295d4 formal | tar -xf - -C "$dir"
python3 -I -B "$dir/formal/port.py" assemble /tmp/donor1655 "$dir/current" >/tmp/min-compare.log 2>&1
python3 -I -B - "$dir/current" <<'PY'
import json, hashlib, sys
from pathlib import Path
p = json.loads(Path('pins.json').read_text())
delta = {m: hashlib.sha256((Path(sys.argv[1])/m).read_bytes()).hexdigest()
         for m, h in (p['frozen_files'] | p['extra_ym']).items()
         if hashlib.sha256((Path(sys.argv[1])/m).read_bytes()).hexdigest() != h}
print(len(p['frozen_files'] | p['extra_ym']),delta)
assert delta == p['odd_owner_readback']['changed_assembled_inputs']
PY
```

## Exact checks and independent technical review

The runner includes `python3 -I -B` on each of [planes.py](planes.py), [trial.py](trial.py), [trial_independent.py](trial_independent.py), [check_form.py](check_form.py) and [holonomy_review.py](holonomy_review.py). The first checks AP wraps and clock coordinates, the reflection blocks and both inertia enclosures. The trial programs use distinct enclosures of trigonometric functions and independently evaluate the two-sided residual. The symbolic Weyl algebra rejects reversed flux, a spin sign error and loss of the tangent correction. The last checker verifies matching signs, Clifford conjugations, both signed AP bases and rational constants. The finite arithmetic is external to Lean. The written reduction supplies the logical connections. The smallest one-plane eigenvalue is isolated by inertia, so no floating approximation to the exact ground vector enters `ScalarTest`.

The earlier uniform polar series estimated a trace error and still left the exclusion of an extra pair open. This proof keeps a spin penalty in a lower bound for the Wilson square and uses a sparse **Wilson** trial with a separate hyperplane. The uniform offset estimate only supports a threshold of `1/20000` in our proof. The stronger `1/10000` threshold is used at zero offset. Developer builds caught a name collision and implicit section variables, resolved by renaming the axis permutation and tightening declarations. No warning suppression was added.

The reviewers were same-family AI collaborators. `blocking` supplied the clock and scalar bounds, tensor and basis transport, offset stability and unitary movement. That collaborator independently checked the Wilson form proof. `registry` supplied the magnetic pair calculation, exact form checker and spin-preserving magnetic translation. That collaborator separately reviewed the scalar intervals, both trial calculations, the holonomy argument, replay and input pins. `audit1655` supplied the low-mode argument, selector, index sign, phase rounding, independent residual and holonomy checks, and reviewed the final physical and integration clients. The lead supplied the square-root and weighted comparisons, sparse criteria, trial, matching and physical clients, integrated equivalences, joint replay and synthesis. The reviews identified two different valid crossing conventions and a loose trial threshold in the independent notes. The main derivation specifies the ordered axes and the stronger checked threshold. These reviews are neither human nor cross-family acceptance. No grade is proposed.
