# Replay and review

[Proof](README.md) · [Physical theorems](UniformMatching.lean) · [Charged gap](MatchingGap.lean) · [Pins](pins.json) · [Audited outputs](replay.txt) · [Build and verification runner](replay.py)

## Task and boundary

Task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`, D11/A09, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907). The first missing estimate after the side-20 matching result was a scalar clock gap and trial residual with compatible dependence on the side length. The result here is formal for every even side from 20 onward. Renko6626 is the operator and issue assignee. The requested label was GPT-6.3-Astra Ultra. The runtime identifies as GPT-6 Codex. I left the configuration unchanged. This branch is local, `local/1655-odd-uniform`, adding only `n1/research/overlap_formal_center_sector_20261230/actual_odd_matching_uniform_side/`. The outer ZIP's `RECEIPT.json` gives the exact local output commit, tree, lane tree, blob IDs and byte digests. The enclosed incremental Git bundle requires the direct parent in the first row below. `SHA256SUMS` includes the receipt and bundle. No donor source or compiled objects are shipped.

Read-only checks on 2026-12-30 found #1655 assigned to Renko6626, #907 open and [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639) in the maintainer's scope. This wave compared main at M5, M6 and M7 and the owner PR at R3 and R4. The readbacks changed no instructions or files in this new lane. No remote, ownership, grade, registry, previous supplier, formal or paper edits were made. Integration belongs to the owner. Eventual shared index maintenance uses `python3 -I -B docs/maintenance/research_index.py` and `python3 -I docs/maintenance/classify_research.py` under the owner's guidelines. Neither was run in this isolated lane.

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
| Main M5 | `9301c0236a10ce6ac6c8a0b0408fe9ec77422339` | `55350c00a46cd0253672e765db8777cfe1f3f4c2` |
| Main M6 | `d85021a1fe4344f06e069443df0526125c2e65bb` | `feab0917a64c72ad340ee934fc229f3561afbd10` |
| Main M7 | `ac367f3a38c0bf7cfd8ee5be4855dbfc0db84a53` | `c26ae480b98c9f684fb4501e197f0ad96fce8502` |
| [Owner R4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/75b6817f1ed9a902f31da1005c1705b3d055f9e4/formal) | `75b6817f1ed9a902f31da1005c1705b3d055f9e4` | `a17510a4c891f171b96d138da7a414ab29c9b1b4` |
| Side-20 supplier | `6fc2fe20e93474234d1b91a23522bdfebf76e6b1` | `1127cbdc9479778ffd25954c9b810415d5e36a1d` |

P gives the actual graph. `YM/CF/Matter/Rep.lean:27–31,79–130` and `Pair.lean:23` specify the adjoint and pairing. Under `YM/CF/Lattice/`, see `Cliff.lean:14–34`, `Frame.lean:27–72,90,120`, `Anti.lean:67–96`, `Frequencies.lean:31–42,74–105` and `Overlap.lean:52–58` for actual spin, shifts, four negative seams, flat normalization and half-overlap. `YM/CF/Operator/Series.lean:18–35,71–97,138–139` supplies the sign and safe band. `YM/CF/Fock/Laplace.lean:34`, `Volume.lean:32`, `PfMinor.lean:52` and `YM/Gauge/MatrixGroup.lean:194–200` enter through the ordered Pfaffian and Haar clients. No use is made of faithfulness of chiral matter on the center.

C adds `YM/CF/Index/Mod4.lean:131–151`, with `index_four` and `index_mod_four` for `Ample` and `Guard` on a particular domain. These declarations are outside the compiled imports. This work makes no inference from those conditions to an arbitrary corrected center background. R added `YM/CF/Index/BlockMod4.lean:124–145`, with rank congruence for the block projector under `enoughV` and two `Guard` hypotheses. R2 adds `Paper/Pfaffian.lean` and `Paper/Step02.lean:22,69,118,181`. The latter uses **adjoint** regularity at $1/60$, distinct from a small fundamental cap. The Cartan supplier’s fundamental obstruction does not rule out that adjoint criterion. Integration should identify the precise Step01 Pauli representation and Step02 grading and cut with the existing transported frame before using their theorem. No R2 Paper declaration or unproved comparison enters the present proof. For R and R2 I separately assembled against the donor. All 42 YM input files agreed with P in each case. Among the three project metadata files only `lakefile.toml` changed, adding the `Paper` library. The comparison does not compile the new owner modules.

At R3, `Paper/Index.lean:166–168` states `index_multiple` for fermion links derived from a sufficiently smooth fine field with an uncorrected fundamental plaquette bound on its own domain. Its hypotheses do not follow from the corrected Cartan collar. The new `Paper/ZeroMode.lean` concerns the free field. I used neither, nor any owner claim of positivity for a distinct measure. R3 was also independently assembled and compared against P for the 45 pinned files. All 42 YM files matched, with the same single metadata delta as R2. These are read-only comparisons. The exact graph for the present Lean build remains P.

R4 adjusts selected proof files and documents the remaining Wilson-line and center problems. The single change among our 45 pinned inputs is still `lakefile.toml`. The R4 wording concerning equal center weights is not applied to inequivalent external flux labels. The argument here uses only link-sign changes within a cohomology class. No owner index result enters the proof.

The first-wave `topology/Cubical.lean` blob is `15fa5fd3bd7161c6ae6c26abcce7ff750a556066` with SHA-256 `8b7ecb0adc74d46cc836721b364090b02debab2e607c3b4d2803dc7adc10cc3c`. The main parent supplies [Flux.lean](../../overlap_d11_nonexact_center_flux_20261226/Flux.lean#L10-L25), blob `ed64559aa61054e63e4bdbf8613901deeb0ac12e` with SHA-256 `cdc1c7ceb38cfebc518cbc2b9bdf8a21beff3331ebf46c39861406cc6ba4e678`. Also see [D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md#L109), [source rules](../../overlap_d11_nonexact_center_flux_20261226/sources.md), [gauge weight](../../overlap_adjoint_20261205/gauge_weight.md), [spectral mass](../../overlap_adjoint_20261205/spectral_mass.md) and [smooth tests](../../overlap_adjoint_20261205/smooth_thermal_singular_values.md) on that parent.

## Prerequisites

Each packet's commit, tree, lane tree, path and ZIP hash are in `pins.json`. Inputs are separate for review. No merge of previous lanes is needed.

| Packet commit | Library ZIP | Library Base64 text |
|---|---|---|
| `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `libfile_fde3_f-222f732fe52c8191941ae631fd9443d7_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740` |
| `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `libfile_fde3_f-014acd4351a08191836c1264893f3f1e_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740` |
| `863ebcae41a0d6cfca0b2ce6a9da2fa39205e1bf` | `libfile_fde3_f-231bd3c7158c8191993d83cd5da3964a_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-2f6e8bff88188191a35753c7560711b3_ac4d8ffdf50881918bae4c0128691740` |
| `2b107162d1df866554214fd5acec0e7c8973f3ef` | `libfile_fde3_f-3f729f36572c81918e430219cd4bba45_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-cbaf1e4be0208191a737ae4215e20fd0_ac4d8ffdf50881918bae4c0128691740` |
| `d091dda70d87269f13d7a7a43aacafcb099b07cf` | `libfile_fde3_f-1764659b55e481919218b38a5794e6be_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-e566b7b962108191a93428f4bb44e0a0_ac4d8ffdf50881918bae4c0128691740` |
| `6fc2fe20e93474234d1b91a23522bdfebf76e6b1` | `libfile_fde3_f-46c37497ddfc8191bec7a9a7af3fcf44_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-e358665a53fc8191a1b252dac36dbfa1_ac4d8ffdf50881918bae4c0128691740` |

At M7 the Cartan supplier already appears at the exact input lane tree. M7 does not contain the side-20 supplier, which remains an explicit prerequisite for import. The present lane resolves the witness and integrated-linear-coefficient questions from [M7’s status note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ac367f3a38c0bf7cfd8ee5be4855dbfc0db84a53/n1/research/overlap_formal_center_sector_20261230/ODD_AND_MEASURE.md) for the three matching labels. The support-wide question remains open.

The Cartan ZIP has SHA-256 `81a0c2c4d4136f715922d3cec60b613a2c664c58f4551483c936b6f9cdbd7e99`, lane tree `a91bb12f53fbe86080e71885289d62a74d102bad`. Key inputs are `MagneticLift`, `CartanPhase`, `MagneticShift`, `CartanTransport`, `ChargedIndex`, `OddCoefficient`, `FiniteTest.firstLine` (in namespace `Actual1655.EvenFlux`) and `HolonomyIndex`. The successful new proof uses no `PinTest` and supplies no numerical inverse.

The side-20 ZIP has SHA-256 `d95428b98360616a5718bb8d27d67b72ae57ee3501bb73b83afce819aced997c` and lane tree `8e59a68c42080363b151f5adba464638e478bd8e`. We reuse the ordered-label and frame definitions, generic plane orbit and spin identities, positive-root comparison, polar sandwich, GW low-mode criterion and integrated equivalences. The fixed numerical side-20 bounds are not inputs to the uniform theorem. The previous authors’ own variable-independent lemmas are imported. Variable-angle specializations adapt their earlier proofs where the index or numerical inequalities changed.

The first ZIP contains `dependencies/pfaffian.zip` at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. The even-witness ZIP has SHA-256 `facef70eec4fcbc4599006274d4065ab4b01528e19f0b2fca2b6eab690559dc8`. Its `ExternalEven.lean:19–54` supplies the exact label and sheet cochain. `ChangeFaces.lean:100–176,190,244ff` supplies sign recentering, Haar transport and the fixed-row source pullback. `LiftTest` imports that graph. The spectral packet `TraceIndex.lean`, `Chiral.lean`, `Leading.lean:28–68` and `Supported.lean` supply the finite trace, chiral counting, integrated leading criterion and strict positivity on support. `Factor.lean` and `Vacuum.lean` fix the oriented single Pfaffian. The prior support packet `Pauli.lean`, `Rotate.lean`, `TensorBound.lean`, `Collar.lean` and `Integral.lean` give the basis, represented cap and actual gauge density. The original scalar frame, `Safe` eigenvalue calculus and `Series.lean:46–79` provide the polynomial truncation bound.

## Exact replay

Python 3.12.14 and SymPy 1.14.0 were used here. The graph uses official Linux Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The prerequisite build checks nine manifest revisions. This is a 4.32 client, with no 4.19 compatibility claim. The trusted setup consists of the previously source-built P, packages and compiler. A fresh setup uses the authorized donor and P's `formal/port.py assemble` with the bounded source build instructions in `actual_pf_client/RUN.md`, `actual_spectral_mass/RUN.md` and `actual_even_witnesses/RUN.md`. Include `lake build YM.CF.Fock.PfMinor` and `lake build YM.CF.Lattice.Bare`, each with `LEAN_NUM_THREADS=2`. No binary cache access is required.

The prerequisite commands through the side-20 log comparison reproduce the already built input graph. The new build reused those objects in place. Replace local roots as necessary. Generate `Cubical.lean` with `git show 6368cc44e605f9aba49d433187a4075580a5194e:n1/research/overlap_formal_center_sector_20261230/topology/Cubical.lean` if it is absent. `/tmp/assembled1655` and `/tmp/new1655` are P and L assembled against the same donor. Start with fresh output directories when recreating each graph. The second even replay with `--final` extends its first output directory.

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
cd /workspace/unimatch1655/n1/research/overlap_formal_center_sector_20261230/actual_odd_matching_uniform_side
unset LEAN_PATH
python3 -I -B -u replay.py /workspace/scratch/Issue1655-even-witnesses-2b107162d1.zip /tmp/jet-deps /tmp/jet-base /tmp/uni-exact /workspace/scratch/Issue1655-odd-cartan-d091dda70d.zip /tmp/odd-joint /workspace/scratch/Issue1655-odd-minimal-6fc2fe20e9.zip /tmp/min-fresh > /tmp/uni-exact.log 2>&1
cmp /tmp/uni-exact.log replay.txt
```

The prerequisite side-20 log hash is `a447f9fd0d05f2d318c78deae212fff0f15519962f818d9211140e046de785dc`. The clean build log in this packet has SHA-256 `080a661a91c9cf6e84d581a9c43d967bb6f66334704ba8b5d9cd392765a3b98e`. The runner verifies the even, Cartan and side-20 ZIPs, receipts, pins, logs and all 130 supplier objects including `Cubical` and `Flux`. The paths in `build.json` are absolute. Regenerate the prerequisite builds after moving them. The pinned source and compiled package trees for Lean, Mathlib and YM are trusted setup. Compare the runner output byte for byte with `replay.txt` and verify `SHA256SUMS` and `RECEIPT.json` in the outer ZIP.

This command graph uses at most two parallel `lean -j1 -DwarningAsError=true` processes. All 33 new modules are imported by `MatchingGap`, with 163 supplier modules including prerequisites. All 168 new theorems and lemmas receive `#print axioms` audits, each reporting `propext`, `Classical.choice` and `Quot.sound`. No new axiom, placeholder, native decision or external oracle is used. All 33 clean objects matched the per-module development builds byte for byte. The import path starts with `/tmp/uni-exact:/tmp/min-fresh:/tmp/odd-joint:/tmp/jet-base:/tmp/jet-deps:` followed by the colon-joined `paths` in `/tmp/jet-deps/build.json`.

The disposable read-only comparison against R4 was performed from this lane.

```sh
set -eu
dir=$(mktemp -d /tmp/uni-compare.XXXXXXXX)
git -C /workspace/unimatch1655 archive 75b6817f1ed9a902f31da1005c1705b3d055f9e4 formal | tar -xf - -C "$dir"
python3 -I -B "$dir/formal/port.py" assemble /tmp/donor1655 "$dir/current" >/tmp/uni-compare.log 2>&1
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

## Checks and technical review

The runner executes `python3 -I -B` separately on [harper.py](harper.py), [check_uniform_trial.py](check_uniform_trial.py) and [check_physical.py](check_physical.py). The first checks rational bounds for the two row estimates. The second checks the Gaussian symbol and signed Weyl identities by exact symbolic computation, including a reversed-sign control. The third independently constructs the four gamma matrices from Pauli matrices, checks the lifted Pfaffian signs and spin vectors, and checks AP phase powers, face commutation and every supported entry of both signed clock column formulas on sides 20, 22, 24, 26, 32, 40, 64 and 100. It rejects the missing AP sign, a misplaced spin sign, a factor-two error in the trial and omission of the spin correction. All-side proofs use Lean independently of these regression checks.

The earlier fixed-scale inequalities lose separation as the charged angle goes to zero. Keeping the angle in the spin penalty and the offset loss restores a threshold proportional to `2π/N²`. The old trial vector had a fixed cutoff. Here the comparison Gaussian only bounds the ground energy. An exact eigenvector supplies the Wilson trial. A separate attempt to use a generic eigenvalue-existence lemma on an invariant subspace encountered an unavailable import on the pinned graph. Projecting the available unitary eigenbasis with the finite geometric sum supplied a joint seed. Compiler checks also caught an incorrectly associated power, an unnecessary simplification argument and a missing namespace qualifier in the norm calculation. The strict replay uses the corrected declarations.

All collaborators and technical reviewers were same-family AI. `blocking` supplied the Harper lower bounds, spectral cutoff, site translation and tensor intertwinings, and independently checked the upper trial, centering, spin estimates, period and charged gap. `audit1655` supplied the Gaussian upper bound, physical periods and symbolic trial checks, and independently checked the assembled physical and integral theorems. `registry` supplied the variable-angle magnetic pair correction, spin translation and transfer, and reviewed the scalar estimates, phase checker and replay inventory. The lead supplied the root and energy comparisons, operator trial, scaling and offset transport, joint orbit construction, physical assembly, kernel-complement estimate, joint replay and independent physical checker. Review findings led to explicit wording on the diagonal winding phases and the formal status of the Gaussian and clock bridges. No human or cross-family acceptance and no grade are claimed.

### Extra kernel replay

I also ran the Lean distribution’s `leanchecker` against each of the 33 named modules. It replays the declarations of each target against its imports. The imported graph remains part of the trusted setup. This is a second pass with the same kernel. Its verbose output is [kernel.txt](kernel.txt). The invocation used the first clean directory, `/tmp/uni-fresh`. The final source cleanup removed trailing whitespace on three lines in `AngleRoot.lean`. The second clean directory `/tmp/uni-exact` reproduced all 33 objects byte for byte. To check only the archived build, use `/tmp/uni-exact` in the import path and skip the directory comparison.

```bash
set -eu
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
export LEAN_NUM_THREADS=1
export LEAN_PATH=/tmp/uni-fresh:/tmp/min-fresh:/tmp/odd-joint:/tmp/jet-base:/tmp/jet-deps:$(python3 -I -B -c "import json; print(':'.join(json.load(open('/tmp/jet-deps/build.json'))['paths']))")
leanchecker -v $(printf '%s\n' *.lean | sed 's/\.lean$//') >/tmp/uni-kernel33.log 2>&1
diff -qr /tmp/uni-fresh /tmp/uni-exact
diff -u <(sort /tmp/uni-kernel33.log) <(sort kernel.txt)
```
