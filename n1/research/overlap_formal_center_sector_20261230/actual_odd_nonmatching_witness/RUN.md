# Replay and review

[Summary](README.md) · [Proof](PROOF.md) · [Physical theorems](AllOdd.lean) · [Charged gap](OddGap.lean) · [Pins](pins.json) · [Audited outputs](replay.txt) · [Build and verification runner](replay.py)

## Task and boundary

Task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`, D11/A09, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907). The first missing input beyond the three matching witnesses was the index and absence of extra zero pairs when distinct magnetic plane pairs no longer commute. The 25 additional labels are resolved here, with public results in `odd_counts`, `odd_integral` and `odd_gap`. The floor on the full support is a separate open condition. Human operator and assignee Renko6626 requested GPT-6.3-Astra Ultra. The runtime identifies as GPT-6 Codex, without independent attestation of the finer label. No configuration change was made.

The worktree uses `local/1655-odd-nonmatching` at the requested parent, adding only `n1/research/overlap_formal_center_sector_20261230/actual_odd_nonmatching_witness/`. The outer ZIP includes the incremental Git bundle, `SHA256SUMS` and `RECEIPT.json` with the commit, tree, lane tree, paths, Git blobs, byte lengths and SHA-256 checks. No donor files or compiled objects are included. Integration belongs to the owner. This local packet leaves GitHub, previous lanes, shared indexes, ownership, assessment, formal and paper files unchanged. An integrating owner would run `python3 -I -B docs/maintenance/research_index.py` and `python3 -I docs/maintenance/classify_research.py` according to the current repository instructions.

Read-only checks on 2026-12-30 included the live issues above, [owner PR #1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639), current instructions in `AGENTS.md`, November priority, coordination and contributing materials, the research index, milestone/obstruction references and the owner's formal and paper status. #1655 and #907 were open with Renko6626 assigned. #1639 was open. The readbacks below pin the branches during this wave.

| Input | Commit | Tree |
|---|---|---|
| [Main parent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [Frozen P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| Earlier owner L | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |
| [First-wave inputs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230) | `6368cc44e605f9aba49d433187a4075580a5194e` | `18478d1b6332113d6a63628d1a5642577ea2c919` |
| Cartan supplier | `d091dda70d87269f13d7a7a43aacafcb099b07cf` | `4a454e35910ee1b6617a609a284ef228c329f795` |
| [Owner R4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/75b6817f1ed9a902f31da1005c1705b3d055f9e4/formal) | `75b6817f1ed9a902f31da1005c1705b3d055f9e4` | `a17510a4c891f171b96d138da7a414ab29c9b1b4` |
| Side-20 supplier | `6fc2fe20e93474234d1b91a23522bdfebf76e6b1` | `1127cbdc9479778ffd25954c9b810415d5e36a1d` |
| Matching supplier | `e2f1a71e6412648d1ccb611dc602639aaf008c61` | `78d21a5a7496a20f2079b581d97f07a9dc65ff91` |
| Early main | `a7878b09e0aeaac0038e1fd2480a29f89fab2fce` | `bdc795898b98a7db152a472cd071af180c7688b6` |
| Intermediate main | `762f6f9017aab526c4eef808b218ea54df44732b` | `75dd38dba69553df6b49dd599cd3dde4c2900f87` |
| Final main readback | `4ec1a2b6ed5f6b40ddcded8f5d0c419d23022ec5` | `590c6c4df1aca70173733659b08b8a7998b2aba9` |
| [Owner R5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a7c1bb18b7cf26ec8b00a70b3472a76b829475f1/formal) | `a7c1bb18b7cf26ec8b00a70b3472a76b829475f1` | `847c23870b83befbdc188b49d8e9ecd259fc38e7` |

P gives the actual graph. `YM/CF/Matter/Rep.lean:27–31,79–130` and `Pair.lean:23` specify the adjoint and pairing. Under `YM/CF/Lattice/`, see `Cliff.lean:14–34`, `Frame.lean:27–72,90,120`, `Anti.lean:67–96`, `Frequencies.lean:31–42,74–105` and `Overlap.lean:52–58` for actual spin, shifts, four negative seams, flat normalization and half-overlap. `YM/CF/Operator/Series.lean:18–35,71–97,138–139` supplies the sign and safe band. `YM/CF/Fock/Laplace.lean:34`, `Volume.lean:32`, `PfMinor.lean:52` and `YM/Gauge/MatrixGroup.lean:194–200` enter through the ordered Pfaffian and Haar clients. No use is made of faithfulness of chiral matter on the center.

**Owner comparison.** R5 advanced from R4 while this lane ran. I assembled R5 separately against the pinned authorized donor, without compiling its new paper statements. Of 45 pinned inputs the only difference from P was `lakefile.toml`, SHA-256 `72389a6f6da12c0e6cd7042532762df3fd43e063acb94d362245ffeaf4b348d0`. This check does not identify the new target with the current integral. [Paper/Target.lean lines 35–47](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a7c1bb18b7cf26ec8b00a70b3472a76b829475f1/formal/overlay/Paper/Target.lean#L35-L47) uses a small fundamental cutoff of $1/1000$, an underlying gauge lattice of side $2N$, and cuts at $N/2$. The D11 supplier here keeps the corrected compact gauge weight, the direct side-$N$ Cartan links and the four `anticut` seams at coordinate $-1$. A seam relocation, fine-link realization, support comparison and field and source transport would need separate proofs to move this result to that target. No guarded fundamental index result, no universal external index law and no equality of inequivalent twists is imported.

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
| `e2f1a71e6412648d1ccb611dc602639aaf008c61` | `libfile_fde3_f-3147c5ea2c0881919321d5e0a3f243f4_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-a5d7f438c96c8191b1d78cee9d42f092_ac4d8ffdf50881918bae4c0128691740` |

The matching ZIP has SHA-256 `b1c965295faaaf1e3433a0f10eb167bee16429ee6680d112458e96577db05e2d` and lane tree `8c3e68d5db21b23c97f6e3d6b2103651547f5dfc`. Together with its imports the matching graph contains 163 modules. The only imports directly from that graph in this lane are `PhysicalSeed` and `MatchingGap`. The main readback contains the exact Cartan tree. The side-20 and matching packets remain separate dependencies. The earlier matching results are geometric and spectral theorems on the actual operator. No earlier standalone analytic claim about arbitrary chiral sectors is assumed.

The Cartan ZIP has SHA-256 `81a0c2c4d4136f715922d3cec60b613a2c664c58f4551483c936b6f9cdbd7e99`, lane tree `a91bb12f53fbe86080e71885289d62a74d102bad`. Key inputs are `MagneticLift`, `CartanPhase`, `MagneticShift`, `CartanTransport`, `ChargedIndex`, `OddCoefficient`, `FiniteTest.firstLine` (in namespace `Actual1655.EvenFlux`) and `HolonomyIndex`. This proof uses no `PinTest` and supplies no numerical inverse.

The side-20 ZIP has SHA-256 `d95428b98360616a5718bb8d27d67b72ae57ee3501bb73b83afce819aced997c` and lane tree `8e59a68c42080363b151f5adba464638e478bd8e`. We reuse the ordered-label and frame definitions, generic plane orbit and spin identities, positive-root comparison, polar sandwich, GW low-mode criterion and integrated equivalences. The fixed numerical side-20 bounds are not inputs to the uniform theorem. The matching supplier uses these lemmas with explicit variable-angle estimates.

The first ZIP contains `dependencies/pfaffian.zip` at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. The even-witness ZIP has SHA-256 `facef70eec4fcbc4599006274d4065ab4b01528e19f0b2fca2b6eab690559dc8`. Its `ExternalEven.lean:19–54` supplies the exact label and sheet cochain. `ChangeFaces.lean:100–176,190,244ff` supplies sign recentering, Haar transport and the fixed-row source pullback. `LiftTest` imports that graph. The spectral packet `TraceIndex.lean`, `Chiral.lean`, `Leading.lean:28–68` and `Supported.lean` supply the finite trace, chiral counting, integrated leading criterion and strict positivity on support. `Factor.lean` and `Vacuum.lean` fix the oriented single Pfaffian. The prior support packet `Pauli.lean`, `Rotate.lean`, `TensorBound.lean`, `Collar.lean` and `Integral.lean` give the basis, represented cap and actual gauge density. The original scalar frame, `Safe` eigenvalue calculus and `Series.lean:46–79` provide the polynomial truncation bound.

## Exact replay

Python 3.12.14 and SymPy 1.14.0 were used here. The graph uses official Linux Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The prerequisite build checks nine manifest revisions. This is a 4.32 client, with no 4.19 compatibility claim. The trusted setup consists of the previously source-built P, packages and compiler. A fresh setup uses the authorized donor and P's `formal/port.py assemble` with the bounded source build instructions in `actual_pf_client/RUN.md`, `actual_spectral_mass/RUN.md` and `actual_even_witnesses/RUN.md`. Include `lake build YM.CF.Fock.PfMinor` and `lake build YM.CF.Lattice.Bare`, each with `LEAN_NUM_THREADS=2`. No binary cache access is required.

The prerequisite commands through the matching log comparison reproduce the already built input graph. The new build reused those objects in place. Replace local roots as necessary. Generate `Cubical.lean` with `git show 6368cc44e605f9aba49d433187a4075580a5194e:n1/research/overlap_formal_center_sector_20261230/topology/Cubical.lean` if it is absent. `/tmp/assembled1655` and `/tmp/new1655` are P and L assembled against the same donor. Start with fresh output directories when recreating each graph. The second even replay with `--final` extends its first output directory.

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
cd /workspace/nonmatching1655/n1/research/overlap_formal_center_sector_20261230/actual_odd_nonmatching_witness
set -eu
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
unset LEAN_PATH
python3 -I -B -u replay.py /workspace/scratch/Issue1655-even-witnesses-2b107162d1.zip /tmp/jet-deps /tmp/jet-base /tmp/non-final /workspace/scratch/Issue1655-odd-cartan-d091dda70d.zip /tmp/odd-joint /workspace/scratch/Issue1655-odd-minimal-6fc2fe20e9.zip /tmp/min-fresh /workspace/scratch/Issue1655-odd-uniform-e2f1a71e64.zip /tmp/uni-exact > /tmp/non-final.log 2>&1
cmp /tmp/non-final.log replay.txt
```

The matching prerequisite log hash is `080a661a91c9cf6e84d581a9c43d967bb6f66334704ba8b5d9cd392765a3b98e`. The final build used fresh `/tmp/non-final`. Its transcript [replay.txt](replay.txt) has SHA-256 `8f1faeb6af723b943b8ff90fdce0479b2700d9c720916cae11f794f6e8500859`. The runner requires exact hashes of the four immediate input ZIPs and 163 prerequisite objects. It checks that all 56 new modules are reached by `OddGap`. Modules are scheduled by imports, at most three concurrent `lean -j1 -DwarningAsError=true` processes. Reports are sorted by module. Each module line gives SHA-256 of source and compiled object and the number of audits. All objects matched the incremental development outputs byte for byte. The `build.json` paths are absolute. Regenerate the previous builds after moving them. As with any replay using compiled prerequisites, this comparison trusts the source-built YM and Mathlib graph and Lean distribution.

There are 199 audited theorems and lemmas. Four finite-table reports use only `propext`. The other 195 use `propext`, `Classical.choice` and `Quot.sound`. No added axiom, placeholder, unsafe implementation, native decision procedure or Python oracle enters a proof. The proof of the 24 signed reductions uses `decide +kernel`.

### Kernel replay

I ran `leanchecker` in two invocations as the companion estimate was added. The combined output is [kernel.txt](kernel.txt), SHA-256 `1d56eb735650a17d31667796b6aad6120b95b0c49c2bc88905da3304500026e8`. It checks each named module’s declarations against the imported environment with the same Lean kernel. This is an extra check on the new declarations. It leaves the trust assumptions on imports and the kernel in place. With the final tree, exclude both the companion files and `OddGap` from the first invocation. The latter did not yet exist at that stage. For a replay with only the fresh directory, substitute `/tmp/non-final` for `/tmp/nonObj1655` in the import path and omit the directory comparison.

```bash
set -eu
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH LEAN_NUM_THREADS=1
export LEAN_PATH=/tmp/nonObj1655:/tmp/uni-exact:/tmp/min-fresh:/tmp/odd-joint:/tmp/jet-base:/tmp/jet-deps:$(python3 -I -B -c "import json; print(':'.join(json.load(open('/tmp/jet-deps/build.json'))['paths']))")
leanchecker -v $(printf '%s\n' *.lean | sed 's/\.lean$//' | grep -Ev '^(Companion|OddGap)') >/tmp/non-kernel-core.log 2>&1
leanchecker -v CompanionMode CompanionGap OddGap >/tmp/non-kernel-extra.log 2>&1
diff -qr /tmp/nonObj1655 /tmp/non-final
cat /tmp/non-kernel-core.log /tmp/non-kernel-extra.log > /tmp/non-kernel-combined.log
diff -u <(sort /tmp/non-kernel-combined.log) <(sort kernel.txt)
```

The disposable R5 comparison above ran from the new lane.

```sh
set -eu
dir=$(mktemp -d /tmp/non-compare.XXXXXXXX)
git -C /workspace/nonmatching1655 archive a7c1bb18b7cf26ec8b00a70b3472a76b829475f1 formal | tar -xf - -C "$dir"
python3 -I -B "$dir/formal/port.py" assemble /tmp/donor1655 "$dir/current" >/tmp/non-compare.log 2>&1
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

## Independent checks and review

The runner finishes with three exact Python programs, all invoked via `python3 -I -B`. [check_permutations.py](check_permutations.py) parses the 24 Lean rows and checks the lift, all 9,216 candidates on these rows, 72 orientation-preserving solutions and 96 deliberately flipped signs. [check_estimates.py](check_estimates.py) uses a Pauli construction, noncommuting formal variables and rational arithmetic. Reversing the 30 edge changes the selector matrix even though the positive-grade spectrum alone cannot detect that reversal. The test rejects that matrix and a reversed grading, a wrong mixed-commutator sign and an omitted Gram term. [check_winding.py](check_winding.py) evaluates every site at sides 20, 22 and 24 with exact monomial phases. It tests the four AP seams, 34,849,536 ordered Weyl rows and 2,904,128 intertwiner rows. The direction-2 central power is negative without compensation and positive with compensation. These checks are regressions. All-side conclusions are Lean theorems.

The original two-plane tensor estimate does not carry through an integral shear. In the complete case, discarding the extra commutators leaves too small a scalar lower bound. The signed mixed squares correct that defect. A first unaveraged triangle argument loses separation at the coarse end of the chosen angle interval. The paired spin inequality restores it. The interpolation itself has a certified bound below `Safe`, resolved by the sign-preserving Newton step. These weaknesses concern the attempted estimates. No small physical eigenvalue follows from those failed estimates.

All contributors and reviewers were same-family AI. `blocking` proved the physical site equivalences, powers and AP compensation, supplied the winding check, and reviewed `SignedOffset` and the interpolation signs. `registry` supplied the magnetic and spin bounds, oriented table and independent permutation check, and reviewed the all-label clients, mixed estimates and final charged gap. `audit1655` supplied the pencil, noncommuting perturbation, full-label index, spin lift and companion-mode proofs, and reviewed the scalar and signed transfer. The lead proved the uncertainty and mixed floor, commuting shear cost, physical path and triangle traces, signed-axis and real-offset transport, positive-block bounds, all-label counts, integral and quantitative gap clients, and ran the exact checks and builds. Compiler diagnostics caught redundant simplifications in the Gram proof and an association error before the strict clean builds. No human review, cross-family acceptance or score change is claimed.

The next open finite input for `[m]Z` to lead is the support-wide lower nullity condition in `odd_integral`. A uniform bound on the general gauge law would require additional analysis.
