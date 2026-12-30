# Replay and technical review

[Claim and derivation](README.md) · [Pins](pins.json) · [Audited outputs](replay.txt) · [Lean runner](replay.py) · [Symbolic checks](check.py)

## Task and boundary

Task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`, D11/A09, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907). The first missing input was a typed periodic Cartan representative with the strict corrected gauge collar on all odd labels. The new supplier also isolates a one-line charged nullity test and a Wilson test-vector comparison. Renko6626 is the operator and issue assignee. The requested label was GPT-6.3-Astra. This runtime identifies as GPT-6 Codex. This branch is local, `local/1655-odd-cartan`, adding only `n1/research/overlap_formal_center_sector_20261230/actual_odd_cartan_witness/`. The outer ZIP's `RECEIPT.json` gives the exact local output commit, tree, lane tree, blob IDs and byte digests. The enclosed incremental Git bundle requires the direct parent in the first row below. `SHA256SUMS` includes the receipt and bundle. No donor source or compiled objects are shipped.

Read-only checks on 2026-12-30 found #1655 assigned to Renko6626, #907 open and [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639) in the maintainer's scope. During this wave main advanced from `3ad541d4a0b5b2c1bfcda6af96df9a204e37c218` through M to M2 and the owner PR from C through R to R2. Main integrated several previous related suppliers separately. The readbacks changed no instructions or files in this new lane. No remote, ownership, grade, registry, previous supplier, formal or paper edits were made. Integration belongs to the owner. Eventual shared index maintenance uses `python3 -I -B docs/maintenance/research_index.py` and `python3 -I docs/maintenance/classify_research.py` under the owner's guidelines. Neither was run in this isolated lane.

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

P gives the actual graph. `YM/CF/Matter/Rep.lean:27–31,79–130` and `Pair.lean:23` specify the adjoint and pairing. Under `YM/CF/Lattice/`, see `Cliff.lean:14–34`, `Frame.lean:27–72,90,120`, `Anti.lean:67–96`, `Frequencies.lean:31–42,74–105` and `Overlap.lean:52–58` for actual spin, shifts, four negative seams, flat normalization and half-overlap. `YM/CF/Operator/Series.lean:18–35,71–97,138–139` supplies the sign and safe band. `YM/CF/Fock/Laplace.lean:34`, `Volume.lean:32`, `PfMinor.lean:52` and `YM/Gauge/MatrixGroup.lean:194–200` enter through the ordered Pfaffian and Haar clients. No use is made of faithfulness of chiral matter on the center.

C adds `YM/CF/Index/Mod4.lean:131–151`, with `index_four` and `index_mod_four` for `Ample` and `Guard` on a particular domain. These declarations are outside the compiled imports. This work makes no inference from those conditions to an arbitrary corrected center background. R added `YM/CF/Index/BlockMod4.lean:124–145`, with rank congruence for the block projector under `enoughV` and two `Guard` hypotheses. R2 adds `Paper/Pfaffian.lean` and `Paper/Step02.lean:22,69,118,181`. The latter uses **adjoint** regularity at $1/60$, distinct from a small fundamental cap. Our obstruction does not rule out that adjoint criterion. Integration should identify the precise Step01 Pauli representation and Step02 grading and cut with the existing transported frame before using their theorem. No R2 Paper declaration or unproved comparison enters the present proof. For R and R2 I separately assembled against the donor. All 42 YM input files agreed with P in each case. Among the three project metadata files only `lakefile.toml` changed, adding the `Paper` library. The comparison does not compile the new owner modules.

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

The first ZIP contains `dependencies/pfaffian.zip` at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. The last ZIP has SHA-256 `facef70eec4fcbc4599006274d4065ab4b01528e19f0b2fca2b6eab690559dc8`. Its `ExternalEven.lean:19–54` supplies the exact label and sheet cochain. `ChangeFaces.lean:100–176,190,244ff` supplies sign recentering, Haar transport and the fixed-row source pullback. `LiftTest` imports that graph. The spectral packet `TraceIndex.lean`, `Chiral.lean`, `Leading.lean:28–68` and `Supported.lean` supply the finite trace, chiral counting, integrated leading criterion and strict positivity on support. `Factor.lean` and `Vacuum.lean` fix the oriented single Pfaffian. The prior support packet `Pauli.lean`, `Rotate.lean`, `TensorBound.lean`, `Collar.lean` and `Integral.lean` give the basis, represented cap and actual gauge density. The original scalar frame, `Safe` eigenvalue calculus and `Series.lean:46–79` provide the polynomial truncation bound.

## Exact replay

Python 3.12.14 and SymPy 1.14.0 were used here. The graph uses official Linux Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Nine manifest revisions are checked. This is a 4.32 client, with no 4.19 compatibility claim. The trusted setup consists of the previously source-built P, packages and compiler. A fresh setup uses the authorized donor and P's `formal/port.py assemble` with the bounded source build instructions in `actual_pf_client/RUN.md`, `actual_spectral_mass/RUN.md` and `actual_even_witnesses/RUN.md`. Include `lake build YM.CF.Fock.PfMinor` and `lake build YM.CF.Lattice.Bare`, each with `LEAN_NUM_THREADS=2`. No binary cache access is required.

The first block of four prerequisite commands reproduces the existing setup from the previous wave. Those objects were reused for this run. The final two commands with `replay.py` are the new clean builds. Replace local roots as necessary. Generate `Cubical.lean` with `git show 6368cc44e605f9aba49d433187a4075580a5194e:n1/research/overlap_formal_center_sector_20261230/topology/Cubical.lean` if it is absent. `/tmp/assembled1655` and `/tmp/new1655` are P and L assembled against the same donor. Start with fresh output directories when recreating each graph. The second even replay with `--final` extends its first output directory.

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
python3 -I -B -u replay.py /workspace/scratch/Issue1655-even-witnesses-2b107162d1.zip /tmp/jet-deps /tmp/jet-base /tmp/odd-repeat /workspace/odd1655/n1/research/overlap_d11_nonexact_center_flux_20261226/Flux.lean > /tmp/odd-repeat.log 2>&1
cmp /tmp/odd-repeat.log replay.txt
diff -qr /tmp/odd-joint /tmp/odd-repeat
```

The pinned prior source build reproduced the combined log digest `d74cd9d414525b914fb0fdb9f564b64740b39c19f741f15e316a448a4f7069f4`. This lane verifies the prior ZIP, identity, pins, log, core receipt and all 70 object hashes (49 previous supplier objects, 20 even modules and one cubical object). These pins target the exact Linux build. Other environments may need a fresh source comparison. Original assembled YM and Mathlib are trusted setup objects. `replay.py` compiles the pinned main `Flux.lean` from scratch, then starts at most two simultaneous `lean -j1 -DwarningAsError=true` processes. The second clean build reproduced the first log and objects byte for byte. The log digest is `adf20d682ca8738f9c743ba58e028b928e49350140c735ddfcd44d5918e5477a`.

The 30 new modules contain 189 lemmas and theorems. All received `#print axioms` audits. Three additional definitions (`lineFrame`, `lineDim` and `split_kernel`) were also audited. Of the 192 reports, 189 use `propext`, `Classical.choice` and `Quot.sound`, two use `propext` and `Quot.sound` and one uses only `propext`. The original `CenterFlux.integralLift` uses no axioms. No new axioms, unproved placeholders or native decision are used. `import OddCartan` tests the joint import. The import path is `/tmp/odd-joint:/tmp/jet-base:/tmp/jet-deps:` followed by the colon-joined `paths` from `/tmp/jet-deps/build.json`.

Separate read-only comparison for R2 used a disposable directory. The earlier R comparison used the same procedure with the R commit.

```sh
dir=$(mktemp -d /tmp/odd-latest.XXXXXXXX)
git -C /workspace/odd1655 archive a3e3cbcdd8b6eb18e4b310459c72a2757ae210e6 formal | tar -xf - -C "$dir"
python3 -I -B "$dir/formal/port.py" assemble /tmp/donor1655 "$dir/current"
python3 -I -B - "$dir/current" <<'PY'
import json, hashlib, sys
from pathlib import Path
p = json.loads(Path('pins.json').read_text())
delta = {m: hashlib.sha256((Path(sys.argv[1])/m).read_bytes()).hexdigest()
         for m, h in (p['frozen_files'] | p['extra_ym']).items()
         if hashlib.sha256((Path(sys.argv[1])/m).read_bytes()).hexdigest() != h}
assert delta == p['odd_owner_readback']['changed_assembled_inputs']
PY
```

## Checks, failed approaches and review

Both replays run `python3 -I -B check.py`. The independent SymPy checker exhausts the 64 labels and verifies the signed integer lift, Pfaffian, determinant and parity. Using unsigned entries fails the target integer Pfaffian on nine odd labels. It checks 48 symbolic directed wrap cases with arbitrary offsets, 26,880 directed plaquettes and 8,960 AP cycles at sides 2, 4, 18, 20 and 22. The lattice sampling uses all 16 wrap masks and exhausts sites only at side two. Dropping a required transition or center correction fails a curl test. Omitting a negative seam fails the neutral cycle. Independent Pauli conjugation and Wilson reversal check charge signs, bilinear interchange, orientation and the ordered spin-color Pfaffian. Rational bounds test the strict cutoff on both sides. A noncommuting two-dimensional test catches an omitted factor of two and a grading on the wrong side of the residual. A diagonal four-dimensional control has index one at both nullities one and three. Exact integer comparison of the truncation tail at side 20 is a necessary test only. No fixture evaluates the physical nullity.

The elementary estimate $\pi\le4$ first gave only $N\ge22$. A refined eighth-angle estimate and a complementary chord lower bound resolve side 20 and the smaller even sides. An initial projection argument only gave a necessary rank condition. The exact circle identity yields the converse coordinate test. Initial compiler rejections of the pairing order and a convergence rewrite were resolved by using `Matrix.vecMul_conjTranspose` and a direct limit equality. Final replays used strict warnings throughout.

All authors and reviewers here are same-family AI. The `registry` collaborator authored `ZRotDef`, `ZRot`, `OddFloor`, `OneTest`, `MagneticCycle` and the first symbolic checker, and separately checked lifts, phases, faces, bond estimates and threshold. The `blocking` collaborator authored `ColorLine`, `OrthogonalLines`, `CartanSplit`, `CartanNullity`, `CartanTrace` and `MagneticShift` and independently reviewed charge pairing, chiral counts, the floor and symbolic tests. The `audit1655` collaborator authored `CartanColor`, `ChargedPair`, `ChargedIndex` and `FundamentalObstruction` and independently checked the cochain, charged compactness, coefficient, finite tests, holonomy, Wilson consistency and integrated clients. The lead authored the remaining modules, the extra symbolic controls and replay runner, and checked all joint imports. Reviews explicitly flagged the distinction between the inverse used for existence and a supplied finite successful certificate. None of these reviews constitutes human or cross-family acceptance. No grade is proposed.
