# Replay and technical review

[Claim and derivation](README.md) · [Pins](pins.json) · [Audited outputs](replay.txt) · [Lean runner](replay.py) · [Symbolic checks](check.py)

## Task and boundary

Task `overlap-formal-center-sector-20261230`, route `adjoint_overlap`, D11/A09, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655), [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907). The first missing input was nonvanishing of the compressed right block near the flat resonance in each of seven cut labels. The new supplier proves the full quadratic limit and its finite positivity consequences. Renko6626 is the operator and issue assignee. The requested label was GPT-6.3-Astra. This runtime identifies as GPT-6 Codex. This branch is local, `local/1655-cut-jet`, adding only `n1/research/overlap_formal_center_sector_20261230/actual_cut_jet/`. The outer ZIP's `RECEIPT.json` gives the exact local output commit, tree, lane tree, blob IDs and byte digests. The enclosed incremental Git bundle requires the direct parent in the first row below. `SHA256SUMS` includes the receipt and bundle. No donor source or compiled objects are shipped.

Read-only checks on 2026-12-30 found #1655 assigned to Renko6626, #907 open and [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639) in the maintainer's scope. During the work main advanced from `8a29402082e1cfb14d17cb725f009726eb8cc08e` to M and the owner PR from L to C. The priority and agent instructions and the pinned topology and flat subtrees were unchanged by that last main advance. No remote, ownership, grade, registry, previous supplier, formal or paper edits were made. Integration belongs to the owner. Eventual shared index maintenance uses `python3 -I -B docs/maintenance/research_index.py` and `python3 -I docs/maintenance/classify_research.py` under the owner's guidelines. Neither was run in this isolated lane.

| Input | Commit | Tree |
|---|---|---|
| [Main parent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d) | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| [November donor](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0) | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| [Frozen P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/formal) | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| Earlier owner L | `8757e63716e14272c5301d99d98d2c37ea8e71e3` | `f8e7acfc19cf385c5b570c43f77910f548869e8c` |
| [Owner C](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b9162c61bbe5ad916515d6cb21d6e8b3774c0e29/formal) | `b9162c61bbe5ad916515d6cb21d6e8b3774c0e29` | `9c370a90e7f04e96862acb4c1cf6e0bb2e94fe4b` |
| Main readback M | `d3456309786b06de9f4e121bdb2a37dda6f3814f` | `6ddb2652c607ee1394a8adb066882dfb4cd6cdec` |
| [First-wave inputs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6368cc44e605f9aba49d433187a4075580a5194e/n1/research/overlap_formal_center_sector_20261230) | `6368cc44e605f9aba49d433187a4075580a5194e` | `18478d1b6332113d6a63628d1a5642577ea2c919` |

P gives the actual graph. `YM/CF/Matter/Rep.lean:27–31,79–130` and `Pair.lean:23` specify the adjoint and pairing. Under `YM/CF/Lattice/`, see `Cliff.lean:14–34`, `Frame.lean:27–72,90,120`, `Anti.lean:67–96`, `Frequencies.lean:31–42,74–105` and `Overlap.lean:52–58` for actual spin, shifts, four negative seams, flat normalization and half-overlap. `YM/CF/Operator/Series.lean:18–35,71–97,138–139` supplies the sign and safe band. `YM/CF/Fock/Laplace.lean:34`, `Volume.lean:32`, `PfMinor.lean:52` and `YM/Gauge/MatrixGroup.lean:194–200` enter through the ordered Pfaffian and Haar clients. No use is made of faithfulness of chiral matter on the center.

C adds `YM/CF/Index/Mod4.lean:131–151`, with `index_four` and `index_mod_four` for `Ample` and `Guard` on a particular domain. These declarations are outside the compiled imports. This work makes no inference from those conditions to an arbitrary corrected center background. For comparison I extracted C's `formal` to a disposable directory and ran its assembly script. All 42 YM source files corresponding to built objects in P, plus the three project metadata files, agreed byte for byte. The comparison does not compile C's new modules.

The first-wave `topology/Cubical.lean` blob is `15fa5fd3bd7161c6ae6c26abcce7ff750a556066` with SHA-256 `8b7ecb0adc74d46cc836721b364090b02debab2e607c3b4d2803dc7adc10cc3c`. The `flat/deformation.md` sections 1–3 input has SHA-256 `3b875cc8fd898936d551a3f31fb54531cff6f59168a57f4f2d7cf4c15e25c4fd`. See also [D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/independent_volume/anchors.md#L16-L29), [source rules](../../overlap_d11_nonexact_center_flux_20261226/sources.md), [gauge weight](../../overlap_adjoint_20261205/gauge_weight.md) and [spectral mass](../../overlap_adjoint_20261205/spectral_mass.md) on the main parent.

## Prerequisites

Each packet's commit, tree, lane tree, path and ZIP hash are in `pins.json`. Inputs are separate for review. No merge of previous lanes is needed.

| Packet commit | Library ZIP | Library Base64 text |
|---|---|---|
| `e3e62d0e2ee696eaca6c353433b8f178c23ff52a` | `libfile_fde3_f-222f732fe52c8191941ae631fd9443d7_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-16374ea1fd34819190d3acae3b570cbe_ac4d8ffdf50881918bae4c0128691740` |
| `cf6cf904524f4c7c78e0d26bf306c64240abc48e` | `libfile_fde3_f-014acd4351a08191836c1264893f3f1e_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-c4c47cd35ef08191823ae4e851a23366_ac4d8ffdf50881918bae4c0128691740` |
| `863ebcae41a0d6cfca0b2ce6a9da2fa39205e1bf` | `libfile_fde3_f-231bd3c7158c8191993d83cd5da3964a_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-2f6e8bff88188191a35753c7560711b3_ac4d8ffdf50881918bae4c0128691740` |
| `2b107162d1df866554214fd5acec0e7c8973f3ef` | `libfile_fde3_f-3f729f36572c81918e430219cd4bba45_ac4d8ffdf50881918bae4c0128691740` | `libfile_fde3_f-cbaf1e4be0208191a737ae4215e20fd0_ac4d8ffdf50881918bae4c0128691740` |

The first ZIP contains `dependencies/pfaffian.zip` at `b052ad2d600422a39d28ff89a068b74c13c8c0de`. The last ZIP has SHA-256 `facef70eec4fcbc4599006274d4065ab4b01528e19f0b2fca2b6eab690559dc8`. Its `LiftTest.lean:36–71,103–153` defines the path, basis, reduced block and client. `CutSpin.lean:16–44,80–108` fixes $K$ and its Gram and determinant tests. `CutLabels.lean:16–27`, `CutPath.lean:51–87` and `QSeam.lean:16–49` give the chosen partition, phase and actual lifts. `Reduction.lean:25–65`, `ExternalEven.lean:19–54,82–90,115–125` and `ChangeFaces.lean:130–144,198–240` supply the solve, labels and change of variables. The spectral packet `Factor.lean:81–93`, `Vacuum.lean:53–64`, `Leading.lean:83–104` and `Supported.lean` give the oriented square, sign and integrated criterion. These typed inputs embed no Taylor hypothesis about the new path.

## Exact replay

Python 3.12.14 and SymPy 1.14.0 were used here. The graph uses official Linux Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35` and Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. Nine manifest revisions are checked. This is a 4.32 client, with no 4.19 compatibility claim. The trusted setup consists of the previously source-built P, packages and compiler. A fresh setup uses the authorized donor and P's `formal/port.py assemble` with the bounded source build instructions in `actual_pf_client/RUN.md`, `actual_spectral_mass/RUN.md` and `actual_even_witnesses/RUN.md`. Include `lake build YM.CF.Fock.PfMinor` and `lake build YM.CF.Lattice.Bare`, each with `LEAN_NUM_THREADS=2`. No binary cache access is required.

The actual replay used the following paths, with the even packet independently decoded into the displayed scratch directory. Replace local roots as necessary. Generate `Cubical.lean` with `git show 6368cc44e605f9aba49d433187a4075580a5194e:n1/research/overlap_formal_center_sector_20261230/topology/Cubical.lean` if it is absent. `/tmp/assembled1655` and `/tmp/new1655` are P and L assembled against the same donor. Use previously nonexistent output directories for the four builds below.

```sh
export PATH=/tmp/lean-4.32.0-linux/bin:$PATH
unset LEAN_PATH
cd /workspace/scratch/even-review.cpY2E93Q/n1/research/overlap_formal_center_sector_20261230/actual_even_witnesses
nice -n 5 python3 -I -B -u prepare.py /tmp/assembled1655 /workspace/scratch/Issue1655-actual-pf-e3e62d0e2e.zip /workspace/scratch/Issue1655-support-transport-cf6cf90452.zip /workspace/scratch/Issue1655-spectral-mass-863ebcae41.zip /tmp/jet-deps --base /workspace/jet1655 --donor /tmp/donor1655 --port /tmp/frozen1655 --later /tmp/new1655 > /tmp/jet-prepare.log 2>&1
nice -n 5 python3 -I -B -u replay.py /tmp/jet-deps /tmp/jet-base /tmp/evobj/Cubical.lean > /tmp/jet-core.log 2>&1
nice -n 5 python3 -I -B -u replay.py /tmp/jet-deps /tmp/jet-base /tmp/evobj/Cubical.lean --final > /tmp/jet-core-final.log 2>&1
cat /tmp/jet-prepare.log /tmp/jet-core.log /tmp/jet-core-final.log | cmp - replay.txt
cd /workspace/jet1655/n1/research/overlap_formal_center_sector_20261230/actual_cut_jet
python3 -I -B -u replay.py /workspace/scratch/Issue1655-even-witnesses-2b107162d1.zip /tmp/jet-deps /tmp/jet-base /tmp/jet-fresh > /tmp/jet-fresh.log 2>&1
cmp /tmp/jet-fresh.log replay.txt
python3 -I -B -u replay.py /workspace/scratch/Issue1655-even-witnesses-2b107162d1.zip /tmp/jet-deps /tmp/jet-base /tmp/jet-repeat > /tmp/jet-repeat.log 2>&1
cmp /tmp/jet-repeat.log replay.txt
diff -qr /tmp/jet-fresh /tmp/jet-repeat
```

The 49 previous supplier objects, exact cubical input and 20 even modules were rebuilt. The prior combined log reproduced SHA-256 `d74cd9d414525b914fb0fdb9f564b64740b39c19f741f15e316a448a4f7069f4`. `replay.py` checks the prior ZIP, identity, prior source pins, prior log, core receipt and every one of those 70 object hashes before compiling. These object pins track the exact Linux build, so another environment may require a distinct reproducibility check. The original assembled YM objects and Mathlib were reused. The new stage runs at most two simultaneous `lean -j1 -DwarningAsError=true` processes, each building a fresh module. To import the end results, set `LEAN_PATH` to `/tmp/jet-fresh:/tmp/jet-base:/tmp/jet-deps:` followed by the ordered colon-joined `paths` list from `/tmp/jet-deps/build.json`.

The two runs of all 17 modules produced identical object directories and log SHA-256 `4d4d3c3b966b0f86fd500372d22cc1863e921225f864227ff98a36c5c9efd284`. All 126 theorem and lemma declarations emitted checked `#print axioms` reports, each exactly `propext`, `Classical.choice` and `Quot.sound`. No unproved declaration or native decision procedure enters the proof. The two runs also executed `python3 -I -B check.py`.

Separate read-only comparison with C used the following commands, outside all tracked source directories.

```sh
dir=$(mktemp -d /tmp/jet-port.XXXXXXXX)
git -C /workspace/jet1655 archive b9162c61bbe5ad916515d6cb21d6e8b3774c0e29 formal | tar -xf - -C "$dir"
python3 -I "$dir/formal/port.py" assemble /tmp/donor1655 "$dir/current"
python3 -I -B - "$dir/current" <<'PY'
import json, hashlib, sys
from pathlib import Path
p = json.loads(Path('pins.json').read_text())
for name, digest in (p['frozen_files'] | p['extra_ym']).items():
    assert hashlib.sha256((Path(sys.argv[1]) / name).read_bytes()).hexdigest() == digest
PY
```

## Checks, failures and review

The exact SymPy checker independently constructs Pauli conjugation and the gamma matrices. It checks 64 signed seam continuations, $N=2$ and the excluded $N=1$ degeneracy, seven masks and 224 signed spin and harmonic cases, including the $(0,2)$ entry. It solves the polar series through order two for a compressed symbol over $k^2=w^2-r^2$ with free real diagonal quadratic terms. Right and adjoint Schur coefficients are $+K$ and $-K$, doubling the operator gives $2K$ and the skew test yields $4K$. Negative controls change a seam, shift orientation, normalization, derivative factor and matrix order. The wrong-order residual has entry $2(w+1)/(r+1)$. These are exact algebraic consistency tests. The proof of the full lattice limit comes from Lean, without assuming that this compressed symbol is an invariant subsystem of the nonlinear path.

An early strategy excluded persistence of a normalized four-column kernel frame. That alone would have required a rank argument and would not have evaluated the reduced limit. The exact circle and skew identities give both the limit and direct determinant proof. The final code retains only the multiplier and compression used in that proof. Joint import review found a duplicate helper name, resolved by using `turnResponse`. An early determinant replay rewrote inverse powers in the wrong direction. The final formula uses `inv_pow` followed by `← pow_mul`, with strict warnings enabled.

All contributors and reviewers were same-family AI. The lead authored `JetDefs`, `Energy`, `Persistence`, `JetVelocity`, `Balance`, `LimitBalance`, `CutJet`, `CutPositive`, `DetJet` and the verifier. The `blocking` collaborator authored `JetModes`, `JetSolve`, `CutEntry` and `CutRoot` and reviewed `Polar`, `JetGram`, `JetPath` and `JetBlock`. The `audit1655` collaborator authored `JetPath` and `JetBlock` and independently reviewed the modes, velocity, multiplier, solve, Clifford entries and symbolic tests. The `registry` collaborator authored `Polar`, `JetGram` and the symbolic checker and independently reviewed the balance, convergence, integration, determinant and root arguments. The lead added the explicit common-entry and order-residual controls. The reviews cover sign, seams, spin normalization, dimensional factors, assumptions and the scope of the Haar conclusion. They confer no human or cross-family acceptance. No grade is proposed. The [remaining estimates](README.md#limits-and-next-use) are distinct from this finite signed result.
