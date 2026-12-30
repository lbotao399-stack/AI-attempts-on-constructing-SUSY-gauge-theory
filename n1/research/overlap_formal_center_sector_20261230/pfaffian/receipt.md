# Source and replay receipt

## Revisions and attribution

Human operator Renko6626. The requested configuration on #1655 is
GPT-6.3-Astra. The active agent identifies as OpenAI Codex based on GPT-6.
No finer runtime label or reasoning setting was independently verified.
The Pfaffian lane authored the transform, adapter, Lean source, first
symbolic suite, low-list reduction and obstruction. Codex subtask
`spectrum` authored the degree/strata argument and second symbolic suite.
Codex subtask `lean_setup` prepared isolated compilers, dependency trees
and header metadata. Codex subtask `degree_review` performed the separate
same-family AI review below. No external human or cross-family review
is represented.

Live GitHub reads covered [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
and [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
(both assigned to Renko6626), [#1639 and its coordination comment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8194682211),
[#914](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/914#issuecomment-8092787947),
[#936](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/936)
and the [November handoff](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/268).
Observed PR ref `8757e63716e14272c5301d99d98d2c37ea8e71e3` had advanced.
All port conclusions below are for the separately frozen revision only.

| Input | Commit | Tree |
|---|---|---|
| main | `2132234d97c878a75827fbc268fe8642d228f42d` | `967f700802ecee881992ac170871f40dbf43e6eb` |
| #1639 frozen | `f16318c1a7f9c442db24e901d70bd5e6a54a14a5` | `e8df6fc3b0e18f4d3445a6c61b0649a72366b286` |
| November chiral | `986dd35e0c0c930b90b0cd5886fb066ff7126be0` | `91795db484ac3175bc4de69403ee9ddd356db381` |
| #907 input | `2ceab7367bc3dd79ec7c26d7ad9fa9b5a3629250` | `a13908134dc7fa3fa1c5d8993ea6e819ed4fe0d5` |
| #914 primary | `67aea1b299a523e7915c2d114ba5f2188f0dc623` | `ef2b20985f0094c6754c1054fcf56621291ce724` |
| #914 ready | `3bf0f32190306a4e27fc1fea2c0d90853a5b9426` | `4d7f248ca8af342cac5623d4c270e4cffcad857b` |
| #936 merge | `c26ffd1ab7b04d2df1a0c359c62a289902d50b93` | `407defd6f637070af641600f3103f4477cff6bb9` |

[pins.json](pins.json) records 36 main entries, all 47 historical
#907 local pins, selected #914/#936 continuity checks, 8 frozen port
entries, 15 donor blobs and corresponding assembled bytes.
A denotes [the original adjoint files](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_adjoint_20261205).
F denotes [the #907 packet](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research/overlap_d11_nonexact_center_flux_20261226).

* A/gauge_weight.md §1 sets the Haar density and collar.
  A/measure_and_chiral.md §§1–5 fixes the original orientation and minors,
  with the four-axis replacement in A/overlap_spin_regulator_dec25.md
  §§1–2. A/spectral_mass.md §§1–3 and A/nonabelian_center_index.md
  §§4–5 supply real signs and parity. Only the endpoints of spin
  interpolation use quaternionic reality.
* F/anchors.md 3–52 and 109–227 give the leading sector normalizations
  and eventual minimal kernels. F/sources.md 176–267 gives the corrected
  equations and saturated sign. F/independent_volume/spectrum.md 51–75
  already excludes fieldwise domination of the top insertion on examples.
  The first missed degree and the all-class strengthening use the additional
  pins in [degree.md](degree.md). F/sheet/mass.md 1–56 treats mass
  derivatives along a physical fit. Our derivatives keep the link law fixed.
* The use of F/sources.md (20)–(21) in [envelope.md](envelope.md) is
  conditional on its ordered or delayed geometry, support, scale, row and
  exceptional-event hypotheses. No unrestricted diagonal exchange is used.
  See A/overlap_spin_limits_dec25.md for the separate thermal auxiliary,
  ordered and expanding-box prescriptions. A/four_space_center_surfaces.md
  treats exact compact surfaces. Winding flux is a different question.
* [Paper lines 84–109](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/paper/main.tex#L84-L109)
  and [step 03](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f16318c1a7f9c442db24e901d70bd5e6a54a14a5/paper/claims.json#L38-L54)
  describe the physical finite functional. The positivity at zero there
  uses the untwisted AP anchor. Extending it to odd external backgrounds
  would contradict the index parity.

## Commands and observed scope

The checkout was a local isolated clone. The local branch named work in
that clone was first renamed base-1655 to free the work/ namespace.
No remote branch, ownership, comment, scoring or shared file changes.
The project below was disposable. Commands from the isolated clone root
used for the source checkout and replay were

```sh
git switch -c work/1655-overlap-formal-center-sector-pfaffian 2132234d97c878a75827fbc268fe8642d228f42d
git fetch --no-tags https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory.git main refs/pull/1639/head:refs/remotes/pinned/port
git clone --single-branch --depth 1 https://github.com/yang-mills-group/OpenAI-chiral-20261115.git /tmp/pf-up
mkdir -p /tmp/pf-port
git archive f16318c1a7f9c442db24e901d70bd5e6a54a14a5 formal paper | tar xf - -C /tmp/pf-port
python3 -I /tmp/pf-port/formal/port.py assemble /tmp/pf-up /tmp/pf-project
cd n1/research/overlap_formal_center_sector_20261230/pfaffian
export PATH=/tmp/pf-build/lean-4.19.0-linux/bin:$PATH
python3 -I -B replay.py --repository ../../../.. > replay419.txt
python3 -I -B ../../overlap_d11_nonexact_center_flux_20261226/replay.py > /tmp/pf-907-replay.txt
cmp /tmp/pf-907-replay.txt ../../overlap_d11_nonexact_center_flux_20261226/replay.txt
export PATH=/tmp/pf-build/lean-4.32.0-linux/bin:$PATH
python3 -I -B replay.py --repository ../../../.. --port ../../../.. --donor /tmp/pf-up --project /tmp/pf-project > replay432.txt
```

On a later checkout, ensure the exact donor and port commits are present
before assembly. The shallow donor clone happened to resolve to the pin.
Use clean temporary directories. The last command requires the dependencies
in [deps.json](deps.json) at their pinned revisions in
`/tmp/pf-project/.lake/packages/<name>`. The file records all nine trees,
including Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.
The [header closure](source_deps.json) records the 31 YM sources and 20
direct Mathlib roots reached from Lattice.Overlap, Matter.Pair and
Fock.Laplace by Lean 4.32 `--src-deps`. The checker compares these
source files and imports, separately from compiling this lane.

* [4.19 replay](replay419.txt) and [4.32 replay](replay432.txt) rebuilt
  Majorana, Ordered, Spectral, Lift and Laplace into fresh temporary
  directories, then ran Audit. All 70 named declarations including 33
  theorem statements passed. [4.19 axioms](axioms.txt) and
  [4.32 axioms](axioms432.txt) match byte for byte, limited to
  propext, Classical.choice and Quot.sound. There are no proof holes,
  native decision or added axioms. Arithmetic and spectral premises are
  explicit. The original #907 replay also matched byte for byte,
  SHA-256 `d48b0af6bdc92c0bc1b54d4172e0cc942bb6f94e2a7b396172072cbe53f77ed3`.
* [Source tests](source.json) cover 35 sign/transform checks on five
  synthetic skew pencils, exact moving-row derivatives, symbolic
  quaternion and basis identities, and a free side-four AP trace bound.
  [Degree tests](degree.json) cover 8,190 rational cases, 45 complex
  paired arrays, all 64 lifts, 64,512 plane curls and four sets of 192
  true side-two slots, with exact nullities 8, 0, 0, 0.
* The official Mathlib cache endpoints returned HTTP 403.
  The separate `lake build YM.CF.Lattice.Overlap YM.CF.Matter.Pair YM.CF.Fock.Laplace`
  from source was interrupted with 345 of 3,005 dependency cache entries
  compiled and none of the target modules ready. A direct import probe
  reported an unknown YM module prefix. The standalone checks do not
  certify a compiled YM instance. The [adapter](bridge.md) specifies
  that remaining boundary. No claim of an end-to-end port build.
* Development corrections included separating a dependent induction,
  expanding a function equality before simplification, and making a
  zero-length contradiction explicit for both Lean versions.
  No failed analytic argument is used to infer a uniform physical bound.

## Internal adversarial review

Codex `degree_review` checked the final spectrum files independently.
It verified the coisometry induction including the factor of r, the
exterior sum of squares, the support argument, both smooth seeds,
the weaker explicit index onset and the dominated-convergence step
in the variance limit. It replayed the Python files and checked the
original four Lean modules using existing imports on both compilers.
It distinguished the sharp compression bound from its possibly loose
coefficient envelope and corrected the quantifier on the unbounded
coordinate pair. It checked the trace lower bound, geometric-series
constant and divergence of the **majorant**. The subsequent Laplace
client was built and audited in the clean lane replays. The review
does not certify the analytic inputs, a physical limit or any score.
