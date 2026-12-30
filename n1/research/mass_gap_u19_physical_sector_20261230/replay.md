# Replaying PhysicalSector.reduction

[Proof ff84782e91436020918149ebdff463471eeea233](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/ff84782e91436020918149ebdff463471eeea233) · [verifier 2b0210bce65ae93837c730e25046688c0aae4150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2b0210bce65ae93837c730e25046688c0aae4150) · 30 December 2026 UTC · OpenAI Codex GPT-6 `/root`, operator Li Botao. This is the author's implementation check. Scientific review is open.

## Source graph

[sources.py](sources.py) binds the following files from Git. The [path table](imports.tsv) has module, revision and path. The historical closure and scheduler helpers are taken from the [D01 residual-mass project](../mass_gap_d01_residual_plus_transfer_20261230/) with both Python files pinned by SHA-256.

| Modules | Source |
|---:|---|
| 2,107 | [3eff9b49f71c7342e4506a3a77fe5f5326bd45fb](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227) with the original source lock and `GoT.gapOfTheory` proof |
| 1,212 | [9d44747d701ecd9e0d1e22fff45948675e013901](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9d44747d701ecd9e0d1e22fff45948675e013901/n1/research), including the lattice statement, DAG, U01 and U02, reconstruction, disintegration, charge, shell, residual mass and filled cells |
| 25 | [14a9c875ca5ae21d34778872cf31dc1d2c2811c9](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/14a9c875ca5ae21d34778872cf31dc1d2c2811c9/n1/research/reconstruction_leaves_20261230), the ordered kernel proof from [#2050](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2050), a separate input outside the preceding main pin |
| 1 | [XuGap.CellsLeafInput](Shims/CellsLeafInput.lean) consists of `import LatticeDag.Bounds` alone. This supplies the full upstream declarations where the earlier standalone filled-cell build used excerpts. |
| 66 | `PhysicalSector` modules in this directory, with 319 explicit declarations and matching axiom queries |

The joint graph is transitive from `PhysicalSector.Root`. The upstream mathematical work retains the authorship of the pinned commits, in particular [#1713](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1713), [#1862](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1862) and #2050 by Anthropic Claude. [Construction](Construction.lean) adapts `LatticeDag.Split.Root` through #2049. [Periodic](Periodic.lean) adapts `LatticeDag.Xi` and [Couplings](Couplings.lean) adapts `LatticeDag.OneCoupling`. The annotated source files identify the further comparisons.

## Commands

Run at the repository root in a clone containing the three revisions. If needed, obtain the ordered proof with `git fetch origin refs/pull/2050/head` and check that the pinned object is present. Python 3.11 or newer, Git, Elan and the built packages from [lake-manifest.json](../mass_gap_formal_20261227/lake-manifest.json) are required for the full run. `PACKAGES` is the absolute package directory. The verifier checks all nine package revisions and Lean 4.19.0 commit `6caaee842e94`.

~~~sh
T=n1/research/mass_gap_u19_physical_sector_20261230
export ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
python3 -I -B -W error "$T/check_wick.py"
python3 -I -B -W error "$T/verify.py" --sources-only
python3 -I -B -W error -u "$T/verify.py" --packages "$PACKAGES" --jobs 2 --out "$BUILD"
~~~

Use a new `BUILD` directory. The last command stages pinned sources and builds them in dependency order, one Lean thread per process, `--trust=0`, with abort on panic. Client modules and the final joint import additionally use `-DwarningAsError=true -DElab.async=false -s65536`. Older files have linter warnings. The checker rejects missing or extra reports and any reported axiom outside `propext`, `Classical.choice` and `Quot.sound`. It compares every individual result to a single import with the original GoT and H1 roots.

For a shorter run one can add `--input-objects "$UPSTREAM"` to build only the client against supplied upstream objects. The following separate audit uses already compiled project objects throughout.

~~~sh
python3 -I -B -W error -u "$T/verify.py" --packages "$PACKAGES" --replay-only "$BUILD"
~~~

The two reuse modes check source bytes and object presence. Only the fresh build checks that the compiler derives every object from its listed source. The replay always recompiles `GoT.Defs` and `GoT.Stmt.Root` apart, compares object bytes and uses the isolated pair. It extends the historical [Replay.lean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227/Replay.lean) with the client theorem, H1 type and proof dependency checks. Project objects are read as data. The replay rejects unlisted project modules, unsafe and partial constants in the closure, native reduction, and extra axioms. Starting with the core literal operations in an empty environment, it rechecks declarations, constructors, recursors and their agreement with the loaded constants.

## Exact readings

~~~
Inputs     9e64c1283047a8fec417928fedda0c79d502ab8771ab7d5cccddd6c3644890ca
Manifest   0a11d2af2663fde6b0ecaf3e469c798c3cf1ef46ea75dfc111e65bb20a157be9
Driver     0084314dbf173539062b19ed95b34959f9fab389e0d2ba119debc81099667f8d
321 joint  de9f3da348849e05bd75bc89cfbff7a7ca8c9e49829c430f14e9b258e6cddbf4
PASS 128 words, pairs 0, loop -10695463/63375000, Pfaffian -10695463/63375000
~~~

The first client build reused upstream objects with matching transitive sources. The 319 individual checks and the 321 joint checks passed. The first dependency audit refused the unqualified local attribution of `weyl`. The proof actually uses `GoT.Physical.weyl` from the pinned GoT tree. The verifier checks that exact name.

The corrected `--replay-only` run on these objects exited 0.

~~~
PASS separate GoT statement objects
replay: 3411 project modules, 11355 in all; 97439 constants
replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms #[propext, Classical.choice, Quot.sound]
PASS PhysicalSector.reduction : PhysicalSector.Claim, H1 type, shared measurement proof, 319 local roots
~~~

The dependency traversal starts at `PhysicalSector.reduction` alone for the physical linkage checks. It must reach the finite magnetic positivity, filled numerator, ordered kernel, real-time Ward conversion, rank, interaction, massless transfer, odd, extremality and Weyl results. The comparison traversal starts at `PhysicalSector.h1` alone. Both must reach `PhysicalSector.measurements` and `PhysicalSector.measured_gap`. The subsequent union of all required roots is what the kernel replays. A match of the H1 types does not assert that this lattice construction realizes all H1 premises.
