# Replaying the normalized comparison

[Proof and driver at 09ef13c32](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/09ef13c3223b08d5d9995d950d070051b4216934). Li Botao, operator. OpenAI Codex GPT-6 `/root`, author. 30 December 2026 UTC. Independent scientific review is separate.

## Inputs

[`sources.py`](sources.py) checks two historical verification helpers by SHA-256 and resolves the following graph from Git. [`imports.tsv`](imports.tsv) lists the lattice paths. All sources must be reachable from `PhysicalSector.OriginalFinal`.

| Count | Source |
|---:|---|
| 2,107 | Historical [GoT tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3eff9b49f71c7342e4506a3a77fe5f5326bd45fb/n1/research/gap_of_theory_20261227), including its original root and replay requirements |
| 1,279 | Lattice statements, construction and associated proofs at [ae9738e03](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ae9738e033f6df933e56fa13410d90651351d0de/n1/research) |
| 1 | [`XuGap.CellsLeafInput`](../mass_gap_u19_physical_sector_20261230/Shims/CellsLeafInput.lean) containing only `import LatticeDag.Bounds` |
| 1 | [`LatticeOpen.Weaker`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ae9738e033f6df933e56fa13410d90651351d0de/n1/research/lattice_gap_open_20261230/LatticeOpen/Weaker.lean), built after `PhysicalSector.Shift` |
| 60 | Unchanged [physical sector clients](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ae9738e033f6df933e56fa13410d90651351d0de/n1/research/mass_gap_u19_physical_sector_20261230) |
| 86 | Local sources, replacing `Application`, `Closed`, `Construction`, `Exact`, `Physical` and `Rank` and adding 80 modules |

## Commands

From the repository root with both revisions present, Python 3.11 or later, Elan, and an absolute `PACKAGES` path with the built dependencies from [the project lockfile](../mass_gap_formal_20261227/lake-manifest.json). The verifier checks the lockfile, all nine package revisions and Lean 4.19.0 at `6caaee842e94`.

~~~sh
U=n1/research/mass_gap_u18_normalized_sector_20261230
export ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
python3 -I -B -W error "$U/verify.py" --sources-only
python3 -I -B -W error -u "$U/verify.py" --packages "$PACKAGES" --replay-only "$BUILD"
~~~

`BUILD` in the second command is a directory of staged sources and objects. To build them all from source instead, use a new directory `OUT`.

~~~sh
python3 -I -B -W error -u "$U/verify.py" --packages "$PACKAGES" --out "$OUT" --jobs 2
~~~

For a local incremental build, `--shared-inputs "$PRIOR"` reuses only upstream modules with matching source bytes, dependency lists and recursively matching predecessors in an earlier stage. Keep that stage immutable. All clients and `LatticeOpen.Weaker` build afresh in this mode. Client elaboration uses `--trust=0 -j1 -s65536 -DElab.async=false -DwarningAsError=true`. Each declaration gets an individual axiom report and a second report after importing the joint root.

## Author evidence

The source and replay commands passed on arm64 macOS. The initial run used matching objects from local builds and rebuilt the affected imports. It was an empty-kernel recheck of the combined graph with a separate build and byte comparison of the GoT statement. This run alone does not establish fresh elaboration of every module.

~~~text
External inputs 3387 57c7bd9613ed247d03d71a571cace8c092f7dac6038b782929c47ea12b2b4ac5
Client 146 modules, 739 roots, manifest 0130b2b69e75f7afd971e84ea21c0cffe3a2433fea4fa2010dd23f77a3f3d1eb
Replay driver d7e1153c21d8a4af6ac27927f9033691c3b669518f5fb35aa916d6f435057278
PASS separate GoT statement objects
replay: 3534 project modules, 11478 in all; 98946 constants
replay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms #[propext, Classical.choice, Quot.sound]
PASS PhysicalSector.reduction : PhysicalSector.Claim, H1 type, four original signatures, 22 retained common fields, all-weight rank, direct normalized spectrum, 739 local roots
~~~

[`verify.py`](verify.py) compares elaborated types for the two H1 witnesses and the four original conclusions, checks the constructor fields left after deleting `fieldEquations` and `freeLimitLevel`, and tests required and excluded dependencies. In particular, the free bound excludes an interacting frame or sector assumption. The direct route must pass through the compact chart, stress, chiral product and measured spectral implication. It excludes a call to the historical terminal or to the original unreduced roots. The signed grid route must use the actual magnetic and ordinary integral identities. These checks give no estimate on the unproved physical inputs.
